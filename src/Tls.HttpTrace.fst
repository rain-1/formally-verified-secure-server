module Tls.HttpTrace

open FStar.HyperStack.ST
open FStar.Mul
module B = LowStar.Buffer
module HS = FStar.HyperStack
module S = FStar.Seq
module U32 = FStar.UInt32
module HTTP = Http.Server
module TLS = Tls.Trace
module Spec = Tls.Spec
module Reply = Tls.HttpReply
module Chunks = Tls.ResponseChunk
module Ingress = Tls.SocketIngress
module Driver = Tls.DriverProgress
module Events = Tls.ConnectionLifetime
module Handshake = Tls.HandshakeDriver
module Application = Tls.ApplicationDriver
module Streams = Tls.ApplicationBytes
module Reactor = Tls.Reactor
module Snapshot = Tls.ReactorSnapshot
open Tls.Util
open Tls.State
open Tls.Conn
open Tls.Crypto
open Tls.Sequence

#set-options "--fuel 2 --ifuel 1 --split_queries always --z3rlimit 300"

private let receive_writes (st:stb) (tr:trb) (out app:ibuf) (res:resb) =
  B.loc_union (B.loc_union (B.loc_buffer st) (B.loc_buffer tr))
    (B.loc_union (B.loc_buffer app) (B.loc_union (B.loc_buffer out) (B.loc_buffer res)))

private let parse_writes (header:ibuf) (result:HTTP.res10) =
  B.loc_union (B.loc_buffer result) (B.loc_buffer header)

(* The Rust driver supplies the unused request suffix to TLS and the
   enlarged prefix to HTTP. The input to HTTP is exactly the old pending
   bytes followed by the authenticated payload. *)
noextract
val receive_and_parse_request :
     st:stb -> tr:trb
  -> chain:ibuf -> clen:U32.t{U32.v clen == B.length chain /\ U32.v clen <= 12000}
  -> key:ibuf{B.length key == 32} -> random:ibuf{B.length random == 96}
  -> wire:ibuf -> wire_len:U32.t{U32.v wire_len == B.length wire /\ 5 <= U32.v wire_len}
  -> tls_out:ibuf{B.length tls_out == 20480} -> tls_res:resb
  -> request:ibuf{B.length request == 8192} -> pending:U32.t{U32.v pending < 8192}
  -> entries:B.buffer U32.t -> count:U32.t{B.length entries == 4 * U32.v count}
  -> blob:ibuf -> blob_len:U32.t{B.length blob == U32.v blob_len}
  -> header:ibuf{B.length header == 4096} -> http_res:HTTP.res10
  -> model:TLS.handshake_model
  -> payload:Spec.bytes{0 < S.length payload /\ U32.v pending + S.length payload <= 8192}
  -> Stack U32.t
     (requires fun h ->
       input_buffers h st tr chain key random wire tls_out request tls_res /\
       B.live h entries /\ B.live h blob /\ B.live h header /\ B.live h http_res /\
       B.disjoint entries st /\ B.disjoint entries tr /\ B.disjoint entries tls_out /\
       B.disjoint entries request /\ B.disjoint entries tls_res /\
       B.disjoint blob st /\ B.disjoint blob tr /\ B.disjoint blob tls_out /\
       B.disjoint blob request /\ B.disjoint blob tls_res /\
       B.disjoint header entries /\ B.disjoint header blob /\ B.disjoint header http_res /\
       B.disjoint http_res entries /\ B.disjoint http_res blob /\
       B.disjoint header request /\ B.disjoint http_res request /\
       B.disjoint header st /\ B.disjoint header wire /\ B.disjoint header tls_res /\
       B.disjoint http_res st /\ B.disjoint http_res wire /\ B.disjoint http_res tls_res /\
       (let state = B.as_seq h st in
        TLS.application_state state model /\ sequence_in_range (TLS.client_sequence state) /\
        record_backend_available model.suite /\
        TLS.modeled_client_application_at model (TLS.client_sequence state) (B.as_seq h wire) payload))
     (ensures fun before length after ->
       B.modifies (B.loc_union (receive_writes st tr tls_out request tls_res) (parse_writes header http_res))
         before after /\
       U32.v length == U32.v pending + S.length payload /\
       (let input = B.gsub request 0ul length in
        B.as_seq after input == S.append
          (S.slice (B.as_seq before request) 0 (U32.v pending)) payload /\
        HTTP.response after input header entries http_res /\
        HTTP.routed after input length entries count blob blob_len http_res /\
        (B.get after http_res 0 == 1ul ==>
          U32.v (B.get after http_res 2) <= 512 /\
          U32.v (B.get after http_res 1) <= U32.v length /\
          U32.v (B.get after http_res 3) + U32.v (B.get after http_res 4) <= B.length blob)) /\
       B.as_seq after wire == B.as_seq before wire /\
       B.as_seq after entries == B.as_seq before entries /\ B.as_seq after blob == B.as_seq before blob /\
       U32.v (B.get after tls_res 0) == 5 + read_be16 (B.as_seq before wire) 3 /\
       B.get after tls_res 1 == 0ul /\ U32.v (B.get after tls_res 2) == S.length payload /\
       B.get after tls_res 3 == 0ul /\
       TLS.application_record_step model (B.as_seq before st) (B.as_seq after st) TLS.ClientToServer)

let receive_and_parse_request st tr chain clen key random wire wire_len tls_out tls_res
    request pending entries count blob blob_len header http_res model payload =
  let before = get () in
  let prefix = B.sub request 0ul pending in
  let free_len = U32.sub 8192ul pending in
  let free = B.sub request pending free_len in
  TLS.receive_application st tr chain clen key random wire wire_len tls_out free free_len tls_res model payload;
  let received = get () in
  let receive_locs = receive_writes st tr tls_out free tls_res in
  B.modifies_buffer_elim prefix receive_locs before received;
  B.modifies_buffer_elim entries receive_locs before received;
  B.modifies_buffer_elim blob receive_locs before received;
  let delivered = B.index tls_res 2ul in
  let length = U32.add pending delivered in
  let input = B.sub request 0ul length in
  let concatenate () : Lemma
      (B.as_seq received input ==
        S.append (S.slice (B.as_seq before request) 0 (U32.v pending)) payload) =
    let assembled = B.as_seq received input in
    S.slice_slice (B.as_seq received request) (U32.v pending) 8192 0 (S.length payload);
    S.slice_slice (B.as_seq received request) 0 (U32.v length) 0 (U32.v pending);
    S.slice_slice (B.as_seq received request) 0 (U32.v length) (U32.v pending) (U32.v length);
    S.lemma_split assembled (U32.v pending) in
  concatenate ();
  HTTP.handle input length entries count blob blob_len header http_res;
  let after = get () in
  let parse_locs = parse_writes header http_res in
  B.modifies_buffer_elim input parse_locs received after;
  B.modifies_buffer_elim st parse_locs received after;
  B.modifies_buffer_elim wire parse_locs received after;
  B.modifies_buffer_elim tls_res parse_locs received after;
  B.modifies_buffer_elim entries parse_locs received after;
  B.modifies_buffer_elim blob parse_locs received after;
  let request_locs = receive_writes st tr tls_out request tls_res in
  B.loc_includes_gsub_buffer_r' request pending free_len (B.trivial_preorder _);
  B.modifies_loc_includes request_locs before received receive_locs;
  B.modifies_trans request_locs before received parse_locs after;
  length

(* A successful TLS receive extends the accepted HTTP stream. Parsing can
   also resume later on an already buffered pipelined head. *)
noextract let account_authenticated_request_payload
    (h:HS.mem) (request:ibuf) (#accepted #retired #pending:Ingress.wire)
    (input:Ingress.ingress_history 8192 true accepted retired pending)
    (payload:Spec.bytes{0 < S.length payload /\ S.length pending + S.length payload <= 8192 /\
      B.as_seq h request == S.append pending payload})
  : GTot (Ingress.ingress_history 8192 true (S.append accepted payload) retired (B.as_seq h request)) =
  Ingress.SocketRead input payload

private let response_head_is_nonempty (h:HS.mem) (request header:ibuf)
    (entries:B.buffer U32.t) (res:HTTP.res10)
  : Lemma
      (requires HTTP.response h request header entries res /\ B.get h res 0 == 1ul)
      (ensures 0 < U32.v (B.get h res 1)) =
  reveal_opaque (`%HTTP.response) (HTTP.response h request header entries res);
  let routed (meth:U32.t) : Lemma
    (HTTP.routed_response h request header entries res meth ==> 0 < U32.v (B.get h res 1)) = () in
  let error (status:U32.t) : Lemma
    (HTTP.error_response h request header res status ==> 0 < U32.v (B.get h res 1)) = () in
  FStar.Classical.forall_intro routed;
  FStar.Classical.forall_intro error

noextract let public_reply_report (h:HS.mem) (request header blob:ibuf)
    (entries:B.buffer U32.t) (res:HTTP.res10) : prop =
  HTTP.response h request header entries res /\ B.get h res 0 == 1ul /\
  U32.v (B.get h res 1) <= B.length request /\ U32.v (B.get h res 2) <= 512 /\
  U32.v (B.get h res 3) + U32.v (B.get h res 4) <= B.length blob

noextract let reported_header (h:HS.mem) (header:ibuf{B.length header == 4096})
    (res:HTTP.res10{U32.v (B.get h res 2) <= 512})
  : GTot (bytes:Spec.bytes{S.length bytes == U32.v (B.get h res 2)}) =
  let size = U32.v (B.get h res 2) in
  S.lemma_len_slice (B.as_seq h header) 0 size;
  S.slice (B.as_seq h header) 0 size

noextract let reported_body (h:HS.mem) (blob:ibuf)
    (res:HTTP.res10{U32.v (B.get h res 3) + U32.v (B.get h res 4) <= B.length blob})
  : GTot (bytes:Spec.bytes{S.length bytes == U32.v (B.get h res 4)}) =
  let offset = U32.v (B.get h res 3) in
  let stop = offset + U32.v (B.get h res 4) in
  S.lemma_len_slice (B.as_seq h blob) offset stop;
  S.slice (B.as_seq h blob) offset stop

type http_call_report = {
  request_length: U32.t;
  entry_count: U32.t;
  blob_length: U32.t;
  result_words: (words:S.seq U32.t{S.length words == 10});
}

type http_site = {
  entries: S.seq U32.t;
  blob: Spec.bytes;
}

noextract noeq type measured_http_call = {
  memory: HS.mem;
  request: req:ibuf{B.live memory req};
  request_size: n:U32.t{U32.v n == B.length request /\ U32.v n <= 8192};
  table: table:B.buffer U32.t{B.live memory table};
  table_count: n:U32.t{B.length table == 4 * U32.v n};
  site_blob: blob:ibuf{B.live memory blob};
  blob_size: size:U32.t{U32.v size == B.length site_blob};
  header: out:ibuf{B.live memory out /\ B.length out == 4096};
  result: res:HTTP.res10{B.live memory res /\
    HTTP.routed memory request request_size table table_count site_blob blob_size res /\
    HTTP.response memory request header table res /\
    (B.get memory res 0 == 1ul ==> public_reply_report memory request header site_blob table res)};
}

noextract let http_result_report (call:measured_http_call) : GTot http_call_report = {
  request_length = call.request_size;
  entry_count = call.table_count;
  blob_length = call.blob_size;
  result_words = B.as_seq call.memory call.result;
}

noextract let http_offered_request (call:measured_http_call) : GTot Spec.bytes =
  B.as_seq call.memory call.request

noextract let http_call_site (call:measured_http_call) : GTot http_site = {
  entries = B.as_seq call.memory call.table;
  blob = B.as_seq call.memory call.site_blob;
}

noextract let http_selected_spans (call:measured_http_call) : GTot (option (Spec.bytes & Spec.bytes)) =
  if B.get call.memory call.result 0 = 1ul then
    Some (reported_header call.memory call.header call.result,
          reported_body call.memory call.site_blob call.result)
  else None

(* The public call produces the witness over its result buffer and the
   same request and site buffers supplied to the handler. *)
noextract
val handle_with_http_witness :
     request:ibuf -> size:U32.t{B.length request == U32.v size /\ U32.v size <= 8192}
  -> entries:B.buffer U32.t -> count:U32.t{B.length entries == 4 * U32.v count}
  -> blob:ibuf -> blob_size:U32.t{B.length blob == U32.v blob_size}
  -> header:ibuf{B.length header == 4096} -> result:HTTP.res10
  -> Stack unit
     (requires fun h ->
       B.live h request /\ B.live h entries /\ B.live h blob /\ B.live h header /\ B.live h result /\
       B.disjoint request result /\ B.disjoint header result /\ B.disjoint header request /\
       B.disjoint header blob /\ B.disjoint header entries /\ B.disjoint result entries /\ B.disjoint result blob)
     (ensures fun before _ after ->
       B.modifies (parse_writes header result) before after /\
       (exists (call:measured_http_call). call.memory == after /\ call.request == request /\
          call.table == entries /\ call.site_blob == blob /\ call.header == header /\ call.result == result /\
          http_offered_request call == B.as_seq before request /\
          http_call_site call == {entries = B.as_seq before entries; blob = B.as_seq before blob}))

let handle_with_http_witness request size entries count blob blob_size header result =
  let before = get () in
  HTTP.handle request size entries count blob blob_size header result;
  let after = get () in
  let witness () : Lemma
      (exists (call:measured_http_call). call.memory == after /\ call.request == request /\
        call.table == entries /\ call.site_blob == blob /\ call.header == header /\ call.result == result /\
        http_offered_request call == B.as_seq before request /\
        http_call_site call == {entries = B.as_seq before entries; blob = B.as_seq before blob}) =
    let writes = parse_writes header result in
    B.modifies_buffer_elim request writes before after;
    B.modifies_buffer_elim entries writes before after;
    B.modifies_buffer_elim blob writes before after;
    let measured : measured_http_call = {
      memory = after; request; request_size = size; table = entries; table_count = count;
      site_blob = blob; blob_size; header; result;
    } in
    FStar.Classical.exists_intro
      (fun call -> call.memory == after /\ call.request == request /\ call.table == entries /\
        call.site_blob == blob /\ call.header == header /\ call.result == result /\
        http_offered_request call == B.as_seq before request /\
        http_call_site call == {entries = B.as_seq before entries; blob = B.as_seq before blob}) measured in
  witness ()

(* The result words select the public HTTP header and body slice. Feed
   those exact bytes to the sequence-indexed reply and retirement proof. *)
noextract let send_parsed_keep_alive_reply
    (h:HS.mem) (request:ibuf) (entries:B.buffer U32.t)
    (blob:ibuf) (header:ibuf{B.length header == 4096})
    (res:HTTP.res10{public_reply_report h request header blob entries res /\ B.get h res 5 == 0ul})
    (#accepted #retired:Ingress.wire)
    (input:Ingress.ingress_history 8192 true accepted retired (B.as_seq h request))
    (model:TLS.handshake_model)
    (st:stb{TLS.application_state (B.as_seq h st) model /\
      sequence_value (TLS.server_sequence (B.as_seq h st)) +
        Reply.records_needed (U32.v (B.get h res 2) + U32.v (B.get h res 4)) <=
          write_sequence_limit model.suite})
    (driver:Driver.drive_state{driver.request_pending == B.length request /\
      driver.response_remaining == U32.v (B.get h res 2) + U32.v (B.get h res 4) /\
      driver.output_pending == 0 /\ Driver.next_action driver true true == Driver.Respond})
    (seal:Reply.seal_service model) (write:Driver.writable_service)
  : GTot (consumed:pos{consumed == U32.v (B.get h res 1) /\ consumed <= B.length request} &
      Reply.completed_keep_alive_reply model (reported_header h header res) (reported_body h blob res)
        (B.as_seq h st) accepted retired (B.as_seq h request) consumed) =
  response_head_is_nonempty h request header entries res;
  let consumed = U32.v (B.get h res 1) in
  let header_bytes = reported_header h header res in
  let body_bytes = reported_body h blob res in
  let state = B.as_seq h st in
  (| consumed, Reply.send_and_retire_reply model header_bytes body_bytes state driver input consumed seal write |)

(* The close flag selects retirement for teardown. The request bytes
   stay buffered while the response and optional alert drain. *)
noextract let send_parsed_closing_reply
    (h:HS.mem) (request:ibuf) (entries:B.buffer U32.t)
    (blob:ibuf) (header:ibuf{B.length header == 4096})
    (res:HTTP.res10{public_reply_report h request header blob entries res /\ B.get h res 5 <> 0ul})
    (#accepted #retired:Ingress.wire)
    (input:Ingress.ingress_history 8192 true accepted retired (B.as_seq h request))
    (model:TLS.handshake_model)
    (st:stb{TLS.application_state (B.as_seq h st) model /\
      sequence_value (TLS.server_sequence (B.as_seq h st)) +
        Reply.records_needed (U32.v (B.get h res 2) + U32.v (B.get h res 4)) <=
          write_sequence_limit model.suite})
    (driver:Driver.drive_state{driver.request_pending == B.length request /\
      driver.response_remaining == U32.v (B.get h res 2) + U32.v (B.get h res 4) /\
      driver.output_pending == 0 /\ Driver.next_action driver true true == Driver.Respond})
    (seal:Reply.seal_service model) (close:Reply.close_service model) (write:Driver.writable_service)
  : GTot (consumed:pos{consumed == U32.v (B.get h res 1) /\ consumed <= B.length request} &
      Reply.completed_closing_reply model (reported_header h header res) (reported_body h blob res)
        (B.as_seq h st) driver accepted retired (B.as_seq h request)) =
  response_head_is_nonempty h request header entries res;
  let consumed = U32.v (B.get h res 1) in
  let header_bytes = reported_header h header res in
  let body_bytes = reported_body h blob res in
  (| consumed, Reply.send_and_close_reply model header_bytes body_bytes (B.as_seq h st) driver input seal close write |)

private let application_result_counts (before after:HS.mem) (st:stb)
    (wire:ibuf) (out:ibuf{B.length out >= 24}) (app:ibuf) (res:resb)
  : Lemma
      (requires application_input_result before after st wire out app res)
      (ensures
        (let consumed = U32.v (B.get after res 0) in
         let written = B.get after res 1 in
         let payload = B.get after res 2 in
         let status = B.get after res 3 in
         (if consumed = 0 then written == 0ul /\ payload == 0ul /\ status == 0ul
          else if status = 0ul then written == 0ul
          else payload == 0ul))) =
  let bytes = B.as_seq before wire in
  if S.length bytes >= 5 then begin
    let size = read_be16 bytes 3 in
    if size <= 16640 && 5 + size <= S.length bytes then
      assert (application_record_result before after st bytes (S.index bytes 0) size out app res)
  end

noextract let reported_application_input (after:HS.mem) (res:resb) (fallback:Handshake.fallback_output false)
    (result:Application.input_result) : prop =
  let count = U32.v (B.get after res 0) in
  let written = U32.v (B.get after res 1) in
  let payload = U32.v (B.get after res 2) in
  let status = B.get after res 3 in
  match result with
  | Application.InputFailed -> False
  | Application.NeedMore -> count == 0 /\ written == 0 /\ payload == 0 /\ status == 0ul
  | Application.Delivered consumed appended ->
      count == consumed /\ written == 0 /\ payload == appended /\ status == 0ul
  | Application.Terminal consumed emitted ->
      count == consumed /\ payload == 0 /\ status <> 0ul /\
      (if status = 2ul && written = 0
       then (match fallback with | Some length -> emitted == length | None -> False)
       else emitted == written)
  | Application.ShutdownOutputFailed consumed ->
      count == consumed /\ payload == 0 /\ status == 2ul /\ written == 0 /\ fallback == None

(* Read the native result words from a reachable application input call.
   The shutdown length is supplied by the close wrapper if it ran. *)
#push-options "--z3rlimit 450"
noextract let apply_native_application_report
    (#now:nat) (#c:Application.connection{c.socket.position == Handshake.Driving /\
      Application.action c == Driver.ReceiveTls})
    (trace:Application.history now c) (at:nat{now <= at})
    (before after:HS.mem) (st:stb{phase_at before st == 2uy})
    (wire:ibuf{0 < B.length wire /\ B.length wire == c.socket.drive.wire_pending})
    (out:ibuf{B.length out == 20480})
    (app:ibuf{B.length app + c.socket.drive.request_pending == 8192})
    (res:resb{application_input_result before after st wire out app res /\
      result_bounds (B.as_seq after res) (B.length wire) (B.length app)})
    (fallback:Handshake.fallback_output false) (registered_ok:bool)
  : GTot (result:Application.input_result{reported_application_input after res fallback result} &
      next:Application.connection{Application.next c at (Application.Input result registered_ok) == Some next /\
        (match result with
         | Application.ShutdownOutputFailed consumed ->
             next.socket.position == Handshake.Removed /\
             next.socket.drive.wire_pending + consumed == c.socket.drive.wire_pending /\
             next.socket.drive.request_pending == c.socket.drive.request_pending /\
             next.socket.drive.output_pending == 0
         | _ -> True)} &
      Application.history at next) =
  Application.reachable_tls_call_has_abi_counts trace;
  application_result_counts before after st wire out app res;
  let consumed = U32.v (B.get after res 0) in
  let written = U32.v (B.get after res 1) in
  let status = B.get after res 3 in
  let reported =
    if consumed = 0 then Application.NeedMore
    else if status = 0ul then Application.Delivered consumed (U32.v (B.get after res 2))
    else if status = 2ul && written = 0 then
      (match fallback with
       | Some length -> Application.Terminal consumed length
       | None -> Application.ShutdownOutputFailed consumed)
    else Application.Terminal consumed written in
  let event = Application.Input reported registered_ok in
  match Application.next c at event with
  | Some next -> (| reported, next, Application.Step trace at event next |)
  | None -> assert False; FStar.Pervasives.false_elim ()

noextract let reported_http_parse (h:HS.mem) (res:HTTP.res10) (reply:option Application.reply) : prop =
  match reply with
  | None -> B.get h res 0 == 0ul
  | Some response ->
      B.get h res 0 == 1ul /\
      response.consumed == U32.v (B.get h res 1) /\
      response.length == U32.v (B.get h res 2) + U32.v (B.get h res 4) /\
      response.close == (B.get h res 5 <> 0ul)

(* The parser may be revisiting a buffered head on a later wake. Match the
   result to the active-reply snapshot before any response record is staged. *)
noextract let apply_http_report
    (#now:nat) (#c:Application.connection{c.socket.position == Handshake.Driving /\
      Application.action c == Driver.ParseRequest})
    (trace:Application.history now c) (at:nat{now <= at})
    (h:HS.mem) (request:ibuf{B.length request == c.socket.drive.request_pending})
    (entries:B.buffer U32.t) (header blob:ibuf)
    (res:HTTP.res10{HTTP.response h request header entries res /\
      (B.get h res 0 == 1ul ==> public_reply_report h request header blob entries res)})
  : GTot (reply:option Application.reply{reported_http_parse h res reply} &
      next:Application.connection{Application.next c at (Application.Parse reply) == Some next} &
      Application.history at next) =
  reveal_opaque (`%HTTP.response) (HTTP.response h request header entries res);
  let reported =
    if B.get h res 0 = 0ul then None
    else begin
      response_head_is_nonempty h request header entries res;
      Some {
        Application.consumed = U32.v (B.get h res 1);
        Application.length = U32.v (B.get h res 2) + U32.v (B.get h res 4);
        Application.close = B.get h res 5 <> 0ul;
      }
    end in
  let event = Application.Parse reported in
  match Application.next c at event with
  | Some next -> (| reported, next, Application.Step trace at event next |)
  | None -> assert False; FStar.Pervasives.false_elim ()

noextract let apply_application_seal_report
    (#now:nat) (#c:Application.connection{c.socket.position == Handshake.Driving /\
      Application.action c == Driver.Respond /\ 0 < c.socket.drive.response_remaining})
    (trace:Application.history now c) (at:nat{now <= at})
    (before after:HS.mem) (st:stb) (model:TLS.handshake_model)
    (plain:ibuf{B.length plain ==
      (if c.socket.drive.response_remaining <= 16384 then c.socket.drive.response_remaining else 16384)})
    (out:ibuf{B.length out == 20480})
    (written:nat{TLS.sent_application before after st plain out model written})
  : GTot (next:Application.connection{
        Application.next c at Application.Seal == Some next /\
        next.socket.drive.output_pending == written /\
        next.socket.drive.response_remaining + B.length plain == c.socket.drive.response_remaining /\
        Application.action next == Driver.WriteTls} &
      Application.history at next) =
  match Application.next c at Application.Seal with
  | Some next -> (| next, Application.Step trace at Application.Seal next |)
  | None -> assert False; FStar.Pervasives.false_elim ()

noextract let apply_local_close_report
    (#now:nat) (#c:Application.connection{c.socket.position == Handshake.Driving /\
      Application.action c == Driver.Respond /\ c.socket.drive.response_remaining == 0})
    (#trace:Application.history now c) (prior:Streams.observed_history now c trace) (at:nat{now <= at})
    (live:Snapshot.iteration{Snapshot.agrees (Reactor.ApplicationHistory trace prior) live})
    (reply:Snapshot.reply_view{live.reply == Some reply /\ reply.close})
    (before after:HS.mem) (st:stb{B.live before st /\ B.live after st})
    (model:TLS.handshake_model{live.suite == Some model.suite})
    (out:ibuf{B.live after out /\ B.length out >= 24})
    (written:nat{written <= 24 /\ TLS.close_notify_step model (B.as_seq before st) (B.as_seq after st)
      (S.slice (B.as_seq after out) 0 written)})
  : GTot (count:nat{count == written /\ (count == 0 \/ count == 24)} &
      next:Application.connection{
        Application.next c at (Application.RetireAndClose (Application.CloseOutput count)) == Some next /\
        next.socket.drive.output_pending == count /\ next.active_reply == None /\
        next.socket.drive.request_pending == c.socket.drive.request_pending /\
        Application.action next == (if count = 0 then Driver.Linger else Driver.WriteTls)} &
      data:Snapshot.local_close_bytes{S.length data == count /\ data == S.slice (B.as_seq after out) 0 count} &
      step:Reactor.transition at (Reactor.Established c) (Reactor.Established next){
        step == Reactor.ApplicationStep (Application.RetireAndClose (Application.CloseOutput count)) next data /\
        (let reactor_prior = Reactor.ApplicationHistory trace prior in
         let seen = Reactor.advance reactor_prior at step in
         let updated = Snapshot.after_local_close live (Some data) in
         Snapshot.agrees seen updated /\ Reactor.queued_wire seen == data /\
         live.suite == Some (B.get before st (U32.v o_suite)) /\
         updated.suite == Some (B.get after st (U32.v o_suite)) /\
         Reactor.written_wire seen == Reactor.written_wire reactor_prior /\
         Snapshot.permits (Some (Snapshot.capture live)) (Snapshot.capture updated))} &
      Application.history at next) =
  let reactor_prior = Reactor.ApplicationHistory trace prior in
  Snapshot.capture_agrees reactor_prior live;
  S.lemma_len_slice (B.as_seq after out) 0 written;
  let output : Snapshot.local_close_bytes = S.slice (B.as_seq after out) 0 written in
  let (| next, step |) = Snapshot.advance_live_local_close reactor_prior at live reply (Some output) in
  let event = Application.RetireAndClose (Application.CloseOutput written) in
  (| written, next, output, step, Application.Step trace at event next |)

(* A staged output observation is the exact prefix in the transmit buffer
   after a successful seal or close call. The same constructor can record
   the bounded prefix reported by a socket read. *)
noextract let observe_buffer_prefix
    (#now:nat) (#before:Application.connection) (#trace:Application.history now before)
    (prior:Streams.observed_history now before trace) (at:nat{now <= at})
    (event:Application.event) (next:Application.connection{Application.next before at event == Some next})
    (h:HS.mem) (buffer:ibuf{B.live h buffer})
    (count:nat{count <= B.length buffer /\ count == Streams.observed_length before next event})
  : GTot (data:Spec.bytes{S.length data == count /\ data == S.slice (B.as_seq h buffer) 0 count} &
      observation:Streams.observed_history at next (Application.Step trace at event next){
        observation == Streams.ObserveStep prior at event next data}) =
  let data = S.slice (B.as_seq h buffer) 0 count in
  S.lemma_len_slice (B.as_seq h buffer) 0 count;
  (| data, Streams.ObserveStep prior at event next data |)

noextract let native_application_receive_bytes
    (after closed:HS.mem) (out app:ibuf) (res:resb)
    (result:Application.input_result) (data:Spec.bytes) : prop =
  match result with
  | Application.Delivered _ payload ->
      payload <= B.length app /\ data == S.slice (B.as_seq after app) 0 payload
  | Application.Terminal _ emitted ->
      let h = if B.get after res 3 = 2ul && B.get after res 1 = 0ul then closed else after in
      emitted <= B.length out /\ data == S.slice (B.as_seq h out) 0 emitted
  | _ -> data == S.empty

(* A continuing record contributes the exact application prefix written by
   TLS. A terminal record contributes only its outgoing alert bytes. *)
noextract let observe_native_application_input
    (#now:nat) (#c:Application.connection{c.socket.position == Handshake.Driving /\
      Application.action c == Driver.ReceiveTls})
    (#trace:Application.history now c) (prior:Streams.observed_history now c trace) (at:nat{now <= at})
    (live:Snapshot.iteration{Snapshot.agrees (Reactor.ApplicationHistory trace prior) live})
    (before after closed:HS.mem) (st:stb{B.live before st /\ B.live after st /\ phase_at before st == 2uy})
    (wire:ibuf{B.live before wire /\ 0 < B.length wire /\ B.length wire == c.socket.drive.wire_pending /\
      B.as_seq before wire == (Streams.collect_observed_bytes prior).wire.pending})
    (out:ibuf{B.live after out /\ B.length out == 20480})
    (app:ibuf{B.live after app /\ B.length app + c.socket.drive.request_pending == 8192})
    (res:resb{B.live after res /\ application_input_result before after st wire out app res /\
      result_bounds (B.as_seq after res) (B.length wire) (B.length app)})
    (fallback:Handshake.fallback_output false{
      (B.get after res 3 == 2ul /\ B.get after res 1 == 0ul ==>
        (match fallback with
         | Some length -> B.live closed out /\ alert_output after st 1uy 0uy (B.as_seq closed out) length closed
         | None -> True))})
    (registered_ok:bool)
  : GTot (result:Application.input_result{reported_application_input after res fallback result /\
        Snapshot.valid_receive_report live (Some result)} &
      next:Application.connection{Application.next c at (Application.Input result registered_ok) == Some next /\
        next.socket.position == Snapshot.receive_position live (Some result) registered_ok /\
        (match result with
         | Application.ShutdownOutputFailed consumed ->
             next.socket.position == Handshake.Removed /\
             next.socket.drive.wire_pending + consumed == c.socket.drive.wire_pending /\
             next.socket.drive.request_pending == c.socket.drive.request_pending /\
             next.socket.drive.output_pending == 0
         | _ -> True)} &
      data:Spec.bytes{
        S.length data == Snapshot.receive_observed_length (Some result) /\
        native_application_receive_bytes after closed out app res result data} &
      observation:Streams.observed_history at next
        (Application.Step trace at (Application.Input result registered_ok) next){
          observation == Streams.ObserveStep prior at (Application.Input result registered_ok) next data} &
      step:Reactor.transition at (Reactor.Established c) (Reactor.Established next){
        (let reactor_prior = Reactor.ApplicationHistory trace prior in
         let seen = Reactor.advance reactor_prior at step in
         let updated = Snapshot.after_application_receive live (Some result) data registered_ok in
         seen == Reactor.ApplicationHistory (Application.Step trace at (Application.Input result registered_ok) next) observation /\
         Snapshot.agrees seen updated /\ Reactor.written_wire seen == Reactor.written_wire reactor_prior /\
         (Reactor.driving (Reactor.Established next) ==>
           Snapshot.permits (Some (Snapshot.capture live)) (Snapshot.capture updated)))}) =
  let reactor_prior = Reactor.ApplicationHistory trace prior in
  Snapshot.capture_agrees reactor_prior live;
  let (| result, next, _ |) =
    apply_native_application_report trace at before after st wire out app res fallback registered_ok in
  let event = Application.Input result registered_ok in
  let bytes : (data:Spec.bytes{S.length data == Snapshot.receive_observed_length (Some result) /\
        native_application_receive_bytes after closed out app res result data} &
      observed:Streams.observed_history at next (Application.Step trace at event next){
        observed == Streams.ObserveStep prior at event next data}) =
    match result with
    | Application.Delivered _ payload ->
        let (| data, observed |) = observe_buffer_prefix prior at event next after app payload in
        (| data, observed |)
    | Application.Terminal _ emitted ->
        let h = if B.get after res 3 = 2ul && B.get after res 1 = 0ul then closed else after in
        let (| data, observed |) = observe_buffer_prefix prior at event next h out emitted in
        (| data, observed |)
    | _ -> (| S.empty, Streams.ObserveStep prior at event next S.empty |) in
  let (| data, observed |) = bytes in
  let (| _, step |) = Snapshot.advance_live_application_receive reactor_prior at live (Some result) data registered_ok in
  (| result, next, data, observed, step |)

noextract type response_content (reply:Application.reply) = {
  header_bytes: h:Spec.bytes{S.length h <= 512};
  body_bytes: b:Spec.bytes{S.length header_bytes + S.length b == reply.length};
}

private let parsed_content (reply:option Application.reply) : Type0 =
  match reply with
  | None -> unit
  | Some selected -> response_content selected

noextract let observed_http_content (h:HS.mem) (request header blob:ibuf)
    (entries:B.buffer U32.t) (res:HTTP.res10)
    (reply:option Application.reply) (content:parsed_content reply) : prop =
  match reply with
  | None -> True
  | Some selected ->
      let pieces:response_content selected = content in
      public_reply_report h request header blob entries res /\ B.length header == 4096 /\
      pieces.header_bytes == reported_header h header res /\
      pieces.body_bytes == reported_body h blob res

noextract noeq type active_response : #at:nat -> #c:Application.connection -> #trace:Application.history at c ->
    Streams.observed_history at c trace -> reply:Application.reply{c.active_reply == Some reply} ->
    response_content reply -> Type u#1 =
  | ParsedResponse :
      #now:nat -> #before:Application.connection -> #trace:Application.history now before ->
      prior:Streams.observed_history now before trace -> at:nat{now <= at} ->
      h:HS.mem ->
      request:ibuf{B.live h request /\ B.as_seq h request == (Streams.collect_observed_bytes prior).request.pending} ->
      entries:B.buffer U32.t{B.live h entries} -> header:ibuf{B.live h header} -> blob:ibuf{B.live h blob} ->
      res:HTTP.res10{B.live h res} -> reply:Application.reply{reported_http_parse h res (Some reply)} ->
      contents:response_content reply{observed_http_content h request header blob entries res (Some reply) contents} ->
      after:Application.connection{Application.next before at (Application.Parse (Some reply)) == Some after /\
        after.active_reply == Some reply} ->
      active_response (Streams.ObserveStep prior at (Application.Parse (Some reply)) after S.empty) reply contents
  | KeepResponse :
      #now:nat -> #before:Application.connection -> #trace:Application.history now before ->
      #prior:Streams.observed_history now before trace ->
      #reply:Application.reply{before.active_reply == Some reply} -> #contents:response_content reply ->
      active_response prior reply contents -> at:nat{now <= at} -> event:Application.event ->
      after:Application.connection{Application.next before at event == Some after /\ after.active_reply == Some reply} ->
      data:Spec.bytes{S.length data == Streams.observed_length before after event} ->
      active_response (Streams.ObserveStep prior at event after data) reply contents

private let parsed_response_witness (#at:nat) (#c:Application.connection)
    (#trace:Application.history at c) (seen:Streams.observed_history at c trace)
    (reply:option Application.reply{c.active_reply == reply}) (content:parsed_content reply) : Type u#1 =
  match reply with
  | None -> FStar.Universe.raise_t u#0 u#1 unit
  | Some selected -> active_response seen selected content

noextract let parsed_reply_view (reply:option Application.reply) (content:parsed_content reply)
  : Tot (selected:option Snapshot.reply_view{Snapshot.reply_metadata selected == reply}) =
  match reply with
  | None -> None
  | Some selected ->
      let pieces:response_content selected = content in
      Some {
        Snapshot.consumed = selected.consumed;
        Snapshot.header = pieces.header_bytes;
        Snapshot.body = pieces.body_bytes;
        Snapshot.close = selected.close;
      }

noextract let observe_native_http_parse
    (#now:nat) (#c:Application.connection{c.socket.position == Handshake.Driving /\
      Application.action c == Driver.ParseRequest})
    (#trace:Application.history now c) (prior:Streams.observed_history now c trace) (at:nat{now <= at})
    (live:Snapshot.iteration{Snapshot.agrees (Reactor.ApplicationHistory trace prior) live})
    (h:HS.mem)
    (request:ibuf{B.live h request /\ B.length request == c.socket.drive.request_pending /\
      B.as_seq h request == (Streams.collect_observed_bytes prior).request.pending})
    (entries:B.buffer U32.t{B.live h entries})
    (header:ibuf{B.live h header /\ B.length header == 4096})
    (blob:ibuf{B.live h blob})
    (res:HTTP.res10{B.live h res /\ HTTP.response h request header entries res /\
      (B.get h res 0 == 1ul ==> public_reply_report h request header blob entries res)})
  : GTot (reply:option Application.reply{reported_http_parse h res reply} &
      next:Application.connection{Application.next c at (Application.Parse reply) == Some next /\
        next.active_reply == reply} &
      content:parsed_content reply{observed_http_content h request header blob entries res reply content} &
      observation:Streams.observed_history at next (Application.Step trace at (Application.Parse reply) next){
        observation == Streams.ObserveStep prior at (Application.Parse reply) next S.empty} &
      (witness:parsed_response_witness observation reply content &
       step:Reactor.transition at (Reactor.Established c) (Reactor.Established next){
        Reactor.advance (Reactor.ApplicationHistory trace prior) at step ==
          Reactor.ApplicationHistory (Application.Step trace at (Application.Parse reply) next) observation /\
        (Reactor.driving (Reactor.Established next) ==>
          (let after = Snapshot.after_http_parse live (parsed_reply_view reply content) in
           Snapshot.agrees (Reactor.advance (Reactor.ApplicationHistory trace prior) at step) after /\
           Snapshot.permits (Some (Snapshot.capture live)) (Snapshot.capture after))) /\
        (next.socket.position == Handshake.Removed <==> (None? reply /\ S.length live.request == 8192))})) =
  Application.reachable_application_driver trace;
  let (| reply, next, _ |) = apply_http_report trace at h request entries header blob res in
  let event = Application.Parse reply in
  let seen = Streams.ObserveStep prior at event next S.empty in
  let reactor_prior = Reactor.ApplicationHistory trace prior in
  match reply with
  | None -> begin
      let (| _, step |) = Reactor.observe_live_parse reactor_prior at (B.as_seq h request) Reactor.ParseIncomplete in
      let after = Snapshot.after_http_parse live None in
      Snapshot.parsed_snapshot_agrees reactor_prior at live None step;
      let _ = if Reactor.driving (Reactor.Established next) then
        Snapshot.continuing_capture_decreases reactor_prior at step live after
       else () in
      (| reply, next, (), seen, (| FStar.Universe.raise_val u#0 u#1 (), step |) |)
    end
  | Some selected -> begin
      let (| _, step |) = Reactor.observe_live_parse reactor_prior at (B.as_seq h request) (Reactor.ParseReply selected) in
      let content = {header_bytes = reported_header h header res; body_bytes = reported_body h blob res} in
      let witness = ParsedResponse prior at h request entries header blob res selected content next in
      let view = parsed_reply_view reply content in
      let after = Snapshot.after_http_parse live view in
      Snapshot.parsed_snapshot_agrees reactor_prior at live view step;
      Snapshot.continuing_capture_decreases reactor_prior at step live after;
      (| reply, next, content, seen, (| witness, step |) |)
    end

(* Use the selected response and the live cursor to identify the chunk
   passed to seal, then record the exact ciphertext in the output history. *)
noextract let observe_native_application_seal
    (#now:nat) (#c:Application.connection{c.socket.position == Handshake.Driving /\
      Application.action c == Driver.Respond /\ 0 < c.socket.drive.response_remaining})
    (#trace:Application.history now c) (prior:Streams.observed_history now c trace) (at:nat{now <= at})
    (reply:Application.reply{c.active_reply == Some reply /\ c.socket.drive.response_remaining <= reply.length})
    (content:response_content reply) (witness:active_response prior reply content)
    (live:Snapshot.iteration{Snapshot.agrees (Reactor.ApplicationHistory trace prior) live})
    (selected:Snapshot.reply_view{live.reply == Some selected /\
      selected.header == content.header_bytes /\ selected.body == content.body_bytes})
    (before after:HS.mem) (st:stb{B.live before st /\ B.live after st})
    (model:TLS.handshake_model{live.suite == Some model.suite})
    (plain:ibuf{B.live before plain /\ B.length plain ==
        (if c.socket.drive.response_remaining <= 16384 then c.socket.drive.response_remaining else 16384) /\
      B.as_seq before plain == Chunks.response_chunk 16384 selected.header selected.body live.sent})
    (out:ibuf{B.live after out /\ B.length out == 20480})
    (written:nat{TLS.sent_application before after st plain out model written})
  : GTot (next:Application.connection{Application.next c at Application.Seal == Some next /\
      next.active_reply == Some reply /\
      next.socket.drive.output_pending == written /\
      next.socket.drive.response_remaining + B.length plain == c.socket.drive.response_remaining} &
      data:Spec.bytes{written <= B.length out /\ S.length data == written /\
        data == S.slice (B.as_seq after out) 0 written} &
      observation:Streams.observed_history at next (Application.Step trace at Application.Seal next){
        observation == Streams.ObserveStep prior at Application.Seal next data} &
      witness:active_response observation reply content &
      step:Reactor.transition at (Reactor.Established c) (Reactor.Established next){
        step == Reactor.ApplicationStep Application.Seal next data /\
        Reactor.advance (Reactor.ApplicationHistory trace prior) at step ==
          Reactor.ApplicationHistory (Application.Step trace at Application.Seal next) observation /\
        Reactor.queued_wire (Reactor.advance (Reactor.ApplicationHistory trace prior) at step) == data /\
        0 < B.length plain /\ B.length plain <= Snapshot.response_remaining live /\
        (let updated = Snapshot.after_successful_seal live (B.length plain) data in
         Snapshot.agrees (Reactor.advance (Reactor.ApplicationHistory trace prior) at step) updated /\
         live.suite == Some (B.get before st (U32.v o_suite)) /\
         updated.suite == Some (B.get after st (U32.v o_suite)) /\
         Snapshot.permits (Some (Snapshot.capture live)) (Snapshot.capture updated))}) =
  let reactor_prior = Reactor.ApplicationHistory trace prior in
  Snapshot.capture_agrees reactor_prior live;
  let _ = Snapshot.response_chunk_for_snapshot reactor_prior live selected in
  let (| next, _ |) = apply_application_seal_report trace at before after st model plain out written in
  let (| data, seen |) = observe_buffer_prefix prior at Application.Seal next after out written in
  let (| _, step |) = Reactor.observe_live_seal reactor_prior at (B.as_seq before plain) data in
  Snapshot.sealed_snapshot_agrees reactor_prior at live (B.length plain) data step;
  let next_live = Snapshot.after_successful_seal live (B.length plain) data in
  Snapshot.continuing_capture_decreases reactor_prior at step live next_live;
  (| next, data, seen, KeepResponse witness at Application.Seal next data, step |)

(* The checked write updates only the queued suffix. Keep the same
   native parse witness for the next seal. *)
noextract let advance_native_response_write
    (#now:nat) (#c:Application.connection{c.socket.position == Handshake.Driving})
    (#trace:Application.history now c) (prior:Streams.observed_history now c trace) (at:nat{now <= at})
    (reply:Application.reply{c.active_reply == Some reply})
    (content:response_content reply) (witness:active_response prior reply content)
    (live:Snapshot.iteration{Snapshot.agrees (Reactor.ApplicationHistory trace prior) live /\
      Driver.next_action (Snapshot.capture live) true (Some? live.reply) == Driver.WriteTls})
    (selected:Snapshot.reply_view{live.reply == Some selected /\
      selected.header == content.header_bytes /\ selected.body == content.body_bytes})
    (written:Spec.bytes{0 < S.length written /\ S.length written <= S.length live.queued /\
      written == S.slice live.queued 0 (S.length written)})
  : GTot (next:Application.connection{Reactor.driving (Reactor.Established next) /\ next.active_reply == Some reply} &
      step:Reactor.transition at (Reactor.Established c) (Reactor.Established next){
        (let next_live = Snapshot.after_positive_write live (S.length written) in
         Snapshot.agrees (Reactor.advance (Reactor.ApplicationHistory trace prior) at step) next_live /\
         next_live.reply == Some selected /\ next_live.sent == live.sent /\
         Snapshot.permits (Some (Snapshot.capture live)) (Snapshot.capture next_live)) /\
        Reactor.written_wire (Reactor.advance (Reactor.ApplicationHistory trace prior) at step) ==
          S.append (Reactor.written_wire (Reactor.ApplicationHistory trace prior)) written} &
      advanced:Application.history at next &
      observation:Streams.observed_history at next advanced{
        Reactor.advance (Reactor.ApplicationHistory trace prior) at step == Reactor.ApplicationHistory advanced observation} &
      active_response observation reply content) =
  let reactor_prior = Reactor.ApplicationHistory trace prior in
  let (| _, step |) = Snapshot.advance_live_positive_write reactor_prior at live written in
  let Reactor.ApplicationStep event next bytes = step in
  let seen = Streams.ObserveStep prior at event next bytes in
  let Reactor.ApplicationHistory _ _ = Reactor.advance reactor_prior at step in
  (| next, step, Application.Step trace at event next, seen, KeepResponse witness at event next bytes |)

(* A retained write retry carries the native selection across the poll
   boundary. The writable wake starts with the same queued suffix. *)
noextract let suspend_and_resume_native_response
    (#now:nat) (#c:Application.connection{c.socket.position == Handshake.Driving})
    (#trace:Application.history now c) (prior:Streams.observed_history now c trace)
    (reply:Application.reply{c.active_reply == Some reply})
    (content:response_content reply) (witness:active_response prior reply content)
    (live:Snapshot.iteration{Snapshot.agrees (Reactor.ApplicationHistory trace prior) live /\
      Driver.next_action (Snapshot.capture live) true (Some? live.reply) == Driver.WriteTls})
    (selected:Snapshot.reply_view{live.reply == Some selected /\
      selected.header == content.header_bytes /\ selected.body == content.body_bytes})
    (stalled:nat{now <= stalled})
    (registered_ok:bool{live.registered = Events.WatchWrite || registered_ok})
    (at:nat{stalled <= at}) (ready:Events.socket_readiness{ready.writable /\ not ready.hung_up})
  : GTot (paused:Application.connection{paused.socket.position == Handshake.Waiting /\
        paused.socket.registered == Events.WatchWrite /\ paused.active_reply == Some reply} &
      pause:Reactor.transition stalled (Reactor.Established c) (Reactor.Established paused){
        Reactor.transport_event pause == Some (Handshake.SocketWrite Handshake.Retry registered_ok)} &
      next:Application.connection{Reactor.driving (Reactor.Established next) /\
        Reactor.action (Reactor.Established next) == Driver.WriteTls /\ next.active_reply == Some reply} &
      resume:Reactor.transition at (Reactor.Established paused) (Reactor.Established next){
        Reactor.observation_bytes resume == S.empty /\
        (let prior = Reactor.ApplicationHistory trace prior in
         let after = Reactor.advance (Reactor.advance prior stalled pause) at resume in
         let next_live = Snapshot.after_writable_notification (Snapshot.after_write_retry live) in
         Snapshot.agrees after next_live /\
         next_live.reply == Some selected /\ next_live.sent == live.sent /\ next_live.queued == live.queued /\
         Reactor.written_wire after == Reactor.written_wire prior)} &
      (advanced:Application.history at next &
       observation:Streams.observed_history at next advanced{
         Reactor.advance (Reactor.advance (Reactor.ApplicationHistory trace prior) stalled pause) at resume ==
           Reactor.ApplicationHistory advanced observation} &
       active_response observation reply content)) =
  let reactor_prior = Reactor.ApplicationHistory trace prior in
  let (| _, pause, _ |) = Snapshot.stop_live_write reactor_prior stalled live Handshake.Retry registered_ok in
  let Reactor.ApplicationStep event paused bytes = pause in
  let paused_trace = Application.Step trace stalled event paused in
  let paused_seen = Streams.ObserveStep prior stalled event paused bytes in
  let paused_live = Snapshot.after_write_retry live in
  let paused_witness = KeepResponse witness stalled event paused bytes in
  let reactor_paused = Reactor.ApplicationHistory paused_trace paused_seen in
  let (| _, resume |) = Snapshot.resume_live_writable reactor_paused at ready paused_live in
  let Reactor.ApplicationStep event next bytes = resume in
  let advanced = Application.Step paused_trace at event next in
  let seen = Streams.ObserveStep paused_seen at event next bytes in
  (| paused, pause, next, resume, (| advanced, seen, KeepResponse paused_witness at event next bytes |) |)
#pop-options
