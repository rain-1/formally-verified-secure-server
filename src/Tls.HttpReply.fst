module Tls.HttpReply

open FStar.Mul
module S = FStar.Seq
module TLS = Tls.Trace
module Chunks = Tls.ResponseChunk
module Egress = Tls.SocketEgress
module Ingress = Tls.SocketIngress
module Driver = Tls.DriverProgress
open Tls.State
open Tls.Crypto
open Tls.Sequence

#set-options "--fuel 2 --ifuel 1 --split_queries always --z3rlimit 300"

let records_needed (bytes:nat) : Tot nat = (bytes + 16383) / 16384

private let chunk (header:Chunks.wire{S.length header <= 16384}) (body:Chunks.wire)
    (offset:nat{offset < S.length header + S.length body})
  : GTot (bytes:Chunks.wire{
      let remaining = S.length header + S.length body - offset in
      S.length bytes == (if remaining <= 16384 then remaining else 16384) /\
      bytes == S.slice (S.append header body) offset (offset + S.length bytes)}) =
  Chunks.response_chunk_exact 16384 header body offset;
  Chunks.response_chunk 16384 header body offset

private let one_record_uses_one_budget_unit (remaining:pos)
  : Lemma (records_needed remaining ==
      1 + records_needed (remaining - (if remaining <= 16384 then remaining else 16384))) =
  ()

(* The history ties every emitted record to the next slice of the HTTP
   response and the exact native write sequence used to seal it. *)
noextract
type sealed_reply (model:TLS.handshake_model) (header:Chunks.wire{S.length header <= 16384})
    (body:Chunks.wire) (first:state_bytes) : state_bytes -> nat -> nat -> Egress.wire -> Type0 =
  | BeginReply : sealed_reply model header body first first 0 0 S.empty
  | SealReplyRecord :
      #before:state_bytes ->
      #offset:nat{offset < S.length header + S.length body} ->
      #records:nat -> #staged:Egress.wire ->
      prior:sealed_reply model header body first before offset records staged ->
      after:state_bytes{TLS.application_record_step model before after TLS.ServerToClient} ->
      sealed_reply model header body first after (offset + S.length (chunk header body offset)) (records + 1)
        (S.append staged (TLS.modeled_server_application_at model
          (TLS.server_sequence before) (chunk header body offset)))

let rec sealed_reply_counts (model:TLS.handshake_model) (header:Chunks.wire{S.length header <= 16384})
    (body:Chunks.wire) (first:state_bytes) (#state:state_bytes) (#offset #records:nat) (#staged:Egress.wire)
    (history:sealed_reply model header body first state offset records staged)
  : Lemma
      (ensures offset <= S.length header + S.length body /\
        records + records_needed (S.length header + S.length body - offset) ==
          records_needed (S.length header + S.length body) /\
        sequence_value (TLS.server_sequence state) == sequence_value (TLS.server_sequence first) + records /\
        TLS.client_sequence state == TLS.client_sequence first)
      (decreases history) =
  match history with
  | BeginReply -> ()
  | SealReplyRecord #_ #_ #_ #_ #_ #cursor #_ #_ prior _ ->
      sealed_reply_counts model header body first prior;
      one_record_uses_one_budget_unit (S.length header + S.length body - cursor)

noextract let rec sealed_reply_plaintext (model:TLS.handshake_model)
    (header:Chunks.wire{S.length header <= 16384}) (body:Chunks.wire) (first:state_bytes)
    (#state:state_bytes) (#offset #records:nat) (#staged:Egress.wire)
    (history:sealed_reply model header body first state offset records staged)
  : GTot (bytes:Chunks.wire & Chunks.response_history 16384 header body offset bytes)
      (decreases history) =
  match history with
  | BeginReply -> (| S.empty, Chunks.ResponseStart |)
  | SealReplyRecord #_ #_ #_ #_ #_ #cursor #_ #_ prior _ ->
      let (| bytes, earlier |) = sealed_reply_plaintext model header body first prior in
      (| S.append bytes (chunk header body cursor), Chunks.StageChunk earlier |)

noextract let completed_reply_plaintext (model:TLS.handshake_model)
    (header:Chunks.wire{S.length header <= 16384}) (body:Chunks.wire) (first:state_bytes)
    (#state:state_bytes) (#records:nat) (#staged:Egress.wire)
    (history:sealed_reply model header body first state (S.length header + S.length body) records staged)
  : GTot (bytes:Chunks.wire{bytes == S.append header body}) =
  let (| bytes, plaintext_history |) = sealed_reply_plaintext model header body first history in
  Chunks.staged_plaintext_is_exact 16384 header body plaintext_history;
  bytes

(* Use the postcondition of the public seal call for one staged record. *)
noextract let account_public_seal
    (model:TLS.handshake_model) (header:Chunks.wire{S.length header <= 16384})
    (body:Chunks.wire) (#first #before:state_bytes)
    (#offset:nat{offset < S.length header + S.length body}) (#records:nat) (#staged:Egress.wire)
    (history:sealed_reply model header body first before offset records staged)
    (after:state_bytes{TLS.application_record_step model before after TLS.ServerToClient})
    (record:Egress.wire{record == TLS.modeled_server_application_at model
      (TLS.server_sequence before) (chunk header body offset)})
  : GTot (sealed_reply model header body first after (offset + S.length (chunk header body offset))
      (records + 1) (S.append staged record)) =
  SealReplyRecord history after

(* The callback is the projection of a successful public TLS seal onto
   its updated native state. The emitted bytes then follow from that
   call's exact output contract. *)
noextract let seal_service (model:TLS.handshake_model) =
  (before:state_bytes{TLS.application_state before model /\
     write_sequence_in_range model.suite (TLS.server_sequence before)} ->
   plain:Chunks.wire{0 < S.length plain /\ S.length plain <= 16384} ->
   GTot (after:state_bytes{TLS.application_record_step model before after TLS.ServerToClient} &
     record:Egress.wire{record == TLS.modeled_server_application_at model (TLS.server_sequence before) plain}))

(* The queue is drained after each seal by the existing model of partial
   writes and writable resumptions. Each drain starts with the exact
   bytes reported by the seal callback. *)
private let rec send_remaining_reply
    (model:TLS.handshake_model) (header:Chunks.wire{S.length header <= 16384})
    (body:Chunks.wire) (#first:state_bytes) (#records:nat) (#staged #sent:Egress.wire)
    (offset:nat{offset <= S.length header + S.length body})
    (state:state_bytes{TLS.application_state state model /\
      sequence_value (TLS.server_sequence state) +
        records_needed (S.length header + S.length body - offset) <= write_sequence_limit model.suite})
    (sealed:sealed_reply model header body first state offset records staged)
    (output:Egress.egress_history 20480 Egress.Sending staged sent S.empty)
    (driver:Driver.drive_state{driver.output_pending == 0 /\
      driver.response_remaining == S.length header + S.length body - offset /\
      Driver.next_action driver true true == Driver.Respond})
    (seal:seal_service model) (write:Driver.writable_service)
  : GTot (
      final_state:state_bytes{TLS.application_state final_state model} &
      final_driver:Driver.drive_state{
        final_driver.wire_pending == driver.wire_pending /\
        final_driver.request_pending == driver.request_pending /\
        final_driver.mode == driver.mode /\
        final_driver.output_pending == 0 /\ final_driver.response_remaining == 0 /\
        Driver.next_action final_driver true true == Driver.Respond} &
      count:nat &
      stream:Egress.wire &
      (sealed_reply model header body first final_state (S.length header + S.length body) count stream &
       Egress.egress_history 20480 Egress.Sending stream stream S.empty))
    (decreases (S.length header + S.length body - offset)) =
  let size = S.length header + S.length body in
  if offset = size then begin
    Egress.egress_conserves_staged_bytes 20480 output;
    S.append_empty_r sent;
    (| state, driver, records, staged, (sealed, output) |)
  end else begin
    let remaining = size - offset in
    let plain = chunk header body offset in
    one_record_uses_one_budget_unit remaining;
    write_sequence_guard model.suite (TLS.server_sequence state);
    let (| next, record |) = seal state plain in
    let sent_record = account_public_seal model header body sealed next record in
    let queued = Egress.Stage output record false in
    let writing = {driver with
      response_remaining = remaining - S.length plain;
      output_pending = S.length record;
    } in
    let (| drained, _, done_output |) = Driver.drain_tls_output writing queued write in
    send_remaining_reply model header body (offset + S.length plain) next sent_record done_output drained seal write
  end

(* Retiring the response ends with all its records sent and the consumed
   request head removed. The rest of the authenticated HTTP byte stream
   stays pending for the next response. *)
noextract let completed_keep_alive_reply
    (model:TLS.handshake_model) (header:Chunks.wire{S.length header <= 16384}) (body:Chunks.wire)
    (state:state_bytes) (accepted retired request:Ingress.wire)
    (consumed:pos{consumed <= S.length request}) =
  (final_state:state_bytes{TLS.application_state final_state model /\
      TLS.client_sequence final_state == TLS.client_sequence state /\
      sequence_value (TLS.server_sequence final_state) == sequence_value (TLS.server_sequence state) +
        records_needed (S.length header + S.length body)} &
    stream:Egress.wire &
    sealed_reply model header body state final_state (S.length header + S.length body)
      (records_needed (S.length header + S.length body)) stream &
    Egress.egress_history 20480 Egress.Sending stream stream S.empty &
    Ingress.ingress_history 8192 true accepted
      (S.append retired (S.slice request 0 consumed)) (S.slice request consumed (S.length request)))

noextract let send_and_retire_reply
    (model:TLS.handshake_model)
    (header:Chunks.wire{S.length header <= 16384}) (body:Chunks.wire)
    (state:state_bytes{TLS.application_state state model /\
      sequence_value (TLS.server_sequence state) + records_needed (S.length header + S.length body) <=
        write_sequence_limit model.suite})
    (driver:Driver.drive_state{driver.output_pending == 0 /\
      driver.response_remaining == S.length header + S.length body /\
      Driver.next_action driver true true == Driver.Respond})
    (#accepted #retired #request:Ingress.wire{S.length request == driver.request_pending})
    (input:Ingress.ingress_history 8192 true accepted retired request)
    (consumed:pos{consumed <= S.length request})
    (seal:seal_service model) (write:Driver.writable_service)
  : GTot (completed_keep_alive_reply model header body state accepted retired request consumed) =
  let (| next, _, count, stream, (sealed, output) |) =
    send_remaining_reply model header body 0 state BeginReply Egress.EgressStart driver seal write in
  sealed_reply_counts model header body state sealed;
  (| next, stream, sealed, output, Ingress.CoreInput input consumed true |)

noextract let close_service (model:TLS.handshake_model) =
  (before:state_bytes{TLS.application_state before model} ->
   GTot (after:state_bytes & alert:Egress.wire{TLS.close_notify_step model before after alert}))

(* The terminal queue contains only the close alert. The earlier response
   records have already drained, and buffered requests stay owned for
   teardown without being passed to another parser call. *)
noextract type completed_closing_reply
    (model:TLS.handshake_model) (header:Chunks.wire{S.length header <= 16384}) (body:Chunks.wire)
    (state:state_bytes) (driver:Driver.drive_state) (accepted retired request:Ingress.wire) = {
  response_state: next:state_bytes{
    sequence_value (TLS.server_sequence next) == sequence_value (TLS.server_sequence state) +
      records_needed (S.length header + S.length body) /\
    TLS.client_sequence next == TLS.client_sequence state};
  close_state: state_bytes;
  response_wire: Egress.wire;
  alert_wire: alert:Egress.wire{TLS.close_notify_step model response_state close_state alert};
  records: sealed_reply model header body state response_state (S.length header + S.length body)
    (records_needed (S.length header + S.length body)) response_wire;
  closing_writes: writes:nat{writes <= S.length alert_wire};
  shutdown: history:Egress.egress_history 20480 Egress.Shutdown
    (S.append response_wire alert_wire) (S.append response_wire alert_wire) S.empty{
    Egress.current_record_writes 20480 history == (S.length alert_wire, closing_writes)};
  linger_driver: after:Driver.drive_state{
    after.wire_pending == driver.wire_pending /\ after.request_pending == driver.request_pending /\
    after.response_remaining == 0 /\ after.output_pending == 0 /\
    after.mode == Driver.Closing /\ Driver.next_action after true false == Driver.Linger};
  stopped_input: Ingress.ingress_history 8192 false accepted retired request;
}

noextract let send_and_close_reply
    (model:TLS.handshake_model)
    (header:Chunks.wire{S.length header <= 16384}) (body:Chunks.wire)
    (state:state_bytes{TLS.application_state state model /\
      sequence_value (TLS.server_sequence state) + records_needed (S.length header + S.length body) <=
        write_sequence_limit model.suite})
    (driver:Driver.drive_state{driver.output_pending == 0 /\
      driver.response_remaining == S.length header + S.length body /\
      Driver.next_action driver true true == Driver.Respond})
    (#accepted #retired #request:Ingress.wire{S.length request == driver.request_pending})
    (input:Ingress.ingress_history 8192 true accepted retired request)
    (seal:seal_service model) (close:close_service model) (write:Driver.writable_service)
  : GTot (completed_closing_reply model header body state driver accepted retired request) =
  let (| response_state, complete, _, stream, (sealed, output) |) =
    send_remaining_reply model header body 0 state BeginReply Egress.EgressStart driver seal write in
  sealed_reply_counts model header body state sealed;
  let (| close_state, alert |) = close response_state in
  let closing = {complete with mode = Driver.Closing; output_pending = S.length alert} in
  assert (Driver.precedes complete closing);
  let queued = Egress.Stage output alert true in
  let (| lingering, writes, drained |) = Driver.drain_tls_output closing queued write in
  {
    response_state = response_state;
    close_state = close_state;
    response_wire = stream;
    alert_wire = alert;
    records = sealed;
    closing_writes = writes;
    shutdown = Egress.FinishShutdown drained;
    linger_driver = lingering;
    stopped_input = Ingress.SocketStop input;
  }
