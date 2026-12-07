module Tls.ReceiveAbi

open FStar.HyperStack.ST
open Tls.Util
open Tls.State
module B = LowStar.Buffer
module Conn = Tls.Conn
module HS = FStar.HyperStack
module Pqc = Tls.PqcServer
module S = FStar.Seq
module U8 = FStar.UInt8
module U32 = FStar.UInt32

#set-options "--fuel 2 --ifuel 1 --z3rlimit 400 --split_queries always"

noextract noeq type receive_mode =
  | Records of ibuf
  | HybridHello

noextract let entropy_length (mode:receive_mode) : Tot nat =
  match mode with | Records _ -> 96 | HybridHello -> 128

noextract let incomplete_input_result (before after:HS.mem) (st:stb) (tr:trb)
    (wire out:ibuf) (res:Conn.resb) : prop =
  Conn.incomplete_record (B.as_seq before wire) ==>
    B.as_seq after st == B.as_seq before st /\ B.as_seq after tr == B.as_seq before tr /\
    B.as_seq after out == B.as_seq before out /\
    B.get after res 0 == 0ul /\ B.get after res 1 == 0ul /\
    B.get after res 2 == 0ul /\ B.get after res 3 == 0ul

noextract let classical_input_result (before after:HS.mem) (st:stb) (tr:trb)
    (chain:ibuf{B.length chain <= 12000}) (key:ibuf{B.length key == 32}) (rnd:ibuf{B.length rnd == 96})
    (wire:ibuf) (out:ibuf{B.length out == 20480}) (app:ibuf) (res:Conn.resb) : prop =
  Conn.result_bounds (B.as_seq after res) (B.length wire) (B.length app) /\
  Conn.handshake_input_result before after st (B.as_seq before wire) res /\
  incomplete_input_result before after st tr wire out res /\
  (Conn.input_authentication_failed before st (B.as_seq before wire) ==>
    B.get after res 3 == 1ul /\ B.get after res 2 == 0ul) /\
  (let phase = phase_at before st in
   ((phase == 0uy \/ phase == 1uy) /\ B.get after res 0 == 0ul ==>
     B.as_seq after st == B.as_seq before st) /\
   ((phase == 1uy \/ phase == 2uy) ==> B.get after st (U32.v o_suite) ==
     B.get before st (U32.v o_suite)) /\
   ((phase == 1uy /\ Conn.compatibility_ccs_record (B.as_seq before wire)) ==>
     B.as_seq after st == B.as_seq before st) /\
   ((phase == 0uy /\ B.get after res 3 == 0ul /\ B.get after res 0 <> 0ul) ==>
     9 <= B.length wire /\
     Conn.reported_server_flight before after st tr chain key
       rnd wire out res (read_be16 (B.as_seq before wire) 3)) /\
   ((phase == 1uy /\ phase_at after st <> 1uy) ==>
     (let wire = B.as_seq before wire in
      5 <= S.length wire /\ S.index wire 0 == 23uy /\
      (let length = read_be16 wire 3 in
       length <= 16640 /\ 5 + length <= S.length wire /\
       Conn.authenticated_client_finished before st wire length /\
       Conn.client_finished_result (B.as_seq before st) (B.as_seq after st)
         (B.as_seq after res) (5 + length)))) /\
   (phase == 2uy ==> Conn.application_input_result before after st wire out app res))

noextract let hybrid_input_result (before after:HS.mem) (st:stb) (tr:trb)
    (chain:ibuf{B.length chain <= 12000}) (key:ibuf{B.length key == 32}) (rnd:ibuf{B.length rnd == 128})
    (wire:ibuf) (out:ibuf{B.length out == 20480}) (res:Conn.resb) : prop =
  phase_at before st == 0uy /\
  Conn.result_bounds (B.as_seq after res) (B.length wire) 0 /\
  Conn.handshake_input_result before after st (B.as_seq before wire) res /\
  incomplete_input_result before after st tr wire out res /\
  (B.get after res 0 == 0ul ==> B.as_seq after st == B.as_seq before st /\
    B.as_seq after tr == B.as_seq before tr /\ B.as_seq after out == B.as_seq before out) /\
  (B.get after res 0 <> 0ul /\ B.get after res 3 == 0ul ==>
    5 <= B.length wire /\
    (let bytes = B.as_seq before wire in
     let consumed = U32.v (B.get after res 0) in
     consumed == 5 + read_be16 bytes 3 /\ 9 <= consumed /\ consumed <= 4105 /\
     S.index bytes 0 == 22uy /\ S.index bytes 5 == 1uy /\ read_be24 bytes 6 == consumed - 9 /\
     Pqc.completed_hybrid_flight (B.as_seq after st) (B.get before st (U32.v o_aesok) = 1uy)
       (S.slice bytes 5 consumed) (B.as_seq before rnd) (B.as_seq before chain) (B.as_seq before key)
       (transcript after st tr) (S.slice (B.as_seq after out) 0 (U32.v (B.get after res 1)))))

(* These records identify the actual buffers and heaps on either side of the
   native calls. Their contents are erased, including heap snapshots and entropy. *)
noextract noeq type input_call = {
  mode: receive_mode;
  before: HS.mem;
  after: HS.mem;
  state: st:stb{B.live before st /\ B.live after st};
  transcript_buffer: tr:trb{B.live before tr /\ B.live after tr};
  chain: data:ibuf{B.live before data /\ B.length data <= 12000};
  key: k:ibuf{B.live before k /\ B.length k == 32};
  entropy: rnd:ibuf{B.live before rnd /\ B.length rnd == entropy_length mode};
  wire: data:ibuf{B.live before data};
  output: out:ibuf{B.live after out /\ B.length out == 20480};
  result: res:Conn.resb{B.live after res};
  checked: proof:unit{(match mode with
    | Records app -> B.live after app /\
        classical_input_result before after state transcript_buffer chain key entropy wire output app result
    | HybridHello -> hybrid_input_result before after state transcript_buffer chain key entropy wire output result)};
}

noextract let captures_input (call:input_call) (mode:receive_mode) (before after:HS.mem)
    (st:stb) (tr:trb) (chain key rnd wire out:ibuf) (res:Conn.resb) : prop =
  call.mode == mode /\ call.before == before /\ call.after == after /\ call.state == st /\
  call.transcript_buffer == tr /\ call.chain == chain /\ call.key == key /\ call.entropy == rnd /\
  call.wire == wire /\ call.output == out /\ call.result == res

private noextract let input_writes (st:stb) (tr:trb) (out app:ibuf) (res:Conn.resb) : B.loc =
  B.loc_union (B.loc_union (B.loc_buffer st) (B.loc_buffer tr))
    (B.loc_union (B.loc_union (B.loc_buffer app) (B.loc_buffer out)) (B.loc_buffer res))

val input :
     st:stb -> tr:trb -> chain:ibuf -> clen:U32.t{U32.v clen == B.length chain /\ U32.v clen <= 12000}
  -> key:ibuf{B.length key == 32} -> rnd:ibuf{B.length rnd == 96}
  -> wire:ibuf -> wire_len:U32.t{U32.v wire_len == B.length wire}
  -> out:ibuf{B.length out == 20480} -> app:ibuf -> app_cap:U32.t{U32.v app_cap == B.length app} -> res:Conn.resb
  -> Stack unit
    (requires fun h -> Conn.input_buffers h st tr chain key rnd wire out app res)
    (ensures fun before _ after -> B.modifies (input_writes st tr out app res) before after /\
      (exists (call:input_call). captures_input call (Records app) before after st tr chain key rnd wire out res))

let input st tr chain clen key rnd wire wire_len out app app_cap res =
  let before = get () in
  Conn.input st tr chain clen key rnd wire wire_len out app app_cap res;
  let after = get () in
  let capture () : Lemma
    (exists (call:input_call). captures_input call (Records app) before after st tr chain key rnd wire out res) =
    let phase = phase_at before st in
    if (phase = 0uy || phase = 1uy) && B.get after res 0 = 0ul then
      assert (Conn.incomplete_record (B.as_seq before wire));
    let call : input_call = {
      mode = Records app; before; after; state = st; transcript_buffer = tr;
      chain; key; entropy = rnd; wire; output = out; result = res; checked = ()} in
    FStar.Classical.exists_intro
      (fun c -> captures_input c (Records app) before after st tr chain key rnd wire out res) call in
  capture ()

(* This is the footprint accepted by the phase-0 hybrid dispatcher. *)
noextract let hybrid_buffers (h:HS.mem) (st:stb) (tr:trb) (chain key rnd wire out:ibuf)
    (res:Conn.resb) : prop =
  phase_at h st == 0uy /\
  B.live h st /\ B.live h tr /\ B.live h chain /\ B.live h key /\ B.live h rnd /\
  B.live h wire /\ B.live h out /\ B.live h res /\
  B.disjoint st tr /\ B.disjoint st chain /\ B.disjoint st key /\ B.disjoint st rnd /\
  B.disjoint st wire /\ B.disjoint st out /\ B.disjoint st res /\
  B.disjoint tr chain /\ B.disjoint tr key /\ B.disjoint tr rnd /\ B.disjoint tr wire /\
  B.disjoint tr out /\ B.disjoint tr res /\ B.disjoint chain key /\ B.disjoint chain rnd /\
  B.disjoint chain out /\ B.disjoint chain res /\ B.disjoint key rnd /\ B.disjoint key out /\
  B.disjoint key res /\ B.disjoint rnd wire /\ B.disjoint rnd out /\ B.disjoint rnd res /\
  B.disjoint wire out /\ B.disjoint wire res /\ B.disjoint out res

private noextract let hybrid_writes (st:stb) (tr:trb) (out:ibuf) (res:Conn.resb) : B.loc =
  B.loc_union (B.loc_union (B.loc_buffer st) (B.loc_buffer tr))
    (B.loc_union (B.loc_buffer out) (B.loc_buffer res))

val input_hello :
     st:stb -> tr:trb -> chain:ibuf -> clen:U32.t{U32.v clen == B.length chain /\ U32.v clen <= 12000}
  -> key:ibuf{B.length key == 32} -> rnd:ibuf{B.length rnd == 128}
  -> wire:ibuf -> wire_len:U32.t{U32.v wire_len == B.length wire}
  -> out:ibuf{B.length out == 20480} -> res:Conn.resb
  -> Stack unit
    (requires fun h -> hybrid_buffers h st tr chain key rnd wire out res)
    (ensures fun before _ after -> B.modifies (hybrid_writes st tr out res) before after /\
      (exists (call:input_call). captures_input call HybridHello before after st tr chain key rnd wire out res))

let input_hello st tr chain clen key rnd wire wire_len out res =
  let before = get () in
  Tls.PqcConn.input_hello st tr chain clen key rnd wire wire_len out res;
  let after = get () in
  let capture () : Lemma
    (exists (call:input_call). captures_input call HybridHello before after st tr chain key rnd wire out res) =
    let call : input_call = {
      mode = HybridHello; before; after; state = st; transcript_buffer = tr;
      chain; key; entropy = rnd; wire; output = out; result = res; checked = ()} in
    FStar.Classical.exists_intro (fun c -> captures_input c HybridHello before after st tr chain key rnd wire out res) call in
  capture ()

noextract noeq type seal_call = {
  seal_before: HS.mem;
  seal_after: HS.mem;
  seal_state: st:stb{B.live seal_before st /\ B.live seal_after st};
  seal_plain: plain:ibuf{B.live seal_before plain /\ B.length plain <= 16384};
  seal_out: out:ibuf{B.live seal_after out /\ B.length out >= B.length seal_plain + 22};
  seal_word: n:U32.t{
    if n = 0ul then
      ~(write_record_ready (B.as_seq seal_before seal_state)) /\
      B.as_seq seal_after seal_state == B.as_seq seal_before seal_state
    else Conn.successful_application_seal seal_before seal_after seal_state seal_plain seal_out (U32.v n)};
}

noextract let captures_seal (call:seal_call) (before after:HS.mem) (st:stb)
    (plain out:ibuf) (word:U32.t) : prop =
  call.seal_before == before /\ call.seal_after == after /\ call.seal_state == st /\
  call.seal_plain == plain /\ call.seal_out == out /\ call.seal_word == word

noextract let seal_call_bytes (call:seal_call)
  : GTot (bytes:S.seq U8.t{S.length bytes == U32.v call.seal_word}) =
  let output = B.as_seq call.seal_after call.seal_out in
  S.lemma_len_slice output 0 (U32.v call.seal_word);
  S.slice output 0 (U32.v call.seal_word)

val seal_app : st:stb -> plain:ibuf -> len:U32.t{U32.v len == B.length plain /\ U32.v len <= 16384}
  -> out:ibuf{B.length out >= U32.v len + 22}
  -> Stack U32.t
    (requires fun h -> B.live h st /\ B.live h plain /\ B.live h out /\
      B.disjoint st plain /\ B.disjoint st out /\ B.disjoint plain out)
    (ensures fun before word after ->
      B.modifies (B.loc_union (B.loc_buffer out) (B.loc_buffer st)) before after /\
      (word <> 0ul <==> write_record_ready (B.as_seq before st)) /\
      (word = 0ul ==> B.as_seq after st == B.as_seq before st) /\
      (exists (call:seal_call). captures_seal call before after st plain out word))

let seal_app st plain len out =
  let before = get () in
  let word = Conn.seal_app st plain len out in
  let after = get () in
  let capture () : Lemma
    (exists (call:seal_call). captures_seal call before after st plain out word) =
    let call : seal_call = {seal_before = before; seal_after = after; seal_state = st;
      seal_plain = plain; seal_out = out; seal_word = word} in
    FStar.Classical.exists_intro (fun c -> captures_seal c before after st plain out word) call in
  capture ();
  word

noextract noeq type close_call = {
  close_before: HS.mem;
  close_after: HS.mem;
  close_state: st:stb{B.live close_before st /\ B.live close_after st};
  close_output: out:ibuf{B.length out >= 24 /\ B.live close_after out};
  close_word: n:U32.t{
    (if phase_at close_before close_state = 0uy then n == 7ul else n == 0ul \/ n == 24ul) /\
    alert_output close_before close_state 1uy 0uy (B.as_seq close_after close_output) (U32.v n) close_after};
}

noextract let captures_close (call:close_call) (before after:HS.mem) (st:stb) (out:ibuf) (word:U32.t) : prop =
  call.close_before == before /\ call.close_after == after /\ call.close_state == st /\
  call.close_output == out /\ call.close_word == word

noextract let close_call_bytes (call:close_call)
  : GTot (bytes:S.seq U8.t{S.length bytes == U32.v call.close_word}) =
  let output = B.as_seq call.close_after call.close_output in
  S.lemma_len_slice output 0 (U32.v call.close_word);
  S.slice output 0 (U32.v call.close_word)

val close_notify : st:stb -> out:ibuf{B.length out >= 24}
  -> Stack U32.t
    (requires fun h -> B.live h st /\ B.live h out /\ B.disjoint st out)
    (ensures fun before word after ->
      B.modifies (B.loc_union (B.loc_buffer out) (B.loc_buffer st)) before after /\
      U32.v word <= 24 /\ alert_output before st 1uy 0uy (B.as_seq after out) (U32.v word) after /\
      (exists (call:close_call). captures_close call before after st out word))

let close_notify st out =
  let before = get () in
  let word = Conn.close_notify st out in
  let after = get () in
  let capture () : Lemma
    (exists (call:close_call). captures_close call before after st out word) =
    let call : close_call = {close_before = before; close_after = after; close_state = st;
      close_output = out; close_word = word} in
    FStar.Classical.exists_intro (fun c -> captures_close c before after st out word) call in
  capture ();
  word

noextract let input_needs_close (call:input_call) : GTot bool =
  B.get call.after call.result 3 = 2ul && B.get call.after call.result 1 = 0ul

(* The shell may compact pending wire before closing. The state and output
   still denote the buffers from the same input call. *)
noextract let matching_fallback (input:input_call) (close:option close_call) : prop =
  match close with
  | None -> not (input_needs_close input)
  | Some call -> input_needs_close input /\ call.close_state == input.state /\
      call.close_output == input.output /\
      B.as_seq call.close_before call.close_state == B.as_seq input.after input.state

noextract noeq type receive_call = {
  input: input_call;
  fallback: close:option close_call{matching_fallback input close};
}

noextract let close_word (call:receive_call) : GTot (option U32.t) =
  match call.fallback with | None -> None | Some close -> Some close.close_word

noextract let receive_after (call:receive_call) : GTot (h:HS.mem{B.live h call.input.state /\ B.live h call.input.output}) =
  match call.fallback with | None -> call.input.after | Some close -> close.close_after

noextract let fallback_output (call:receive_call)
  : Lemma (match call.fallback with
    | None -> True
    | Some close ->
        alert_output call.input.after call.input.state 1uy 0uy
          (B.as_seq (receive_after call) call.input.output) (U32.v close.close_word) (receive_after call)) =
  match call.fallback with | None -> () | Some _ -> ()
