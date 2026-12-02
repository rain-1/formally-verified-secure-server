module Tls.NativeReceive

module App = Tls.ApplicationDriver
module B = LowStar.Buffer
module Conn = Tls.Conn
module Driver = Tls.DriverProgress
module Events = Tls.ConnectionLifetime
module Hs = Tls.HandshakeDriver
module HsBytes = Tls.HandshakeBytes
module HS = FStar.HyperStack
module Native = Tls.HttpTrace
module Poll = Tls.ReactorPoll
module Prefix = Tls.RecordPrefix
module Reactor = Tls.Reactor
module S = FStar.Seq
module Snapshot = Tls.ReactorSnapshot
module Streams = Tls.ApplicationBytes
module U8 = FStar.UInt8
module U32 = FStar.UInt32
open FStar.HyperStack.ST
open Tls.Util
open Tls.State
open Tls.Conn

#set-options "--fuel 2 --ifuel 1 --split_queries always --z3rlimit 400"

type input_call_report = {
  wire_length: nat;
  application_capacity: nat;
  consumed_word: U32.t;
  emitted_word: U32.t;
  delivered_word: U32.t;
  status_word: U32.t;
}

type receive_call_reports = {
  input_call: option input_call_report;
  fallback_close_word: option U32.t;
}

let fallback_word_matches (needed plaintext:bool) (word:option U32.t)
    (fallback:Hs.fallback_output plaintext) : Tot bool =
  match word, fallback with
  | None, None -> not needed
  | Some written, Some length ->
      needed && Poll.valid_close_word plaintext written && U32.v written = length
  | Some written, None -> needed && not (Poll.valid_close_word plaintext written)
  | None, Some _ -> false

noextract let input_call_report_at (after:HS.mem) (res:resb{B.live after res})
    (wire_length application_capacity:nat) : GTot input_call_report = {
  wire_length;
  application_capacity;
  consumed_word = B.get after res 0;
  emitted_word = B.get after res 1;
  delivered_word = B.get after res 2;
  status_word = B.get after res 3;
}

private let application_input_preserves_phase (before after:HS.mem) (st:stb)
    (wire:ibuf) (out:ibuf{B.length out >= 24}) (app:ibuf) (res:resb)
  : Lemma (requires application_input_result before after st wire out app res)
          (ensures phase_at after st == phase_at before st) =
  let bytes = B.as_seq before wire in
  if S.length bytes >= 5 then (
    let length = read_be16 bytes 3 in
    if length <= 16640 && 5 + length <= S.length bytes then
      assert (application_record_result before after st bytes (S.index bytes 0) length out app res)
  )

private let alert_preserves_cipher_suite (before after:HS.mem) (st:stb)
    (output:ibuf{B.length output >= 24}) (written:nat)
  : Lemma
      (requires alert_output before st 1uy 0uy (B.as_seq after output) written after)
      (ensures phase_at after st == phase_at before st /\
        Prefix.native_cipher_suite after st == Prefix.native_cipher_suite before st) =
  assert (B.get after st (U32.v o_suite) == B.get before st (U32.v o_suite))

private let read_yield_outcome (registered:Events.socket_interest) (register_ok:bool) : Tot Reactor.dispatch_outcome =
  if registered = Events.WatchRead then Reactor.InterestUnchanged
  else if register_ok then Reactor.InterestChanged Events.WatchRead
  else Reactor.RegistrationFailed Events.WatchRead

private let application_completion (registered:Events.socket_interest) (register_ok:bool)
    (result:App.input_result) : Tot (option Reactor.dispatch_outcome) =
  match result with
  | App.NeedMore -> Some (read_yield_outcome registered register_ok)
  | App.InputFailed | App.ShutdownOutputFailed _ -> Some Reactor.DriveFailed
  | App.Delivered _ _ | App.Terminal _ _ -> None

private let receive_memory (used_close:bool) (after closed:HS.mem)
  : Tot (memory:HS.mem{memory == (if used_close then closed else after)}) =
  if used_close then closed else after

private let application_output (result:App.input_result) (data:Spec.bytes)
  : Tot (output:Spec.bytes{output == (if App.Terminal? result then data else S.empty)}) =
  if App.Terminal? result then data else S.empty

(* An empty pending wire span yields before the Rust input wrapper calls C. *)
noextract let empty_receive_report (#now:nat) (#before:Reactor.state{Reactor.driving before})
    (prior:Reactor.observations now before)
    (live:Snapshot.iteration{Snapshot.agrees prior live /\ live.wire == S.empty /\
      Driver.next_action (Snapshot.capture live) true (Some? live.reply) == Driver.ReceiveTls})
    (register_ok:bool)
  : GTot (report:Poll.received_record{
      Poll.received_record_matches before live report /\
      report.result == (if Reactor.Handshaking? before then Poll.HandshakeReceive None else Poll.ApplicationReceive None) /\
      report.phase_before == live.native_phase /\ report.phase_after == live.native_phase /\
      report.pending_wire == S.empty /\ report.pending_request == live.request /\
      report.application == S.empty /\ report.output == S.empty /\ not report.closing}) =
  Snapshot.receive_snapshot_has_abi_counts prior live;
  S.slice_length live.wire;
  let result = if Reactor.Handshaking? before then Poll.HandshakeReceive None else Poll.ApplicationReceive None in
  let report:Poll.received_record = {
    Poll.result = result;
    phase_before = live.native_phase;
    phase_after = live.native_phase;
    suite_before = live.suite;
    suite_after = live.suite;
    gate_open_before = live.gate_open;
    gate_open_after = live.gate_open;
    pending_wire = S.empty;
    pending_request = live.request;
    application = S.empty;
    output = S.empty;
    closing = false;
    completion = Some (read_yield_outcome live.registered register_ok);
  } in
  (match before with | Reactor.Handshaking _ -> () | Reactor.Established _ -> ());
  report

(* Compose the public input and close contracts with the Rust receive
   projection. The old HTTP prefix comes from the guarded live snapshot.
   Registration is the separately reported poller result on a read yield. *)
noextract let application_receive_report
    (#now:nat) (#c:App.connection{Reactor.driving (Reactor.Established c) /\
      Reactor.action (Reactor.Established c) == Driver.ReceiveTls})
    (#trace:App.history now c) (prior:Streams.observed_history now c trace) (at:nat{now <= at})
    (live:Snapshot.iteration{Snapshot.agrees (Reactor.ApplicationHistory trace prior) live})
    (before after closed:HS.mem) (st:stb{B.live before st /\ B.live after st /\ phase_at before st == 2uy /\
      Prefix.native_cipher_suite before st == live.suite})
    (wire:ibuf{B.live before wire /\ 0 < B.length wire /\ B.length wire == c.socket.drive.wire_pending /\
      B.as_seq before wire == (Streams.collect_observed_bytes prior).wire.pending})
    (out:ibuf{B.live after out /\ B.length out == 20480})
    (app:ibuf{B.live after app /\ B.length app + c.socket.drive.request_pending == 8192})
    (res:resb{B.live after res /\ application_input_result before after st wire out app res /\
      B.get after st (U32.v o_suite) == B.get before st (U32.v o_suite) /\
      result_bounds (B.as_seq after res) (B.length wire) (B.length app)})
    (fallback:Hs.fallback_output false{
      (B.get after res 3 == 2ul /\ B.get after res 1 == 0ul ==>
        (match fallback with
         | Some length -> B.live closed out /\ alert_output after st 1uy 0uy (B.as_seq closed out) length closed
         | None -> True))})
    (register_ok:bool)
  : GTot (result:App.input_result{Native.reported_application_input after res fallback result /\
        Snapshot.valid_receive_report live (Some result)} &
      report:Poll.received_record{
        Poll.received_record_matches (Reactor.Established c) live report /\
        report.result == Poll.ApplicationReceive (Some result) /\
        report.phase_before == U8.v (phase_at before st) /\
        report.suite_before == Prefix.native_cipher_suite before st /\
        (let h = if B.get after res 3 = 2ul && B.get after res 1 = 0ul && Some? fallback then closed else after in
         report.phase_after == U8.v (phase_at h st) /\ report.suite_after == Prefix.native_cipher_suite h st) /\
        report.pending_wire == S.slice (B.as_seq before wire) (U32.v (B.get after res 0)) (B.length wire) /\
        report.application == S.slice (B.as_seq after app) 0 (U32.v (B.get after res 2)) /\
        report.pending_request == S.append live.request report.application /\
        (match result with
         | App.Terminal _ emitted ->
             let h = if B.get after res 3 = 2ul && B.get after res 1 = 0ul then closed else after in
             emitted <= B.length out /\ report.output == S.slice (B.as_seq h out) 0 emitted
         | _ -> report.output == S.empty)} &
      data:Spec.bytes{S.length data == Snapshot.receive_observed_length (Some result) /\
        Native.native_application_receive_bytes after closed out app res result data /\
        data == (match result with
          | App.Delivered _ _ -> report.application | App.Terminal _ _ -> report.output | _ -> S.empty)}) =
  let reactor_prior = Reactor.ApplicationHistory trace prior in
  Snapshot.capture_agrees reactor_prior live;
  Snapshot.receive_snapshot_has_abi_counts reactor_prior live;
  application_input_preserves_phase before after st wire out app res;
  let (| result, _, data, _, _ |) =
    Native.observe_native_application_input prior at live before after closed st wire out app res fallback register_ok in
  let status = B.get after res 3 in
  let uses_close = status = 2ul && B.get after res 1 = 0ul && Some? fallback in
  let h = receive_memory uses_close after closed in
  let consumed = U32.v (B.get after res 0) in
  let delivered = U32.v (B.get after res 2) in
  let appended = S.slice (B.as_seq after app) 0 delivered in
  let output = application_output result data in
  S.lemma_len_slice (B.as_seq after app) 0 delivered;
  S.lemma_len_slice (B.as_seq before wire) consumed (B.length wire);
  assert (Prefix.native_cipher_suite after st == live.suite);
  (match fallback with
   | Some length -> if uses_close then alert_preserves_cipher_suite after closed st out length
   | None -> ());
  assert (phase_at h st == 2uy);
  assert (Prefix.native_cipher_suite h st == live.suite);
  assert (live.wire == B.as_seq before wire);
  assert (Snapshot.receive_consumed (Some result) == consumed);
  assert (S.length data == Snapshot.receive_observed_length (Some result));
  assert (Native.native_application_receive_bytes after closed out app res result data);
  (match result with
   | App.Delivered _ _ -> assert (data == appended)
   | App.Terminal _ emitted ->
       let output_memory = receive_memory (status = 2ul && B.get after res 1 = 0ul) after closed in
       assert (emitted <= B.length out /\ output == S.slice (B.as_seq output_memory out) 0 emitted);
       S.lemma_empty appended;
       S.append_empty_r live.request
   | App.InputFailed -> assert False
   | App.NeedMore | App.ShutdownOutputFailed _ ->
       assert (data == S.empty);
       S.lemma_empty appended;
       S.append_empty_r live.request);
  let classified = Poll.ApplicationReceive (Some result) in
  let report:Poll.received_record = {
    Poll.result = classified;
    phase_before = U8.v (phase_at before st);
    phase_after = U8.v (phase_at h st);
    suite_before = live.suite;
    suite_after = live.suite;
    gate_open_before = live.gate_open;
    gate_open_after = live.gate_open && not (Poll.receive_stops_gate classified);
    pending_wire = S.slice (B.as_seq before wire) consumed (B.length wire);
    pending_request = S.append live.request appended;
    application = appended;
    output = output;
    closing = App.Terminal? result;
    completion = application_completion live.registered register_ok result;
  } in
  let reg = report.completion = Some (Reactor.InterestChanged Events.WatchRead) in
  let updated = Snapshot.after_application_receive live (Some result) data reg in
  assert (updated.wire == report.pending_wire /\ updated.request == report.pending_request /\
    updated.queued == report.output /\ updated.native_phase == report.phase_after /\
    updated.closing == report.closing);
  match result with
  | App.InputFailed -> assert False; FStar.Pervasives.false_elim ()
  | App.NeedMore | App.Delivered _ _ | App.Terminal _ _ | App.ShutdownOutputFailed _ ->
      assert (Poll.received_record_matches (Reactor.Established c) live report);
      (| result, report, data |)

private let handshake_completion (registered:Events.socket_interest) (register_ok:bool)
    (result:Hs.handshake_result) : Tot (option Reactor.dispatch_outcome) =
  match result with
  | Hs.NeedMore -> Some (read_yield_outcome registered register_ok)
  | Hs.InputFailed | Hs.ShutdownOutputFailed _ -> Some Reactor.DriveFailed
  | Hs.ServerFlight _ _ _ | Hs.CompatibilityCcs | Hs.ClientFinished _ | Hs.TerminalInput _ _ -> None

(* In phase zero a failed entropy request returns before the native input
   call. The Rust receive step leaves the buffered input uncommitted. *)
noextract let handshake_entropy_failure_report
    (#now:nat) (#c:Hs.connection{c.position == Hs.Driving /\
      Driver.next_action c.drive true c.reply_active == Driver.ReceiveTls})
    (#trace:Hs.history now c) (prior:HsBytes.observed_history now c trace)
    (live:Snapshot.iteration{Snapshot.agrees (Reactor.HandshakeHistory trace prior) live /\
      live.native_phase == 0 /\ 0 < S.length live.wire})
  : GTot (report:Poll.received_record{
      Poll.received_record_matches (Reactor.Handshaking c) live report /\
      report.result == Poll.HandshakeReceive (Some Hs.InputFailed) /\
      report.phase_before == 0 /\ report.phase_after == 0 /\
      report.pending_wire == live.wire /\ report.pending_request == S.empty /\
      report.application == S.empty /\ report.output == S.empty /\
      not report.closing /\ report.completion == Some Reactor.DriveFailed}) =
  let reactor_prior = Reactor.HandshakeHistory trace prior in
  Snapshot.capture_agrees reactor_prior live;
  Snapshot.receive_snapshot_has_abi_counts reactor_prior live;
  S.slice_length live.wire;
  {
    Poll.result = Poll.HandshakeReceive (Some Hs.InputFailed);
    phase_before = 0;
    phase_after = 0;
    suite_before = live.suite;
    suite_after = live.suite;
    gate_open_before = live.gate_open;
    gate_open_after = false;
    pending_wire = live.wire;
    pending_request = S.empty;
    application = S.empty;
    output = S.empty;
    closing = false;
    completion = Some Reactor.DriveFailed;
  }

(* The handshake does not append HTTP bytes. Its raw result words and
   native phase distinguish an incomplete record, a flight, CCS, Finished,
   and the two outcomes of terminal output. *)
noextract let handshake_receive_report
    (#now:nat) (#c:Hs.connection{c.position == Hs.Driving /\
      Driver.next_action c.drive true c.reply_active == Driver.ReceiveTls})
    (#trace:Hs.history now c) (prior:HsBytes.observed_history now c trace) (at:nat{now <= at})
    (live:Snapshot.iteration{Snapshot.agrees (Reactor.HandshakeHistory trace prior) live})
    (before after closed:HS.mem) (st:stb{B.live before st /\ B.live after st})
    (tr:trb{B.live after tr}) (chain:ibuf{B.live before chain /\ B.length chain <= 12000})
    (pkey:ibuf{B.live before pkey /\ B.length pkey == 32}) (rnd:ibuf{B.live before rnd /\ B.length rnd == 96})
    (wire:ibuf{B.live before wire /\ 0 < B.length wire /\ B.length wire == c.drive.wire_pending /\
      B.as_seq before wire == (HsBytes.collect_observed_bytes prior).wire.pending})
    (out:ibuf{B.live after out /\ B.length out == 20480})
    (res:resb{B.live after res /\ Prefix.native_handshake_phase c before st /\
      result_bounds (B.as_seq after res) (B.length wire) 8192 /\
      handshake_input_result before after st (B.as_seq before wire) res /\
      Prefix.handshake_cipher_preserved before after st res /\
      (phase_at before st == 0uy /\ B.get after res 3 == 0ul /\ U32.v (B.get after res 0) > 0 ==>
        9 <= B.length wire /\
        reported_server_flight before after st tr chain pkey rnd wire out res
          (read_be16 (B.as_seq before wire) 3))})
    (fallback:Hs.fallback_output (phase_at after st = 0uy){
      (B.get after res 3 == 2ul /\ B.get after res 1 == 0ul ==>
        (match fallback with
         | Some length -> B.live closed out /\ alert_output after st 1uy 0uy (B.as_seq closed out) length closed
         | None -> True))})
    (register_ok:bool)
  : GTot (result:Hs.handshake_result{
        Prefix.native_handshake_report c after st res fallback result /\ Snapshot.valid_handshake_report live (Some result)} &
      report:Poll.received_record{
        Poll.received_record_matches (Reactor.Handshaking c) live report /\
        report.result == Poll.HandshakeReceive (Some result) /\
        S.length report.output == Snapshot.handshake_emitted (Some result) /\
        report.phase_before == U8.v (phase_at before st) /\
        report.suite_before == Prefix.native_cipher_suite before st /\
        (let h = if B.get after res 3 = 2ul && B.get after res 1 = 0ul && Some? fallback then closed else after in
         report.phase_after == U8.v (phase_at h st) /\
         report.suite_after == Prefix.native_cipher_suite h st /\
         report.output == S.slice (B.as_seq h out) 0 (Snapshot.handshake_emitted (Some result))) /\
        report.pending_wire == S.slice (B.as_seq before wire) (U32.v (B.get after res 0)) (B.length wire) /\
        report.pending_request == S.empty /\ report.application == S.empty}) =
  let reactor_prior = Reactor.HandshakeHistory trace prior in
  Snapshot.capture_agrees reactor_prior live;
  Snapshot.receive_snapshot_has_abi_counts reactor_prior live;
  let (| result, next, output, _, _ |) =
    Prefix.observe_native_handshake_input #now #c #trace prior live at before after closed st tr chain pkey rnd
      wire out res fallback register_ok in
  let use_close = B.get after res 3 = 2ul && B.get after res 1 = 0ul && Some? fallback in
  let h = receive_memory use_close after closed in
  let consumed = U32.v (B.get after res 0) in
  (match fallback with
   | Some length -> if use_close then alert_preserves_cipher_suite after closed st out length
   | None -> ());
  assert (phase_at h st == phase_at after st);
  assert (live.wire == B.as_seq before wire);
  assert (Snapshot.handshake_consumed (Some result) == consumed);
  let classified = Poll.HandshakeReceive (Some result) in
  let report:Poll.received_record = {
    Poll.result = classified;
    phase_before = U8.v (phase_at before st);
    phase_after = U8.v (phase_at h st);
    suite_before = live.suite;
    suite_after = next.suite;
    gate_open_before = live.gate_open;
    gate_open_after = live.gate_open && not (Poll.receive_stops_gate classified);
    pending_wire = S.slice (B.as_seq before wire) consumed (B.length wire);
    pending_request = S.empty;
    application = S.empty;
    output = output;
    closing = Hs.TerminalInput? result;
    completion = handshake_completion live.registered register_ok result;
  } in
  let reg = report.completion = Some (Reactor.InterestChanged Events.WatchRead) in
  let view = Snapshot.after_handshake_receive live (Some result) output reg in
  (match result with
   | Hs.InputFailed -> assert False
   | Hs.NeedMore | Hs.ServerFlight _ _ _ | Hs.CompatibilityCcs | Hs.ClientFinished _
   | Hs.TerminalInput _ _ | Hs.ShutdownOutputFailed _ ->
       assert (view.wire == report.pending_wire /\ view.request == report.pending_request /\
         view.queued == report.output /\ view.native_phase == report.phase_after /\ view.closing == report.closing);
       assert (Poll.received_record_matches (Reactor.Handshaking c) live report));
  (| result, report |)

(* The deployment ties its credential bit to EverCrypt availability.
   A matching protected snapshot then identifies a usable backend. *)
let protected_snapshot_has_available_backend (#now:nat) (#c:Reactor.state)
    (prior:Reactor.observations now c)
    (live:Snapshot.iteration{Snapshot.agrees prior live})
    (h:HS.mem) (st:stb)
  : Lemma
      (requires live.suite == Prefix.native_cipher_suite h st /\ Some? live.suite /\
        (live.aes_enabled ==> EverCrypt.AEAD.aes128gcm_available ()))
      (ensures Tls.Crypto.record_backend_available (B.get h st (U32.v o_suite))) =
  match prior with
  | Reactor.HandshakeHistory trace _ -> Hs.reachable_handshake_has_no_http_work trace
  | Reactor.ApplicationHistory trace _ -> App.reachable_application_driver trace

private noextract let input_postcondition (before after:HS.mem) (st:stb) (tr:trb)
    (chain:ibuf{B.length chain <= 12000}) (key:ibuf{B.length key == 32}) (rnd:ibuf{B.length rnd == 96})
    (wire:ibuf) (out:ibuf{B.length out == 20480}) (app:ibuf) (res:resb) : prop =
  result_bounds (B.as_seq after res) (B.length wire) (B.length app) /\
  handshake_input_result before after st (B.as_seq before wire) res /\
  (input_authentication_failed before st (B.as_seq before wire) ==>
    B.get after res 3 == 1ul /\ B.get after res 2 == 0ul) /\
  (let phase = phase_at before st in
   ((phase == 0uy \/ phase == 1uy) ==> Prefix.handshake_cipher_preserved before after st res) /\
   ((phase == 1uy \/ phase == 2uy) ==> B.get after st (U32.v o_suite) ==
     B.get before st (U32.v o_suite)) /\
   ((phase == 1uy /\ compatibility_ccs_record (B.as_seq before wire)) ==>
     B.as_seq after st == B.as_seq before st) /\
   ((phase == 0uy /\ B.get after res 3 == 0ul /\ B.get after res 0 <> 0ul) ==>
     9 <= B.length wire /\
     reported_server_flight before after st tr chain key
       rnd wire out res (read_be16 (B.as_seq before wire) 3)) /\
   ((phase == 1uy /\ phase_at after st <> 1uy) ==>
     (let wire = B.as_seq before wire in
      5 <= S.length wire /\ S.index wire 0 == 23uy /\
      (let length = read_be16 wire 3 in
       length <= 16640 /\ 5 + length <= S.length wire /\
       authenticated_client_finished before st wire length /\
       client_finished_result (B.as_seq before st) (B.as_seq after st)
         (B.as_seq after res) (5 + length)))) /\
   (phase == 2uy ==> application_input_result before after st
     wire out app res))

noextract noeq type measured_input_call = {
  input_before: HS.mem;
  input_after: HS.mem;
  input_state: st:stb{B.live input_before st /\ B.live input_after st};
  input_transcript: tr:trb{B.live input_after tr};
  input_chain: chain:ibuf{B.live input_before chain /\ B.length chain <= 12000};
  input_key: key:ibuf{B.live input_before key /\ B.length key == 32};
  input_entropy: rnd:ibuf{B.live input_before rnd /\ B.length rnd == 96};
  input_wire: wire:ibuf{B.live input_before wire};
  input_output: out:ibuf{B.live input_after out /\ B.length out == 20480};
  input_application: app:ibuf{B.live input_after app};
  input_result: res:resb{B.live input_after res};
  input_checked: proof:unit{input_postcondition input_before input_after input_state input_transcript
    input_chain input_key input_entropy input_wire input_output input_application input_result};
}

noextract let measured_input_report (call:measured_input_call) : GTot input_call_report =
  input_call_report_at call.input_after call.input_result (B.length call.input_wire) (B.length call.input_application)

noextract let input_needs_close (call:measured_input_call) : GTot bool =
  B.get call.input_after call.input_result 3 = 2ul && B.get call.input_after call.input_result 1 = 0ul

noextract noeq type measured_receive_call = {
  input: measured_input_call;
  closed: HS.mem;
  close_word: word:option U32.t{
    match word with
    | None -> not (input_needs_close input) /\ closed == input.input_after
    | Some n -> input_needs_close input /\ U32.v n <= 24 /\ B.live closed input.input_output /\
        alert_output input.input_after input.input_state 1uy 0uy
          (B.as_seq closed input.input_output) (U32.v n) closed};
}

private let input_writes (st:stb) (tr:trb) (out app:ibuf) (res:resb) : B.loc =
  B.loc_union (B.loc_union (B.loc_buffer st) (B.loc_buffer tr))
    (B.loc_union (B.loc_union (B.loc_buffer app) (B.loc_buffer out)) (B.loc_buffer res))

private noextract let captures_input (call:measured_input_call) (before after:HS.mem)
    (st:stb) (tr:trb) (chain key rnd wire out app:ibuf) (res:resb) : prop =
  call.input_before == before /\ call.input_after == after /\ call.input_state == st /\
  call.input_transcript == tr /\ call.input_chain == chain /\ call.input_key == key /\
  call.input_entropy == rnd /\ call.input_wire == wire /\ call.input_output == out /\
  call.input_application == app /\ call.input_result == res

(* The input witness reads the exact four words produced by the native
   call, before a fallback close can update the TLS state or output. *)
noextract
val input_with_witness :
     st:stb -> tr:trb -> chain:ibuf -> clen:U32.t{U32.v clen == B.length chain /\ U32.v clen <= 12000}
  -> key:ibuf{B.length key == 32} -> rnd:ibuf{B.length rnd == 96}
  -> wire:ibuf -> wire_len:U32.t{U32.v wire_len == B.length wire}
  -> out:ibuf{B.length out == 20480} -> app:ibuf -> app_cap:U32.t{U32.v app_cap == B.length app} -> res:resb
  -> Stack unit
    (requires fun h -> input_buffers h st tr chain key rnd wire out app res)
    (ensures fun before _ after -> B.modifies (input_writes st tr out app res) before after /\
      (exists (call:measured_input_call). captures_input call before after st tr chain key rnd wire out app res))

let input_with_witness st tr chain clen key rnd wire wire_len out app app_cap res =
  let before = get () in
  Conn.input st tr chain clen key rnd wire wire_len out app app_cap res;
  let after = get () in
  let capture () : Lemma
    (exists (call:measured_input_call). captures_input call before after st tr chain key rnd wire out app res) =
    let phase = phase_at before st in
    if (phase = 0uy || phase = 1uy) && B.get after res 0 = 0ul then
      assert (incomplete_record (B.as_seq before wire));
    let call : measured_input_call = {
      input_before = before; input_after = after; input_state = st; input_transcript = tr;
      input_chain = chain; input_key = key; input_entropy = rnd; input_wire = wire;
      input_output = out; input_application = app; input_result = res; input_checked = ()} in
    FStar.Classical.exists_intro
      (fun c -> captures_input c before after st tr chain key rnd wire out app res) call in
  capture ()

(* The Rust driver commits the pending input before closing. The saved
   result words and TLS state still identify the native call across that step. *)
noextract
val finish_receive_with_witness : st:stb -> out:ibuf{B.length out == 20480} -> status:U32.t -> emitted:U32.t
  -> captured:FStar.Ghost.erased measured_input_call
  -> Stack (option U32.t)
    (requires fun h ->
      let input = FStar.Ghost.reveal captured in
      input.input_state == st /\ input.input_output == out /\
      B.live h st /\ B.live h out /\ B.disjoint st out /\
      B.as_seq h st == B.as_seq input.input_after st /\
      status == B.get input.input_after input.input_result 3 /\
      emitted == B.get input.input_after input.input_result 1)
    (ensures fun before word after ->
      B.modifies (B.loc_union (B.loc_buffer out) (B.loc_buffer st)) before after /\
      (exists (call:measured_receive_call). call.input == FStar.Ghost.reveal captured /\
        call.close_word == word /\ (Some? word ==> call.closed == after)))

let finish_receive_with_witness st out status emitted captured =
  let word = if status = 2ul && emitted = 0ul then Some (Conn.close_notify st out) else None in
  let after = get () in
  let capture () : Lemma
    (exists (call:measured_receive_call). call.input == FStar.Ghost.reveal captured /\
      call.close_word == word /\ (Some? word ==> call.closed == after)) =
    let input = FStar.Ghost.reveal captured in
    let closed = if Some? word then after else input.input_after in
    let call : measured_receive_call = {input; closed; close_word = word} in
    FStar.Classical.exists_intro
      (fun c -> c.input == input /\ c.close_word == word /\ (Some? word ==> c.closed == after)) call in
  capture ();
  word

noextract let check_captured_fallback (call:measured_receive_call) (plaintext:bool)
  : GTot (option (fallback:Hs.fallback_output plaintext{
      fallback_word_matches
        (B.get call.input.input_after call.input.input_result 3 = 2ul &&
         B.get call.input.input_after call.input.input_result 1 = 0ul) plaintext call.close_word fallback /\
      (B.get call.input.input_after call.input.input_result 3 == 2ul /\
       B.get call.input.input_after call.input.input_result 1 == 0ul ==>
        (match fallback with
         | None -> True
         | Some length -> B.live call.closed call.input.input_output /\
             alert_output call.input.input_after call.input.input_state 1uy 0uy
               (B.as_seq call.closed call.input.input_output) length call.closed))})) =
  match call.close_word with
  | None -> Some None
  | Some n -> if Poll.valid_close_word plaintext n then Some (Some (U32.v n)) else None
