module Tls.HandshakeReceiveEpoch

module Accept = Tls.AcceptWake
module Abi = Tls.ReceiveAbi
module B = LowStar.Buffer
module Driver = Tls.DriverProgress
module Epoch = Tls.ConnectionEpoch
module Events = Tls.ConnectionLifetime
module Gate = Tls.ReceiveGateEpoch
module HS = FStar.HyperStack
module Hs = Tls.HandshakeDriver
module HsBytes = Tls.HandshakeBytes
module HsWake = Tls.HandshakeWake
module Hybrid = Tls.PqcReceive
module Native = Tls.NativeReceive
module Poll = Tls.ReactorPoll
module Prefix = Tls.RecordPrefix
module Reactor = Tls.Reactor
module S = FStar.Seq
module Snapshot = Tls.ReactorSnapshot
module Trace = Tls.Trace
module U32 = FStar.UInt32
open Tls.Conn
open Tls.State
open Tls.Util

#set-options "--fuel 2 --ifuel 1 --split_queries always --z3rlimit 450"

(* The caller has already matched the receive callback and the native
   buffers, including any fallback close. Classify its handshake epoch. *)
noextract let certify_hybrid_input (aes:bool) (#now:nat) (#before:Reactor.state)
    (prior:Reactor.observations now before{Reactor.receive_gate_open prior})
    (#after:Reactor.state) (step:Reactor.transition now before after)
    (input:Abi.input_call{input.Abi.mode == Abi.HybridHello /\
      B.as_seq input.Abi.before input.Abi.wire == Reactor.pending_wire prior})
    (expected:state_bytes)
  : GTot (option (final:Epoch.epoch & Epoch.step_report aes prior now step (Epoch.Initial expected) final)) =
  let _ = input.Abi.checked in
  let pre = input.Abi.before in
  let post = input.Abi.after in
  let state = input.Abi.state in
  let res = input.Abi.result in
  let actual = B.as_seq pre state in
  let consumed = U32.v (B.get post res 0) in
  let emitted = U32.v (B.get post res 1) in
  let status = B.get post res 3 in
  match step with
  | Reactor.HandshakeStep (Hs.TlsResult report _) next data ->
      if not (S.eq expected actual) then None
      else (
        S.lemma_eq_elim expected actual;
        match report with
        | Hs.ServerFlight count queued suite ->
            if status = 0ul && consumed > 0 then (
              let hello : Hybrid.successful_hello = input in
              let model = Hybrid.server_flight_model hello in
              if count = consumed && queued = S.length model.Trace.server_wire &&
                 suite = model.Trace.suite && next.position <> Hs.Application &&
                 S.eq data model.Trace.server_wire then (
                S.lemma_eq_elim data model.Trace.server_wire;
                Some (| Epoch.Waiting model (B.as_seq post state), Epoch.HybridFirstFlight hello model |)
              ) else None
            ) else None
        | Hs.NeedMore ->
            if consumed = 0 then
              Some (| Epoch.Initial (B.as_seq post state), Epoch.IncompleteHello pre post state res |)
            else None
        | Hs.TerminalInput _ _ | Hs.ShutdownOutputFailed _ ->
            let terminal =
              match report with
              | Hs.TerminalInput used queued -> used = consumed && (status = 1ul && queued = emitted || status = 2ul)
              | Hs.ShutdownOutputFailed used -> used = consumed && status = 2ul && emitted = 0
              | _ -> false in
            if terminal && next.position <> Hs.Application then (
              assert (phase_at pre state == 0uy);
              let gate : Gate.gate_effect prior now step (Some expected) = Gate.StoppedByInput pre post state res false in
              Some (| Epoch.HandshakeStopped None, Epoch.StopHandshake (Epoch.Initial expected) () gate |)
            ) else None
        | _ -> None)
  | _ -> None

noextract let handshake_snapshot (stage:Epoch.epoch) (native:state_bytes) : prop =
  match stage with
  | Epoch.Initial state | Epoch.Waiting _ state -> state == native
  | _ -> False

private let phase_matches_epoch (aes:bool)
    (#now:nat) (#c:Hs.connection{c.position <> Hs.Application})
    (prior:Reactor.observations now (Reactor.Handshaking c))
    (before:HS.mem) (st:stb{Prefix.native_handshake_phase c before st})
    (old:Epoch.epoch{handshake_snapshot old (B.as_seq before st)})
    (current:Epoch.invariant aes prior old)
  : Lemma
      (ensures (Epoch.Initial? old <==> phase_at before st == 0uy) /\
        (Epoch.Waiting? old <==> phase_at before st == 1uy) /\
        (Epoch.Initial? old ==> (B.get before st (U32.v o_aesok) = 1uy) == aes)) =
  match current with
  | Epoch.BeforeFlight history -> Accept.initial_history_keeps_state aes history
  | Epoch.AfterFlight _ _ -> let Reactor.HandshakeHistory _ _ = prior in ()
  | _ -> assert False

private let received_finished (before after:HS.mem) (st:stb) (wire:Spec.bytes) (res:resb)
  : Lemma
      (requires phase_at before st == 1uy /\ phase_at after st == 2uy /\
        (phase_at before st == 1uy /\ phase_at after st <> 1uy ==>
         5 <= S.length wire /\ S.index wire 0 == 23uy /\
         (let length = read_be16 wire 3 in
          length <= 16640 /\ 5 + length <= S.length wire /\
          authenticated_client_finished before st wire length /\
          client_finished_result (B.as_seq before st) (B.as_seq after st) (B.as_seq after res) (5 + length))))
      (ensures 5 <= S.length wire /\ HsWake.finished_call before after st res wire (read_be16 wire 3) /\
        U32.v (B.get after res 0) == 5 + read_be16 wire 3) =
  assert (U32.v (B.get after res 0) == 5 + read_be16 wire 3)

(* Classify the epoch from the public input contract and the exact driver
   event that consumed those result words. *)
private noextract let certify_handshake_input
    (aes:bool) (#now:nat) (#c:Hs.connection{c.position <> Hs.Application})
    (prior:Reactor.observations now (Reactor.Handshaking c){Reactor.receive_gate_open prior}) (at:nat{now <= at})
    (before after:HS.mem) (st:stb{B.live before st /\ Prefix.native_handshake_phase c before st}) (tr:trb)
    (chain:ibuf{B.length chain <= 12000}) (key:ibuf{B.length key == 32}) (rnd:ibuf{B.length rnd == 96})
    (wire:ibuf{B.as_seq before wire == Reactor.pending_wire prior}) (out:ibuf{B.length out == 20480})
    (res:resb{B.live after res /\
      result_bounds (B.as_seq after res) (B.length wire) 8192 /\
      handshake_input_result before after st (B.as_seq before wire) res /\
      (input_authentication_failed before st (B.as_seq before wire) ==>
        B.get after res 3 == 1ul /\ B.get after res 2 == 0ul) /\
      Prefix.handshake_cipher_preserved before after st res /\
      ((phase_at before st == 1uy /\ compatibility_ccs_record (B.as_seq before wire)) ==>
        B.as_seq after st == B.as_seq before st) /\
      (phase_at before st == 0uy /\ B.get after res 3 == 0ul /\ B.get after res 0 <> 0ul ==>
        9 <= B.length wire /\ reported_server_flight before after st tr chain key rnd wire out res
          (read_be16 (B.as_seq before wire) 3)) /\
      (phase_at before st == 1uy /\ phase_at after st <> 1uy ==>
        5 <= B.length wire /\ S.index (B.as_seq before wire) 0 == 23uy /\
        (let length = read_be16 (B.as_seq before wire) 3 in
         length <= 16640 /\ 5 + length <= B.length wire /\
         authenticated_client_finished before st (B.as_seq before wire) length /\
         client_finished_result (B.as_seq before st) (B.as_seq after st) (B.as_seq after res) (5 + length)))})
    (fallback:Hs.fallback_output (phase_at after st = 0uy))
    (result:Hs.handshake_result{Prefix.native_handshake_report c after st res fallback result})
    (reg:bool) (next:Hs.connection{Hs.next c at (Hs.TlsResult result reg) == Some next})
    (data:Spec.bytes{S.length data == HsBytes.observed_length c next (Hs.TlsResult result reg) /\
      (Hs.ServerFlight? result ==> data == S.slice (B.as_seq after out) 0 (U32.v (B.get after res 1)))})
    (old:Epoch.epoch{handshake_snapshot old (B.as_seq before st)})
    (current:Epoch.invariant aes prior old)
  : GTot (final:Epoch.epoch &
      Epoch.step_report aes prior at (Reactor.HandshakeStep #at #c (Hs.TlsResult result reg) next data) old final) =
  phase_matches_epoch aes prior before st old current;
  let input = B.as_seq before wire in
  let native = B.as_seq after st in
  let step = Reactor.HandshakeStep #at #c (Hs.TlsResult result reg) next data in
  match result with
  | Hs.InputFailed -> assert False; FStar.Pervasives.false_elim ()
  | Hs.NeedMore ->
      if phase_at before st = 0uy then (
        let Epoch.Initial _ = old in
        (| Epoch.Initial native, Epoch.IncompleteHello before after st res |)
      ) else (
        let Epoch.Waiting model _ = old in
        (| Epoch.Waiting model native, Epoch.WaitingInput model before after st res |)
      )
  | Hs.CompatibilityCcs ->
      let Epoch.Waiting model _ = old in
      assert (phase_at before st == 1uy);
      assert (Prefix.native_handshake_report c after st res None Hs.CompatibilityCcs);
      (| Epoch.Waiting model native, Epoch.WaitingInput model before after st res |)
  | Hs.ServerFlight _ _ _ ->
      let Epoch.Initial _ = old in
      let length = read_be16 input 3 in
      let model = Trace.reconstruct_reported_flight before after st tr chain key rnd wire out res length in
      assert (Accept.is_reported_flight step (5 + length) model.suite model.server_wire);
      (| Epoch.Waiting model native, Epoch.FirstFlight before after st tr chain key rnd wire out res length model |)
  | Hs.ClientFinished consumed ->
      let Epoch.Waiting model _ = old in
      assert (S.length data == 0);
      S.lemma_empty data;
      assert (next.position == Hs.Application);
      received_finished before after st input res;
      let length = read_be16 input 3 in
      assert (consumed == 5 + length);
      assert (HsWake.finished_step step consumed);
      (| Epoch.Application model (Some native), Epoch.Finished model before after st res length |)
  | Hs.TerminalInput _ _ | Hs.ShutdownOutputFailed _ ->
      let rejected = Gate.native_rejection before st input in
      let gate = Gate.StoppedByInput before after st res rejected in
      (| Epoch.HandshakeStopped (Epoch.handshake_model old), Epoch.StopHandshake old () gate |)

(* The socket projection and epoch proof refer to the same pending prefix
   and the same native result, including any output from the close wrapper. *)
noextract let observe_handshake_receive
    (aes:bool) (#now:nat) (#c:Hs.connection{c.position == Hs.Driving /\
      Driver.next_action c.drive true c.reply_active == Driver.ReceiveTls})
    (#trace:Hs.history now c) (prior:HsBytes.observed_history now c trace) (at:nat{now <= at})
    (live:Snapshot.iteration{Snapshot.agrees (Reactor.HandshakeHistory trace prior) live})
    (before after closed:HS.mem) (st:stb{B.live before st /\ B.live after st})
    (tr:trb{B.live after tr}) (chain:ibuf{B.live before chain /\ B.length chain <= 12000})
    (key:ibuf{B.live before key /\ B.length key == 32}) (rnd:ibuf{B.live before rnd /\ B.length rnd == 96})
    (wire:ibuf{B.live before wire /\ 0 < B.length wire /\ B.length wire == c.drive.wire_pending /\
      B.as_seq before wire == (HsBytes.collect_observed_bytes prior).wire.pending})
    (out:ibuf{B.live after out /\ B.length out == 20480})
    (res:resb{B.live after res /\ Prefix.native_handshake_phase c before st /\
      result_bounds (B.as_seq after res) (B.length wire) 8192 /\
      (input_authentication_failed before st (B.as_seq before wire) ==>
        B.get after res 3 == 1ul /\ B.get after res 2 == 0ul) /\
      handshake_input_result before after st (B.as_seq before wire) res /\
      Prefix.handshake_cipher_preserved before after st res /\
      ((phase_at before st == 1uy /\ compatibility_ccs_record (B.as_seq before wire)) ==>
        B.as_seq after st == B.as_seq before st) /\
      (phase_at before st == 0uy /\ B.get after res 3 == 0ul /\ B.get after res 0 <> 0ul ==>
        9 <= B.length wire /\ reported_server_flight before after st tr chain key rnd wire out res
          (read_be16 (B.as_seq before wire) 3)) /\
      (phase_at before st == 1uy /\ phase_at after st <> 1uy ==>
        5 <= B.length wire /\ S.index (B.as_seq before wire) 0 == 23uy /\
        (let length = read_be16 (B.as_seq before wire) 3 in
         length <= 16640 /\ 5 + length <= B.length wire /\
         authenticated_client_finished before st (B.as_seq before wire) length /\
         client_finished_result (B.as_seq before st) (B.as_seq after st) (B.as_seq after res) (5 + length)))})
    (fallback:Native.fallback_call after closed st out res (phase_at after st = 0uy))
    (fallback_word:option U32.t{Native.fallback_word_matches
      (B.get after res 3 = 2ul && B.get after res 1 = 0ul) (phase_at after st = 0uy) fallback_word fallback})
    (register_ok:bool)
    (old:Epoch.epoch{handshake_snapshot old (B.as_seq before st)})
    (current:Epoch.invariant aes (Reactor.HandshakeHistory trace prior) old)
  : GTot (result:Hs.handshake_result{Prefix.native_handshake_report c after st res fallback result} &
      report:Poll.received_record{Poll.received_record_matches (Reactor.Handshaking c) live report /\
        report.result == Poll.HandshakeReceive (Some result)} &
      next:Hs.connection{Hs.next c at
        (Hs.TlsResult result (report.completion = Some (Reactor.InterestChanged Events.WatchRead))) == Some next} &
      step:Reactor.transition at (Reactor.Handshaking c) (Reactor.handshake_destination next){
        Poll.step_matches_receive step report /\
        Reactor.observation_bytes step == report.output /\ Reactor.transition_action step == Some Driver.ReceiveTls /\
        Reactor.transport_event step ==
          Some (Hs.TlsResult result (report.completion = Some (Reactor.InterestChanged Events.WatchRead)))} &
      (calls:Native.receive_call_reports{
         calls.input_call == Some (Native.input_call_report_at Native.Records after res (B.length wire) 8192) /\
         calls.fallback_close_word == fallback_word} &
       final:Epoch.epoch & Epoch.step_report aes (Reactor.HandshakeHistory trace prior) at step old final)) =
  let observed = Reactor.HandshakeHistory trace prior in
  Snapshot.capture_agrees observed live;
  Reactor.selected_receive_has_open_gate observed;
  assert (B.as_seq before wire == Reactor.pending_wire observed);
  let (| result, report |) =
    Native.handshake_receive_report prior at live before after closed st tr chain key rnd wire out res fallback register_ok in
  let reg = report.completion = Some (Reactor.InterestChanged Events.WatchRead) in
  let (| next, step |) =
    Snapshot.advance_live_handshake_receive observed at live (Some result) report.output reg in
  assert (step == Reactor.HandshakeStep #at #c (Hs.TlsResult result reg) next report.output);
  let certified = certify_handshake_input aes observed at before after st tr chain key rnd wire out res fallback result
    reg next report.output old current in
  let (| final, certificate |) = certified in
  let calls:Native.receive_call_reports = {
    Native.input_call = Some (Native.input_call_report_at Native.Records after res (B.length wire) 8192);
    fallback_close_word = fallback_word;
  } in
  (| result, report, next, step, (| calls, final, certificate |) |)

(* Empty input yields without creating a native call. A phase-zero
   entropy error uses the failed-input transition and closes the gate. *)
noextract let observe_handshake_without_input_call
    (aes:bool) (#now:nat) (#c:Hs.connection{c.position == Hs.Driving})
    (#trace:Hs.history now c) (prior:HsBytes.observed_history now c trace) (at:nat{now <= at})
    (live:Snapshot.iteration{Snapshot.agrees (Reactor.HandshakeHistory trace prior) live /\
      Driver.next_action (Snapshot.capture live) true (Some? live.reply) == Driver.ReceiveTls})
    (entropy_failed:bool{if entropy_failed then live.native_phase == 0 /\ 0 < S.length live.wire
      else live.wire == S.empty})
    (old:Epoch.epoch{if entropy_failed then Epoch.Initial? old else Epoch.Initial? old \/ Epoch.Waiting? old})
    (register_ok:bool)
  : GTot (report:Poll.received_record{Poll.received_record_matches (Reactor.Handshaking c) live report /\
        report.result == Poll.HandshakeReceive (if entropy_failed then Some Hs.InputFailed else None)} &
      next:Hs.connection &
      step:Reactor.transition at (Reactor.Handshaking c) (Reactor.handshake_destination next){
        Poll.step_matches_receive step report /\
        Reactor.observation_bytes step == S.empty /\ Reactor.transition_action step == Some Driver.ReceiveTls} &
      Epoch.step_report aes (Reactor.HandshakeHistory trace prior) at step old
        (if entropy_failed then Epoch.HandshakeStopped None else old)) =
  let observed = Reactor.HandshakeHistory trace prior in
  Snapshot.capture_agrees observed live;
  Reactor.selected_receive_has_open_gate observed;
  let result = if entropy_failed then Some Hs.InputFailed else None in
  let report : view:Poll.received_record{Poll.received_record_matches (Reactor.Handshaking c) live view /\
      view.result == Poll.HandshakeReceive result} =
    if entropy_failed then Native.handshake_entropy_failure_report prior live
    else Native.empty_receive_report observed live register_ok in
  let reg = report.completion = Some (Reactor.InterestChanged Events.WatchRead) in
  let (| next, step |) = Snapshot.advance_live_handshake_receive observed at live result S.empty reg in
  let certificate:Epoch.step_report aes observed at step old
      (if entropy_failed then Epoch.HandshakeStopped None else old) =
    if entropy_failed then Epoch.StopHandshake old () (Gate.StoppedWithoutInput ())
    else match old with
    | Epoch.Initial native -> Epoch.InitialFrame native ()
    | Epoch.Waiting model native -> Epoch.WaitingFrame model native ()
    | _ -> assert False; FStar.Pervasives.false_elim () in
  (| report, next, step, certificate |)
