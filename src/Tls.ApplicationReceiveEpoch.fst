module Tls.ApplicationReceiveEpoch

module App = Tls.ApplicationDriver
module B = LowStar.Buffer
module Driver = Tls.DriverProgress
module Epoch = Tls.ConnectionEpoch
module Events = Tls.ConnectionLifetime
module Gate = Tls.ReceiveGateEpoch
module HS = FStar.HyperStack
module Hs = Tls.HandshakeDriver
module Http = Tls.HttpTrace
module Native = Tls.NativeReceive
module Poll = Tls.ReactorPoll
module Prefix = Tls.RecordPrefix
module Reactor = Tls.Reactor
module S = FStar.Seq
module Snapshot = Tls.ReactorSnapshot
module Streams = Tls.ApplicationBytes
module Terminal = Tls.TerminalEpoch
module Trace = Tls.Trace
module U32 = FStar.UInt32
module Wake = Tls.WakeEpoch
open Tls.Conn
open Tls.State
open Tls.Util

#set-options "--fuel 2 --ifuel 1 --split_queries always --z3rlimit 450"

private noextract let fatal_change (model:Trace.handshake_model) (#reads #writes:nat)
    (before after:HS.mem) (st:stb) (wire:ibuf) (out:ibuf{B.length out >= 24})
    (app:ibuf)
    (res:resb{application_input_result before after st wire out app res /\
      B.get after res 3 == 1ul /\ U32.v (B.get after res 1) <= B.length out})
    (history:Trace.application_history model (B.as_seq before st) reads writes)
    (consumed:pos{consumed == U32.v (B.get after res 0)}) (registered_ok:bool)
  : GTot (Wake.change model
      (App.Input (App.Terminal consumed (U32.v (B.get after res 1))) registered_ok)
      (B.as_seq before wire) (S.slice (B.as_seq after out) 0 (U32.v (B.get after res 1)))
      (B.as_seq before st) (Some (B.as_seq after st))) =
  Terminal.fatal_input_matches_epoch model before after st wire out app res history;
  let input = B.as_seq before wire in
  let state = B.as_seq before st in
  let next = B.as_seq after st in
  let length = read_be16 input 3 in
  let written = U32.v (B.get after res 1) in
  let alert = S.slice (B.as_seq after out) 0 written in
  S.lemma_len_slice (B.as_seq after out) 0 written;
  if length > 16640 then Wake.Alerted false 2uy 22uy state next
  else
    let rejection_effect (reason:application_rejection_reason) (opened:state_bytes) : prop =
      Terminal.read_effect model state opened (rejection_consumes_sequence reason) /\
      Trace.application_alert_step model opened next 2uy (rejection_alert reason) alert in
    let reason = FStar.IndefiniteDescription.indefinite_description_ghost application_rejection_reason
      (fun reason -> exists (opened:state_bytes). rejection_effect reason opened) in
    let opened = FStar.IndefiniteDescription.indefinite_description_ghost state_bytes (rejection_effect reason) in
    Wake.Alerted (rejection_consumes_sequence reason) 2uy (rejection_alert reason) opened next

private let shutdown_has_no_output (before after:HS.mem) (st:stb) (wire:ibuf)
    (out:ibuf{B.length out >= 24}) (app:ibuf) (res:resb)
  : Lemma (requires application_input_result before after st wire out app res /\ B.get after res 3 == 2ul)
          (ensures B.get after res 1 == 0ul) =
  let input = B.as_seq before wire in
  assert (5 <= S.length input);
  let length = read_be16 input 3 in
  assert (length <= 16640 /\ 5 + length <= S.length input);
  assert (application_record_result before after st input (S.index input 0) length out app res)

private noextract let native_change (model:Trace.handshake_model) (#reads #writes:nat)
    (before after closed:HS.mem) (st:stb) (wire:ibuf) (out:ibuf{B.length out >= 24}) (app:ibuf)
    (res:resb{application_input_result before after st wire out app res /\
      result_bounds (B.as_seq after res) (B.length wire) (B.length app)})
    (fallback:Hs.fallback_output false{
      (B.get after res 3 == 2ul /\ B.get after res 1 == 0ul ==>
        (match fallback with
         | Some length -> B.live closed out /\ alert_output after st 1uy 0uy (B.as_seq closed out) length closed
         | None -> True))})
    (registered_ok:bool)
    (history:Trace.application_history model (B.as_seq before st) reads writes)
    (result:App.input_result{Http.reported_application_input after res fallback result})
    (data:Spec.bytes{Http.native_application_receive_bytes after closed out app res result data})
  : GTot (native:option state_bytes &
      Wake.change model (App.Input result registered_ok) (B.as_seq before wire) data
        (B.as_seq before st) native) =
  Trace.application_history_counts model history;
  match result with
  | App.InputFailed -> assert False; FStar.Pervasives.false_elim ()
  | App.NeedMore ->
      (| Some (B.as_seq after st), Wake.frame_incomplete_input model registered_ok before after st wire out app res |)
  | App.Delivered consumed appended ->
      (| Some (B.as_seq after st),
         Wake.report_delivery model before after st wire out app res consumed appended registered_ok data |)
  | App.ShutdownOutputFailed consumed ->
      (| None, Wake.report_failed_shutdown_reply model registered_ok before after st history wire out app res consumed |)
  | App.Terminal consumed emitted ->
      if B.get after res 3 = 2ul then (
        shutdown_has_no_output before after st wire out app res;
        match fallback with
        | Some _ ->
            (| Some (B.as_seq closed st),
               Wake.report_shutdown model registered_ok before after closed st wire out app res emitted consumed |)
        | None -> assert False; FStar.Pervasives.false_elim ()
      ) else (
        assert (B.get after res 3 == 1ul /\ U32.v (B.get after res 1) == emitted);
        (| Some (B.as_seq after st), fatal_change model before after st wire out app res history consumed registered_ok |)
      )

private noextract let certify_receive_gate
    (#now:nat) (#c:App.connection)
    (prior:Reactor.observations now (Reactor.Established c){Reactor.receive_gate_open prior})
    (at:nat{now <= at}) (before after:HS.mem) (st:stb{B.live before st})
    (res:resb{B.live after res /\ U32.v (B.get after res 3) <= 2 /\
      (input_authentication_failed before st (Reactor.pending_wire prior) ==>
        B.get after res 3 == 1ul /\ B.get after res 2 == 0ul)})
    (fallback:Hs.fallback_output false)
    (result:App.input_result{Http.reported_application_input after res fallback result})
    (registered_ok:bool) (next:App.connection{App.next c at (App.Input result registered_ok) == Some next})
    (data:Spec.bytes{S.length data == Streams.observed_length c next (App.Input result registered_ok)})
  : GTot (Gate.gate_effect prior at
      (Reactor.ApplicationStep #at #c (App.Input result registered_ok) next data) (Some (B.as_seq before st))) =
  let status = B.get after res 3 in
  match result with
  | App.InputFailed -> assert False; FStar.Pervasives.false_elim ()
  | App.NeedMore | App.Delivered _ _ -> Gate.Unchanged ()
  | App.Terminal consumed emitted ->
      assert (U32.v (B.get after res 0) == consumed);
      if status = 2ul then Gate.StoppedByInput before after st res false
      else (
        assert (status == 1ul /\ U32.v (B.get after res 1) == emitted);
        Gate.StoppedByInput before after st res (Gate.native_rejection before st (Reactor.pending_wire prior)))
  | App.ShutdownOutputFailed _ -> Gate.StoppedByInput before after st res false

(* The reactor transition and epoch certificate are projections of the same
   receive result, including a separate close call when shutdown needs one. *)
noextract let observe_application_receive
    (aes:bool) (#now:nat) (#c:App.connection{Reactor.driving (Reactor.Established c) /\
      Reactor.action (Reactor.Established c) == Driver.ReceiveTls})
    (#trace:App.history now c) (prior:Streams.observed_history now c trace) (at:nat{now <= at})
    (live:Snapshot.iteration{Snapshot.agrees (Reactor.ApplicationHistory trace prior) live})
    (model:Trace.handshake_model) (#reads #writes:nat)
    (before after closed:HS.mem) (st:stb{B.live before st /\ B.live after st /\ phase_at before st == 2uy /\
      Prefix.native_cipher_suite before st == live.suite})
    (history:Trace.application_history model (B.as_seq before st) reads writes)
    (wire:ibuf{B.live before wire /\ 0 < B.length wire /\ B.length wire == c.socket.drive.wire_pending /\
      B.as_seq before wire == (Streams.collect_observed_bytes prior).wire.pending})
    (out:ibuf{B.live after out /\ B.length out == 20480})
    (app:ibuf{B.live after app /\ B.length app + c.socket.drive.request_pending == 8192})
    (res:resb{B.live after res /\ application_input_result before after st wire out app res /\
      B.get after st (U32.v o_suite) == B.get before st (U32.v o_suite) /\
      (input_authentication_failed before st (B.as_seq before wire) ==>
        B.get after res 3 == 1ul /\ B.get after res 2 == 0ul) /\
      result_bounds (B.as_seq after res) (B.length wire) (B.length app)})
    (fallback:Hs.fallback_output false{
      (B.get after res 3 == 2ul /\ B.get after res 1 == 0ul ==>
        (match fallback with
         | Some length -> B.live closed out /\ alert_output after st 1uy 0uy (B.as_seq closed out) length closed
         | None -> True))})
    (fallback_word:option U32.t{Native.fallback_word_matches
      (B.get after res 3 = 2ul && B.get after res 1 = 0ul) false fallback_word fallback})
    (register_ok:bool)
  : GTot (result:App.input_result{Http.reported_application_input after res fallback result} &
      report:Poll.received_record{Poll.received_record_matches (Reactor.Established c) live report /\
        report.result == Poll.ApplicationReceive (Some result)} &
      next:App.connection{App.next c at
        (App.Input result (report.completion = Some (Reactor.InterestChanged Events.WatchRead))) == Some next} &
      step:Reactor.transition at (Reactor.Established c) (Reactor.Established next){
        Poll.step_matches_receive step report /\
        step == Reactor.ApplicationStep
          (App.Input result (report.completion = Some (Reactor.InterestChanged Events.WatchRead))) next
          (match result with | App.Delivered _ _ -> report.application | App.Terminal _ _ -> report.output | _ -> S.empty)} &
      (calls:Native.receive_call_reports{
         calls.input_call == Some (Native.input_call_report_at after res (B.length wire) (B.length app)) /\
         calls.fallback_close_word == fallback_word} &
       native:option state_bytes &
       Epoch.step_report aes (Reactor.ApplicationHistory trace prior) at step
         (Epoch.Application model (Some (B.as_seq before st))) (Epoch.Application model native))) =
  let observed = Reactor.ApplicationHistory trace prior in
  Snapshot.capture_agrees observed live;
  Reactor.selected_receive_has_open_gate observed;
  assert (Reactor.pending_wire observed == B.as_seq before wire);
  let (| result, report, data |) =
    Native.application_receive_report prior at live before after closed st wire out app res fallback register_ok in
  let registration_ok = report.completion = Some (Reactor.InterestChanged Events.WatchRead) in
  let event = App.Input result registration_ok in
  let (| next, step |) =
    Snapshot.advance_live_application_receive observed at live (Some result) data registration_ok in
  let (| native, change |) =
    native_change model before after closed st wire out app res fallback registration_ok history result data in
  assert (App.next c at event == Some next);
  assert (S.length data == Streams.observed_length c next event);
  assert (step == Reactor.ApplicationStep #at #c event next data);
  let certificate : Wake.application_report model observed at (B.as_seq before st) step native =
    Wake.RecordedApplication #model #now #(Reactor.Established c) #observed #at #(B.as_seq before st) #c
      event next data change in
  let gate = certify_receive_gate observed at before after st res fallback result registration_ok next data in
  let calls:Native.receive_call_reports = {
    Native.input_call = Some (Native.input_call_report_at after res (B.length wire) (B.length app));
    fallback_close_word = fallback_word;
  } in
  (| result, report, next, step,
     (| calls, native, Epoch.ApplicationStep model (B.as_seq before st) native certificate gate |) |)

noextract let observe_empty_application_receive
    (aes:bool) (#now:nat) (#c:App.connection{Reactor.driving (Reactor.Established c)})
    (prior:Reactor.observations now (Reactor.Established c)) (at:nat{now <= at})
    (live:Snapshot.iteration{Snapshot.agrees prior live /\ live.wire == S.empty /\
      Driver.next_action (Snapshot.capture live) true (Some? live.reply) == Driver.ReceiveTls})
    (model:Trace.handshake_model) (native:state_bytes) (register_ok:bool)
  : GTot (report:Poll.received_record{Poll.received_record_matches (Reactor.Established c) live report /\
        report.result == Poll.ApplicationReceive None} &
      next:App.connection{App.next c at
        (Snapshot.application_receive_event None (report.completion = Some (Reactor.InterestChanged Events.WatchRead)))
        == Some next} &
      step:Reactor.transition at (Reactor.Established c) (Reactor.Established next){
        Poll.step_matches_receive step report /\
        step == Reactor.ApplicationStep
          (Snapshot.application_receive_event None (report.completion = Some (Reactor.InterestChanged Events.WatchRead)))
          next S.empty} &
      Epoch.step_report aes prior at step
        (Epoch.Application model (Some native)) (Epoch.Application model (Some native))) =
  let report = Native.empty_receive_report prior live register_ok in
  let registration_ok = report.completion = Some (Reactor.InterestChanged Events.WatchRead) in
  let event = Snapshot.application_receive_event None registration_ok in
  let (| next, step |) = Snapshot.advance_live_application_receive prior at live None S.empty registration_ok in
  let certificate : Wake.application_report model prior at native step (Some native) =
    Wake.RecordedApplication #model #now #(Reactor.Established c) #prior #at #native #c
      event next S.empty (Wake.Framed native) in
  (| report, next, step, Epoch.ApplicationStep model native (Some native) certificate (Gate.Unchanged ()) |)
