module Tls.ConnectionEpoch

module Accept = Tls.AcceptWake
module Abi = Tls.ReceiveAbi
module AppWake = Tls.WakeEpoch
module B = LowStar.Buffer
module Gate = Tls.ReceiveGateEpoch
module HS = FStar.HyperStack
module Hs = Tls.HandshakeDriver
module HsWake = Tls.HandshakeWake
module Hybrid = Tls.PqcReceive
module Reactor = Tls.Reactor
module Receive = Tls.ReceiveHistory
module S = FStar.Seq
module SeqNum = Tls.Sequence
module Trace = Tls.Trace
module U32 = FStar.UInt32
open Tls.Conn
open Tls.State
open Tls.Util

#set-options "--fuel 2 --ifuel 1 --split_queries always --z3rlimit 400"

noextract type epoch =
  | Initial : native:state_bytes -> epoch
  | Waiting : model:Trace.handshake_model -> native:state_bytes -> epoch
  | Application : model:Trace.handshake_model -> native:option state_bytes -> epoch
  | HandshakeStopped : model:option Trace.handshake_model -> epoch

noextract type invariant (aes:bool) (#at:nat) (#c:Reactor.state) (seen:Reactor.observations at c)
    : epoch -> Type0 =
  | BeforeFlight :
      #native:state_bytes -> Accept.initial_history aes seen native ->
      invariant aes seen (Initial native)
  | AfterFlight :
      model:Trace.handshake_model -> native:state_bytes{HsWake.waiting model seen native} ->
      invariant aes seen (Waiting model native)
  | Established :
      model:Trace.handshake_model ->
      native:option state_bytes{Reactor.Established? c /\ (Reactor.socket c).suite == Some model.suite /\
        (None? native ==> (Reactor.socket c).position == Hs.Removed)} ->
      AppWake.epoch model native -> invariant aes seen (Application model native)
  | StoppedHandshake :
      model:option Trace.handshake_model ->
      checked:unit{Reactor.Handshaking? c /\ not (Reactor.receive_gate_open seen) /\
        (Reactor.socket c).suite == (match model with | Some m -> Some m.suite | None -> None)} ->
      invariant aes seen (HandshakeStopped model)

noextract let handshake_model (stage:epoch) : Tot (option Trace.handshake_model) =
  match stage with
  | Initial _ -> None
  | Waiting model _ | Application model _ -> Some model
  | HandshakeStopped model -> model

noextract let native_snapshot (stage:epoch) : Tot (option state_bytes) =
  match stage with
  | Initial native | Waiting _ native -> Some native
  | Application _ native -> native
  | HandshakeStopped _ -> None

private let handshake_transport (#at:nat) (#before #after:Reactor.state)
    (step:Reactor.transition at before after) : Tot bool =
  match step with
  | Reactor.HandshakeStep (Hs.TlsResult _ _) _ _ -> false
  | Reactor.HandshakeStep _ _ _ -> true
  | Reactor.ApplicationStep _ _ _ -> false

private let stopped_handshake_keeps_suite (#at:nat) (#before #after:Reactor.state)
    (step:Reactor.transition at before after)
  : Lemma
      (requires Reactor.Handshaking? before /\
        (handshake_transport step \/ Reactor.step_stops_receive_gate step))
      (ensures (Reactor.socket after).suite == (Reactor.socket before).suite) =
  match step with
  | Reactor.HandshakeStep event _ _ ->
      (match event with
       | Hs.SocketReady _ read -> (match read with | Hs.Retry | Hs.Transferred _ | Hs.IoFailed -> ())
       | Hs.SocketWrite write _ -> (match write with | Hs.Retry | Hs.Transferred _ | Hs.IoFailed -> ())
       | Hs.TlsResult report _ ->
           (match report with
            | Hs.InputFailed | Hs.TerminalInput _ _ | Hs.ShutdownOutputFailed _ -> ()
            | _ -> assert False)
       | Hs.AwaitInput _ | Hs.HalfClose _ _ | Hs.Sweep | Hs.StopServer -> ())
  | Reactor.ApplicationStep _ _ _ -> assert False

(* Certificates for the very same transition used by the reactor. The
   native snapshots link adjacent certificates, including at poll boundaries. *)
noextract noeq type step_report (aes:bool) (#start:nat) (#before:Reactor.state)
    (prior:Reactor.observations start before) (at:nat{start <= at})
    (#after:Reactor.state) (step:Reactor.transition at before after) : epoch -> epoch -> Type u#1 =
  | InitialFrame :
      native:state_bytes ->
      checked:unit{Accept.frames_initial_state step /\ not (Accept.is_initial_need_more step)} ->
      step_report aes prior at step (Initial native) (Initial native)
  | IncompleteHello :
      before_call:HS.mem -> after_call:HS.mem -> st:stb ->
      res:resb{Accept.is_initial_need_more step /\
        B.get after_call res 0 == 0ul /\
        handshake_input_result before_call after_call st (Reactor.pending_wire prior) res /\
        (incomplete_record (Reactor.pending_wire prior) ==> B.as_seq after_call st == B.as_seq before_call st)} ->
      step_report aes prior at step (Initial (B.as_seq before_call st)) (Initial (B.as_seq after_call st))
  | FirstFlight :
      before_call:HS.mem -> after_call:HS.mem -> st:stb -> tr:trb ->
      chain:ibuf{B.length chain <= 12000} -> key:ibuf{B.length key == 32} -> rnd:ibuf{B.length rnd == 96} ->
      wire:ibuf{B.as_seq before_call wire == Reactor.pending_wire prior} ->
      out:ibuf{B.length out == 20480} -> res:resb ->
      length:nat{reported_server_flight before_call after_call st tr chain key rnd wire out res length /\
        length == read_be16 (B.as_seq before_call wire) 3 /\
        Accept.is_reported_flight step (5 + length) (B.get after_call st (U32.v o_suite))
          (S.slice (B.as_seq after_call out) 0 (U32.v (B.get after_call res 1)))} ->
      model:Trace.handshake_model{Trace.modeled_handshake (S.slice (B.as_seq before_call wire) 5 (5 + length)) aes
        (B.as_seq before_call chain) (B.as_seq before_call key) (B.as_seq before_call rnd) == Some model} ->
      step_report aes prior at step (Initial (B.as_seq before_call st)) (Waiting model (B.as_seq after_call st))
  | HybridFirstFlight :
      call:Hybrid.successful_hello{B.as_seq call.Abi.before call.Abi.wire == Reactor.pending_wire prior} ->
      model:Trace.handshake_model{model == Hybrid.server_flight_model call /\
        Accept.is_reported_flight step (U32.v (B.get call.Abi.after call.Abi.result 0)) model.suite model.server_wire} ->
      step_report aes prior at step (Initial (B.as_seq call.Abi.before call.Abi.state))
        (Waiting model (B.as_seq call.Abi.after call.Abi.state))
  | WaitingFrame :
      model:Trace.handshake_model -> native:state_bytes ->
      checked:unit{HsWake.frames_waiting_step step /\
        (match Reactor.transport_event step with | Some event -> not (Hs.TlsResult? event) | None -> false)} ->
      step_report aes prior at step (Waiting model native) (Waiting model native)
  | WaitingInput :
      model:Trace.handshake_model -> before_call:HS.mem -> after_call:HS.mem -> st:stb ->
      res:resb{HsWake.frames_waiting_step step /\ HsWake.phase_one_result step after_call st res /\
        handshake_input_result before_call after_call st (Reactor.pending_wire prior) res /\
        ((incomplete_record (Reactor.pending_wire prior) \/ compatibility_ccs_record (Reactor.pending_wire prior)) ==>
          B.as_seq after_call st == B.as_seq before_call st)} ->
      step_report aes prior at step (Waiting model (B.as_seq before_call st)) (Waiting model (B.as_seq after_call st))
  | Finished :
      model:Trace.handshake_model -> before_call:HS.mem -> after_call:HS.mem -> st:stb -> res:resb ->
      length:nat{HsWake.finished_call before_call after_call st res (Reactor.pending_wire prior) length /\
        HsWake.finished_step step (5 + length)} ->
      step_report aes prior at step (Waiting model (B.as_seq before_call st))
        (Application model (Some (B.as_seq after_call st)))
  | ApplicationStep :
      model:Trace.handshake_model -> native:state_bytes -> next:option state_bytes ->
      AppWake.application_report model prior at native step next ->
      Gate.gate_effect prior at step (Some native) ->
      step_report aes prior at step (Application model (Some native)) (Application model next)
  | StopHandshake :
      old:epoch{Initial? old \/ Waiting? old} ->
      checked:unit{Reactor.Handshaking? after /\ Reactor.step_stops_receive_gate step} ->
      Gate.gate_effect prior at step (native_snapshot old) ->
      step_report aes prior at step old (HandshakeStopped (handshake_model old))
  | StoppedTransport :
      model:option Trace.handshake_model -> checked:unit{Reactor.Handshaking? after /\ handshake_transport step} ->
      step_report aes prior at step (HandshakeStopped model) (HandshakeStopped model)

noextract let check_step (aes:bool) (#start:nat) (#before:Reactor.state)
    (prior:Reactor.observations start before) (at:nat{start <= at})
    (#after:Reactor.state) (step:Reactor.transition at before after) (#old #next:epoch)
    (state:invariant aes prior old) (reported:step_report aes prior at step old next)
  : GTot (invariant aes (Reactor.advance prior at step) next) =
  match reported with
  | InitialFrame native _ ->
      let BeforeFlight previous = state in
      BeforeFlight (Accept.Frame previous at step native)
  | IncompleteHello before_call after_call st res ->
      let BeforeFlight previous = state in
      BeforeFlight (Accept.record_incomplete_hello aes prior at step before_call after_call st previous res)
  | FirstFlight before_call after_call st tr chain key rnd wire out res length model ->
      let BeforeFlight previous = state in
      let selected = Accept.first_flight_at_step aes prior at before_call after_call st tr previous
        chain key rnd wire out res length step in
      assert (selected == model);
      AfterFlight model (B.as_seq after_call st)
  | HybridFirstFlight call model ->
      let BeforeFlight previous = state in
      Accept.initial_history_keeps_state aes previous;
      let derived = Hybrid.server_flight_model call in
      assert (derived == model);
      (match step with
       | Reactor.HandshakeStep (Hs.TlsResult (Hs.ServerFlight consumed emitted suite) registered_ok) next data ->
           let Reactor.HandshakeHistory _ recorded = prior in
           Tls.HandshakeBytes.first_flight_is_exact_staged_output recorded at consumed emitted suite registered_ok next data;
           AfterFlight model (B.as_seq call.Abi.after call.Abi.state)
       | _ -> assert False; FStar.Pervasives.false_elim ())
  | WaitingFrame model native _ ->
      let AfterFlight _ _ = state in
      HsWake.frame_waiting_step model prior at step native;
      AfterFlight model native
  | WaitingInput model before_call after_call st res ->
      let AfterFlight _ _ = state in
      HsWake.frame_waiting_input model prior at step before_call after_call st res;
      AfterFlight model (B.as_seq after_call st)
  | Finished model before_call after_call st res length ->
      let AfterFlight _ _ = state in
      let history = HsWake.finish_waiting_step model prior at before_call after_call st res length step in
      Established model (Some (B.as_seq after_call st)) (AppWake.Live (B.as_seq after_call st) 0 0 history)
  | ApplicationStep model _ next checked _ ->
      let Established _ _ live = state in
      let AppWake.RecordedApplication event next_connection _ change = checked in
      let Reactor.Established initial_connection = before in
      Reactor.step_keeps_cipher_selection prior at step;
      (match change with
       | AppWake.Removed _ -> AppWake.dropped_event_removes_connection initial_connection event at next_connection
       | _ -> ());
      Established model next (AppWake.advance_epoch model live change)
  | StopHandshake old _ _ ->
      (match state with
       | BeforeFlight previous -> Accept.initial_history_keeps_state aes previous
       | AfterFlight _ _ -> let Reactor.HandshakeHistory _ _ = prior in ()
       | _ -> assert False);
      Reactor.advance_updates_receive_gate prior at step;
      stopped_handshake_keeps_suite step;
      StoppedHandshake (handshake_model old) ()
  | StoppedTransport model _ ->
      let StoppedHandshake _ _ = state in
      Reactor.advance_updates_receive_gate prior at step;
      stopped_handshake_keeps_suite step;
      StoppedHandshake model ()

noextract let receive_effect (aes:bool) (#start:nat) (#before:Reactor.state)
    (prior:Reactor.observations start before) (at:nat{start <= at})
    (#after:Reactor.state) (step:Reactor.transition at before after)
    (#old #next:epoch) (report:step_report aes prior at step old next)
  : GTot (Gate.gate_effect prior at step (native_snapshot old)) =
  match report with
  | ApplicationStep _ _ _ _ gate -> gate
  | StopHandshake _ _ gate -> gate
  | InitialFrame _ _ | IncompleteHello _ _ _ _ | FirstFlight _ _ _ _ _ _ _ _ _ _ _ _ | HybridFirstFlight _ _
  | WaitingFrame _ _ _ | WaitingInput _ _ _ _ _ | Finished _ _ _ _ _ _ | StoppedTransport _ _ ->
      Gate.Unchanged ()

noextract noeq type wake_reports (aes:bool) (#start:nat) (#before:Reactor.state)
    (#prior:Reactor.observations start before)
    : #end_time:nat -> #after:Reactor.state -> #seen:Reactor.observations end_time after ->
      Reactor.wake_steps prior end_time after seen -> epoch -> epoch -> Type u#1 =
  | Parked :
      stopped:unit{not (Reactor.driving before)} -> state:epoch ->
      wake_reports aes #start #before #prior #start #before #prior
        (Reactor.Parked #start #before #prior stopped) state state
  | Continue :
      at:nat{start <= at} -> next:Reactor.state -> step:Reactor.guarded_action at before next ->
      #initial:epoch -> #middle:epoch -> step_report aes prior at step initial middle ->
      #end_time:nat -> #after:Reactor.state -> #seen:Reactor.observations end_time after ->
      tail:Reactor.wake_steps (Reactor.advance prior at step) end_time after seen ->
      #final:epoch ->
      wake_reports aes #at #next #(Reactor.advance prior at step) #end_time #after #seen tail middle final ->
      wake_reports aes #start #before #prior #end_time #after #seen
        (Reactor.Continue #start #before #prior at next step #end_time #after #seen tail) initial final

noextract let rec check_wake (aes:bool) (#start:nat) (#before:Reactor.state)
    (#prior:Reactor.observations start before) (#end_time:nat) (#after:Reactor.state)
    (#seen:Reactor.observations end_time after) (wake:Reactor.wake_steps prior end_time after seen)
    (#initial #final:epoch) (state:invariant aes prior initial) (reports:wake_reports aes wake initial final)
  : GTot (invariant aes seen final) (decreases reports) =
  match reports with
  | Parked _ _ -> state
  | Continue at _ step checked tail remaining ->
      check_wake aes tail (check_step aes prior at step state checked) remaining

let notification (event:Hs.event) : Tot bool =
  Hs.SocketReady? event || Hs.Sweep? event || Hs.StopServer? event

noextract noeq type poll_reports (aes:bool)
    : #at:nat -> #c:Reactor.state -> #seen:Reactor.observations at c ->
      Reactor.poll_history seen -> epoch -> Type u#1 =
  | Accepted :
      at:nat ->
      poll_reports aes #(at) #(Reactor.Handshaking (Hs.accept at aes)) #(Reactor.accepted at aes)
        (Reactor.Accept at aes) (Initial (initial_state (if aes then 1uy else 0uy)))
  | Polled :
      #start:nat -> #before:Reactor.state{not (Reactor.driving before)} ->
      #prior:Reactor.observations start before ->
      history:Reactor.poll_history prior -> #initial:epoch -> poll_reports aes history initial ->
      at:nat{start <= at} -> #resumed:Reactor.state ->
      first:Reactor.transition at before resumed{
        match Reactor.transport_event first with | Some event -> notification event | None -> false} ->
      #middle:epoch -> step_report aes prior at first initial middle ->
      #end_time:nat -> #after:Reactor.state{not (Reactor.driving after)} ->
      #seen:Reactor.observations end_time after ->
      wake:Reactor.wake_steps (Reactor.advance prior at first) end_time after seen ->
      #final:epoch -> wake_reports aes wake middle final ->
      poll_reports aes #end_time #after #seen (Reactor.Poll history at first wake) final

noextract let rec check_poll_history (aes:bool) (#at:nat) (#c:Reactor.state)
    (#seen:Reactor.observations at c) (history:Reactor.poll_history seen)
    (#final:epoch) (reports:poll_reports aes history final)
  : GTot (invariant aes seen final) (decreases reports) =
  match reports with
  | Accepted at -> BeforeFlight (Accept.Initialized at (initial_state (if aes then 1uy else 0uy)))
  | Polled #_ #_ #_ #prior history earlier at first checked wake steps ->
      let previous = check_poll_history aes history earlier in
      let entered = check_step aes prior at first previous checked in
      check_wake aes wake entered steps

noextract type receive_gate_history (#at:nat) (#c:Reactor.state) (seen:Reactor.observations at c) =
  (failures:nat{failures <= 1 /\ (Reactor.receive_gate_open seen ==> failures == 0)} &
   Receive.receive_history (Reactor.receive_gate_open seen) failures)

private noextract let advance_receive_history (aes:bool) (#start:nat) (#before:Reactor.state)
    (prior:Reactor.observations start before) (at:nat{start <= at})
    (#after:Reactor.state) (step:Reactor.transition at before after)
    (#old #next:epoch) (report:step_report aes prior at step old next)
    (gate:receive_gate_history prior)
  : GTot (receive_gate_history (Reactor.advance prior at step)) =
  let (| failures, history |) = gate in
  let change = receive_effect aes prior at step report in
  let rejected = Gate.rejected_authentication change in
  let extended = Gate.extend prior at step change history in
  Receive.authentication_failure_budget extended;
  (| failures + (if rejected then 1 else 0), extended |)

private noextract let rec wake_receive_history (aes:bool) (#start:nat) (#before:Reactor.state)
    (#prior:Reactor.observations start before) (#end_time:nat) (#after:Reactor.state)
    (#seen:Reactor.observations end_time after) (wake:Reactor.wake_steps prior end_time after seen)
    (#initial #final:epoch) (gate:receive_gate_history prior) (reports:wake_reports aes wake initial final)
  : GTot (receive_gate_history seen) (decreases reports) =
  match reports with
  | Parked _ _ -> gate
  | Continue at _ step checked tail remaining ->
      wake_receive_history aes tail (advance_receive_history aes prior at step checked gate) remaining

(* Use the receive evidence in the same transitions as the wire and key
   histories, including handshake completion and removal. *)
noextract let rec receive_history_at_poll_boundary (aes:bool) (#at:nat) (#c:Reactor.state)
    (#seen:Reactor.observations at c) (history:Reactor.poll_history seen)
    (#final:epoch) (reports:poll_reports aes history final)
  : GTot (receive_gate_history seen) (decreases reports) =
  match reports with
  | Accepted at -> (| 0, Receive.FreshConnection |)
  | Polled #_ #_ #_ #prior history earlier at first checked wake steps ->
      let previous = receive_history_at_poll_boundary aes history earlier in
      let entered = advance_receive_history aes prior at first checked previous in
      wake_receive_history aes wake entered steps

(* The same poll history supplies both the stream ledger and the epoch.
   Neither can be replaced by a history from another wake or connection. *)
noextract let connection_at_poll_boundary (aes:bool) (#at:nat) (#c:Reactor.state)
    (#seen:Reactor.observations at c) (history:Reactor.poll_history seen)
    (#final:epoch) (reports:poll_reports aes history final)
  : GTot (streams:Reactor.connection_streams{Reactor.matches_observations seen streams} &
      invariant aes seen final) =
  (| Reactor.streams_at_poll_boundary history, check_poll_history aes history reports |)

noextract let application_at_poll_boundary (aes:bool) (#at:nat) (#c:Reactor.state)
    (#seen:Reactor.observations at c) (history:Reactor.poll_history seen)
    (model:Trace.handshake_model) (native:state_bytes)
    (reports:poll_reports aes history (Application model (Some native)))
  : GTot (streams:Reactor.connection_streams{Reactor.matches_observations seen streams /\
        Reactor.Established? c /\ (Reactor.socket c).suite == Some model.suite} &
      reads:nat{SeqNum.sequence_value (Trace.client_sequence native) == reads /\ reads <= SeqNum.sequence_limit} &
      writes:nat{SeqNum.sequence_value (Trace.server_sequence native) == writes /\
        writes <= SeqNum.write_sequence_limit model.suite} &
      Trace.application_history model native reads writes) =
  let (| streams, checked |) = connection_at_poll_boundary aes history reports in
  let Established _ _ (live : AppWake.epoch model (Some native)) = checked in
  match live with
  | AppWake.Live _ reads writes records ->
      Trace.application_history_counts model #native #reads #writes records;
      (| streams, reads, writes, records |)
  | AppWake.Gone -> assert False; FStar.Pervasives.false_elim ()
