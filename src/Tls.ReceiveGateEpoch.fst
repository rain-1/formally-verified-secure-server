module Tls.ReceiveGateEpoch

module App = Tls.ApplicationDriver
module B = LowStar.Buffer
module Conn = Tls.Conn
module HS = FStar.HyperStack
module Hs = Tls.HandshakeDriver
module Reactor = Tls.Reactor
module Receive = Tls.ReceiveHistory
module Spec = Tls.Spec
module State = Tls.State
module U32 = FStar.UInt32

#set-options "--fuel 2 --ifuel 1 --split_queries always --z3rlimit 250"

noextract let failed_without_native_input (#at:nat) (#before #after:Reactor.state)
    (step:Reactor.transition at before after) : Tot bool =
  match step with
  | Reactor.HandshakeStep (Hs.TlsResult Hs.InputFailed _) _ _ -> true
  | Reactor.ApplicationStep (App.Input App.InputFailed _) _ _ -> true
  | _ -> false

(* A fatal native result always queues the count reported by input. Shutdown
   may instead queue the result of a separate close call. *)
noextract let terminal_result_matches (#at:nat) (#before #after:Reactor.state)
    (step:Reactor.transition at before after) (consumed emitted:nat) (status:U32.t) : prop =
  match step with
  | Reactor.HandshakeStep (Hs.TlsResult (Hs.TerminalInput used queued) _) _ _
  | Reactor.ApplicationStep (App.Input (App.Terminal used queued) _) _ _ ->
      used == consumed /\ (status == 1ul /\ queued == emitted \/ status == 2ul)
  | Reactor.HandshakeStep (Hs.TlsResult (Hs.ShutdownOutputFailed used) _) _ _
  | Reactor.ApplicationStep (App.Input (App.ShutdownOutputFailed used) _) _ _ ->
      used == consumed /\ status == 2ul /\ emitted == 0
  | _ -> False

(* Transport and continuing receive steps carry the old gate. Only a
   stopping receive needs to classify the exact pending native input. *)
noextract noeq type gate_effect (#start:nat) (#before:Reactor.state)
    (prior:Reactor.observations start before) (at:nat{start <= at})
    (#after:Reactor.state) (step:Reactor.transition at before after)
    (native:option State.state_bytes) : Type u#1 =
  | Unchanged :
      checked:unit{not (Reactor.step_stops_receive_gate step)} -> gate_effect prior at step native
  | StoppedWithoutInput :
      checked:unit{Reactor.receive_gate_open prior /\ Reactor.step_stops_receive_gate step /\
        failed_without_native_input step} ->
      gate_effect prior at step native
  | StoppedByInput :
      before_call:HS.mem -> after_call:HS.mem ->
      st:State.stb{B.live before_call st /\ native == Some (B.as_seq before_call st)} ->
      result:Conn.resb{B.live after_call result /\ Reactor.receive_gate_open prior /\
        Reactor.step_stops_receive_gate step /\
        terminal_result_matches step (U32.v (B.get after_call result 0))
          (U32.v (B.get after_call result 1)) (B.get after_call result 3) /\
        (B.get after_call result 3 == 1ul \/ B.get after_call result 3 == 2ul) /\
        (Conn.input_authentication_failed before_call st (Reactor.pending_wire prior) ==>
          B.get after_call result 3 == 1ul /\ B.get after_call result 2 == 0ul)} ->
      rejected:bool{rejected <==> Conn.input_authentication_failed before_call st (Reactor.pending_wire prior)} ->
      gate_effect prior at step native

noextract let native_rejection (before:HS.mem) (st:State.stb) (wire:Spec.bytes)
  : GTot (rejected:bool{rejected <==> Conn.input_authentication_failed before st wire}) =
  FStar.IndefiniteDescription.strong_excluded_middle (Conn.input_authentication_failed before st wire)

noextract let rejected_authentication (#start:nat) (#before:Reactor.state)
    (#prior:Reactor.observations start before) (#at:nat{start <= at})
    (#after:Reactor.state) (#step:Reactor.transition at before after)
    (#native:option State.state_bytes) (report:gate_effect prior at step native) : Tot bool =
  match report with
  | StoppedByInput _ _ _ _ rejected -> rejected
  | Unchanged _ | StoppedWithoutInput _ -> false

noextract let extend (#start:nat) (#before:Reactor.state)
    (prior:Reactor.observations start before) (at:nat{start <= at})
    (#after:Reactor.state) (step:Reactor.transition at before after)
    (#native:option State.state_bytes) (report:gate_effect prior at step native)
    (#failures:nat) (current:Receive.receive_history (Reactor.receive_gate_open prior) failures)
  : GTot (Receive.receive_history (Reactor.receive_gate_open (Reactor.advance prior at step))
      (failures + (if rejected_authentication report then 1 else 0))) =
  Reactor.advance_updates_receive_gate prior at step;
  match report with
  | Unchanged _ -> current
  | StoppedWithoutInput _ -> Receive.ReceiveStep current false None
  | StoppedByInput _ after_call _ result rejected ->
      Receive.ReceiveStep current rejected (Some (B.get after_call result 3))
