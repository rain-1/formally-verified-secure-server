module Tls.AcceptWake

module B = LowStar.Buffer
module HS = FStar.HyperStack
module Hs = Tls.HandshakeDriver
module HsBytes = Tls.HandshakeBytes
module HandshakeWake = Tls.HandshakeWake
module Reactor = Tls.Reactor
module S = FStar.Seq
module Trace = Tls.Trace
module U32 = FStar.UInt32
open Tls.Conn
open Tls.State
open Tls.Util

#set-options "--fuel 2 --ifuel 1 --split_queries always --z3rlimit 400"

noextract let waiting_for_hello (aes_enabled:bool)
    (#at:nat) (#before:Reactor.state) (seen:Reactor.observations at before)
    (native:state_bytes) : prop =
  Reactor.Handshaking? before /\ Hs.WaitingForHello? (Reactor.socket before).handshake /\
  (Reactor.socket before).suite == None /\ (Reactor.socket before).aes_enabled == aes_enabled /\
  (Reactor.socket before).drive.mode == Tls.DriverProgress.Serving /\
  (Reactor.socket before).drive.output_pending == 0 /\
  Reactor.receive_gate_open seen /\
  native == initial_state (if aes_enabled then 1uy else 0uy)

noextract let frames_initial_state (#at:nat) (#before #after:Reactor.state)
    (step:Reactor.transition at before after) : Tot bool =
  match step with
  | Reactor.HandshakeStep (Hs.SocketReady _ _) _ _
  | Reactor.HandshakeStep (Hs.AwaitInput _) _ _
  | Reactor.HandshakeStep (Hs.TlsResult Hs.NeedMore _) _ _
  | Reactor.HandshakeStep Hs.Sweep _ _
  | Reactor.HandshakeStep Hs.StopServer _ _ -> true
  | _ -> false

(* This prefix uses exact reactor observations and native state snapshots.
   Socket events can span any number of polls before the first flight. *)
noextract type initial_history (aes_enabled:bool)
    : #at:nat -> #after:Reactor.state -> Reactor.observations at after -> state_bytes -> Type0 =
  | Initialized :
      at:nat -> native:state_bytes{native == initial_state (if aes_enabled then 1uy else 0uy)} ->
      initial_history aes_enabled (Reactor.accepted at aes_enabled) native
  | Frame :
      #earlier:nat -> #before:Reactor.state -> #prior:Reactor.observations earlier before ->
      #native:state_bytes -> initial_history aes_enabled prior native ->
      at:nat{earlier <= at} -> #next:Reactor.state ->
      step:Reactor.transition at before next{frames_initial_state step} ->
      after:state_bytes{after == native} ->
      initial_history aes_enabled (Reactor.advance prior at step) after

let rec initial_history_keeps_state (aes_enabled:bool)
    (#at:nat) (#after:Reactor.state) (#seen:Reactor.observations at after)
    (#native:state_bytes) (history:initial_history aes_enabled seen native)
  : Lemma (ensures waiting_for_hello aes_enabled seen native) (decreases history) =
  match history with
  | Initialized _ _ -> ()
  | Frame #_ #_ #before #observed #_ prior at step _ ->
      initial_history_keeps_state aes_enabled prior;
      match step with
      | Reactor.HandshakeStep event next _ ->
          let Reactor.HandshakeHistory trace _ = observed in
          Hs.reachable_handshake_has_no_http_work trace;
          Hs.next_preserves_handshake_invariant (Reactor.socket before) next at event;
          Reactor.advance_updates_receive_gate observed at step;
          (match event with
           | Hs.SocketReady _ read -> (match read with | Hs.Retry | Hs.Transferred _ | Hs.IoFailed -> ())
           | Hs.AwaitInput _ | Hs.TlsResult Hs.NeedMore _ | Hs.Sweep | Hs.StopServer -> ()
           | _ -> assert False)
      | Reactor.ApplicationStep _ _ _ -> assert False

noextract let is_initial_need_more (#at:nat) (#before #after:Reactor.state)
    (step:Reactor.transition at before after) : Tot bool =
  match step with
  | Reactor.HandshakeStep (Hs.TlsResult Hs.NeedMore _) _ _ -> true
  | _ -> false

(* The result words identify the frame; the public input postcondition
   then supplies equality of all native bytes. *)
noextract let record_incomplete_hello (aes_enabled:bool)
    (#earlier:nat) (#before #after:Reactor.state)
    (prior:Reactor.observations earlier before) (at:nat{earlier <= at})
    (step:Reactor.transition at before after{is_initial_need_more step})
    (before_call after_call:HS.mem) (st:stb)
    (history:initial_history aes_enabled prior (B.as_seq before_call st))
    (res:resb{
      B.get after_call res 0 == 0ul /\
      handshake_input_result before_call after_call st (Reactor.pending_wire prior) res /\
      (incomplete_record (Reactor.pending_wire prior) ==> B.as_seq after_call st == B.as_seq before_call st)})
  : GTot (initial_history aes_enabled (Reactor.advance prior at step) (B.as_seq after_call st)) =
  initial_history_keeps_state aes_enabled history;
  assert (phase_at before_call st == 0uy);
  assert (incomplete_record (Reactor.pending_wire prior));
  Frame history at step (B.as_seq after_call st)

noextract let is_reported_flight (#at:nat) (#before #after:Reactor.state)
    (step:Reactor.transition at before after) (consumed:nat)
    (suite:FStar.UInt8.t) (output:Spec.bytes) : prop =
  match step with
  | Reactor.HandshakeStep (Hs.TlsResult (Hs.ServerFlight count emitted selected) _) next data ->
      count == consumed /\ selected == suite /\ emitted == S.length output /\ data == output /\
      next.position <> Hs.Application
  | _ -> False

noextract let selected_epoch (model:Trace.handshake_model)
    (#at:nat) (#before:Reactor.state) (seen:Reactor.observations at before)
    (native:state_bytes) : prop =
  HandshakeWake.waiting model seen native /\
  Reactor.queued_wire seen == model.server_wire /\ Reactor.written_wire seen == S.empty

(* Check the flight already identified by the native result words against
   the same transition the reactor recorded. *)
noextract let first_flight_at_step (aes_enabled:bool)
    (#earlier:nat) (#before #after:Reactor.state)
    (prior:Reactor.observations earlier before) (at:nat{earlier <= at})
    (before_call after_call:HS.mem) (st:stb) (tr:trb)
    (history:initial_history aes_enabled prior (B.as_seq before_call st))
    (chain:ibuf{B.length chain <= 12000}) (key:ibuf{B.length key == 32}) (rnd:ibuf{B.length rnd == 96})
    (wire:ibuf{B.as_seq before_call wire == Reactor.pending_wire prior})
    (out:ibuf{B.length out == 20480}) (res:resb)
    (length:nat{reported_server_flight before_call after_call st tr chain key rnd wire out res length /\
      length == read_be16 (B.as_seq before_call wire) 3})
    (step:Reactor.transition at before after{
      is_reported_flight step (5 + length) (B.get after_call st (U32.v o_suite))
        (S.slice (B.as_seq after_call out) 0 (U32.v (B.get after_call res 1)))})
  : GTot (model:Trace.handshake_model{
      selected_epoch model (Reactor.advance prior at step) (B.as_seq after_call st) /\
      is_reported_flight step (5 + length) model.suite model.server_wire /\
      Trace.modeled_handshake (S.slice (B.as_seq before_call wire) 5 (5 + length)) aes_enabled
        (B.as_seq before_call chain) (B.as_seq before_call key) (B.as_seq before_call rnd) == Some model /\
      Reactor.pending_wire (Reactor.advance prior at step) ==
        S.slice (B.as_seq before_call wire) (5 + length) (B.length wire)}) =
  initial_history_keeps_state aes_enabled history;
  let model = Trace.reconstruct_reported_flight before_call after_call st tr chain key rnd wire out res length in
  match step with
  | Reactor.HandshakeStep (Hs.TlsResult (Hs.ServerFlight consumed emitted suite) registered_ok) next data ->
      let Reactor.HandshakeHistory _ recorded = prior in
      HsBytes.first_flight_is_exact_staged_output recorded at consumed emitted suite registered_ok next data;
      model
  | _ -> assert False; FStar.Pervasives.false_elim ()

(* The successor of the first flight is the exact starting observation of
   the checked remainder, including a Finished and application actions
   delivered in the same wake. *)
noextract let replay_first_flight_wake (model:Trace.handshake_model)
    (#earlier:nat) (#before:Reactor.state)
    (prior:Reactor.observations earlier before) (at:nat{earlier <= at})
    (#next:Reactor.state) (consumed:pos)
    (step:Reactor.guarded_action at before next{
      is_reported_flight step consumed model.suite model.server_wire})
    (native:state_bytes{selected_epoch model (Reactor.advance prior at step) native})
    (#end_time:nat) (#after:Reactor.state) (#seen:Reactor.observations end_time after)
    (tail:Reactor.wake_steps (Reactor.advance prior at step) end_time after seen)
    (#final:option state_bytes)
    (checked:HandshakeWake.reports model tail native final)
  : GTot (wake:Reactor.wake_steps prior end_time after seen{
      wake == Reactor.Continue #earlier #before #prior at next step #end_time #after #seen tail} &
      HandshakeWake.end_epoch model seen final) =
  let ending = HandshakeWake.replay_waiting_wake model tail native checked in
  (| Reactor.Continue #earlier #before #prior at next step #end_time #after #seen tail, ending |)
