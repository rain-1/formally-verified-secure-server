module Tls.HandshakeWake

module AppWake = Tls.WakeEpoch
module B = LowStar.Buffer
module HS = FStar.HyperStack
module Hs = Tls.HandshakeDriver
module HsBytes = Tls.HandshakeBytes
module Native = Tls.NativeEpoch
module Prefix = Tls.RecordPrefix
module Reactor = Tls.Reactor
module S = FStar.Seq
module Trace = Tls.Trace
open Tls.Conn
open Tls.State
open Tls.Util

#set-options "--fuel 2 --ifuel 1 --split_queries always --z3rlimit 400"

noextract let waiting (model:Trace.handshake_model)
    (#at:nat) (#before:Reactor.state) (seen:Reactor.observations at before)
    (native:state_bytes) : prop =
  match seen with
  | Reactor.HandshakeHistory _ recorded -> Native.waiting_epoch recorded model native
  | Reactor.ApplicationHistory _ _ -> False

noextract let frames_waiting_step (#at:nat) (#before #after:Reactor.state)
    (step:Reactor.transition at before after) : Tot bool =
  match step with
  | Reactor.HandshakeStep event next _ ->
      Native.frames_waiting_epoch event && next.position <> Hs.Application
  | Reactor.ApplicationStep _ _ _ -> false

noextract let frame_waiting_step (model:Trace.handshake_model)
    (#start:nat) (#before #after:Reactor.state)
    (prior:Reactor.observations start before) (at:nat{start <= at})
    (step:Reactor.transition at before after{frames_waiting_step step})
    (native:state_bytes{waiting model prior native})
  : Lemma (waiting model (Reactor.advance prior at step) native) =
  match step with
  | Reactor.HandshakeStep event next data ->
      let Reactor.HandshakeHistory _ recorded = prior in
      let _ = Native.preserve_waiting_epoch recorded model native at event next data native in
      ()
  | Reactor.ApplicationStep _ _ _ -> assert False

noextract let finished_step (#at:nat) (#before #after:Reactor.state)
    (step:Reactor.transition at before after) (consumed:pos) : prop =
  match step with
  | Reactor.HandshakeStep (Hs.TlsResult (Hs.ClientFinished count) _) next data ->
      count == consumed /\ next.position == Hs.Application /\ data == S.empty
  | _ -> False

noextract let finished_call (before after:HS.mem) (st:stb) (res:resb)
    (wire:Spec.bytes) (length:nat) : prop =
  5 <= S.length wire /\ S.index wire 0 == 23uy /\ length == read_be16 wire 3 /\
  length <= 16640 /\ 5 + length <= S.length wire /\
  authenticated_client_finished before st wire length /\
  client_finished_result (B.as_seq before st) (B.as_seq after st) (B.as_seq after res) (5 + length)

noextract let accepted_finished_epoch (model:Trace.handshake_model)
    (#start:nat) (#before #after:Reactor.state)
    (prior:Reactor.observations start before) (at:nat{start <= at})
    (step:Reactor.transition at before after) (consumed:pos) (native:state_bytes) : prop =
  waiting model prior native /\ finished_step step consumed /\
  consumed <= S.length (Reactor.pending_wire prior) /\
  Reactor.Established? after /\ (Reactor.socket after).suite == Some model.suite /\
  Reactor.written_wire (Reactor.advance prior at step) == model.server_wire /\
  Reactor.pending_wire (Reactor.advance prior at step) ==
    S.slice (Reactor.pending_wire prior) consumed (S.length (Reactor.pending_wire prior)) /\
  Trace.modeled_client_finished model (Reactor.pending_wire prior)

(* The raw contract and the modeled driver step refer to the same input.
   The application suffix inherits the exact queue and written history. *)
noextract let finish_waiting_step (model:Trace.handshake_model)
    (#start:nat) (#before_state #after_state:Reactor.state)
    (prior:Reactor.observations start before_state) (at:nat{start <= at})
    (before after:HS.mem) (st:stb{waiting model prior (B.as_seq before st)}) (res:resb)
    (length:nat{finished_call before after st res (Reactor.pending_wire prior) length})
    (step:Reactor.transition at before_state after_state{finished_step step (5 + length)})
  : GTot (epoch:Trace.application_history model (B.as_seq after st) 0 0{
      accepted_finished_epoch model prior at step (5 + length) (B.as_seq before st)}) =
  match step with
  | Reactor.HandshakeStep event next data ->
      let Reactor.HandshakeHistory trace recorded = prior in
      let wire = Reactor.pending_wire prior in
      Trace.accepted_finished_matches_model before after st model wire res;
      Reactor.step_keeps_cipher_selection prior at step;
      HsBytes.step_preserves_staged_output recorded at event next data;
      let next_recorded = HsBytes.ObserveStep recorded at event next data in
      let _ = HsBytes.completed_handshake_bytes next_recorded in
      Trace.ApplicationStart (B.as_seq after st)
  | Reactor.ApplicationStep _ _ _ -> assert False; FStar.Pervasives.false_elim ()

noextract type end_epoch (model:Trace.handshake_model)
    (#at:nat) (#after:Reactor.state) (seen:Reactor.observations at after)
    : option state_bytes -> Type0 =
  | Waiting :
      native:state_bytes{waiting model seen native} -> end_epoch model seen (Some native)
  | Application :
      native:option state_bytes{
        Reactor.Established? after /\ (Reactor.socket after).suite == Some model.suite /\
        (None? native ==> (Reactor.socket after).position == Hs.Removed)} ->
      AppWake.epoch model native -> end_epoch model seen native

(* Waiting frames can repeat until this wake parks. Once Finished occurs,
   the same wake uses the application certificates for all its later actions. *)
noextract type reports (model:Trace.handshake_model)
    (#start:nat) (#before:Reactor.state) (#prior:Reactor.observations start before)
    : #end_time:nat -> #after:Reactor.state -> #seen:Reactor.observations end_time after ->
      Reactor.wake_steps prior end_time after seen -> state_bytes -> option state_bytes -> Type0 =
  | ParkedWaiting :
      stopped:unit{not (Reactor.driving before)} -> native:state_bytes ->
      reports model #start #before #prior #start #before #prior
        (Reactor.Parked #start #before #prior stopped) native (Some native)
  | WaitingFrame :
      at:nat{start <= at} -> next:Reactor.state ->
      step:Reactor.guarded_action at before next{frames_waiting_step step} ->
      native:state_bytes ->
      #end_time:nat -> #after:Reactor.state -> #seen:Reactor.observations end_time after ->
      tail:Reactor.wake_steps (Reactor.advance prior at step) end_time after seen ->
      #final:option state_bytes ->
      reports model #at #next #(Reactor.advance prior at step) #end_time #after #seen tail native final ->
      reports model #start #before #prior #end_time #after #seen
        (Reactor.Continue #start #before #prior at next step #end_time #after #seen tail) native final
  | AcceptedFinished :
      at:nat{start <= at} -> next:Reactor.state ->
      step:Reactor.guarded_action at before next ->
      native:state_bytes -> application:state_bytes ->
      consumed:pos{accepted_finished_epoch model prior at step consumed native} ->
      Trace.application_history model application 0 0 ->
      #end_time:nat -> #after:Reactor.state -> #seen:Reactor.observations end_time after ->
      tail:Reactor.wake_steps (Reactor.advance prior at step) end_time after seen ->
      #final:option state_bytes ->
      AppWake.wake_reports model #at #next #(Reactor.advance prior at step) #end_time #after #seen
        tail (Some application) final ->
      reports model #start #before #prior #end_time #after #seen
        (Reactor.Continue #start #before #prior at next step #end_time #after #seen tail) native final

noextract let rec replay_waiting_wake (model:Trace.handshake_model)
    (#start:nat) (#before:Reactor.state) (#prior:Reactor.observations start before)
    (#end_time:nat) (#after:Reactor.state) (#seen:Reactor.observations end_time after)
    (wake:Reactor.wake_steps prior end_time after seen)
    (native:state_bytes{waiting model prior native}) (#final:option state_bytes)
    (checked:reports model wake native final)
  : GTot (end_epoch model seen final) (decreases checked) =
  match checked with
  | ParkedWaiting _ native -> Waiting native
  | WaitingFrame at _ step native tail remaining ->
      frame_waiting_step model prior at step native;
      replay_waiting_wake model tail native remaining
  | AcceptedFinished _ _ _ _ application _ started tail remaining ->
      let epoch = AppWake.replay_wake model tail (AppWake.Live application 0 0 started) remaining in
      Application final epoch

noextract let replay_waiting_poll (model:Trace.handshake_model)
    (#start:nat) (#before:Reactor.state) (prior:Reactor.observations start before)
    (at:nat{start <= at}) (#resumed:Reactor.state)
    (first:Reactor.transition at before resumed{frames_waiting_step first})
    (#end_time:nat) (#after:Reactor.state) (#seen:Reactor.observations end_time after)
    (wake:Reactor.wake_steps (Reactor.advance prior at first) end_time after seen)
    (native:state_bytes{waiting model prior native}) (#final:option state_bytes)
    (checked:reports model wake native final)
  : GTot (end_epoch model seen final) =
  frame_waiting_step model prior at first native;
  replay_waiting_wake model wake native checked

noextract let phase_one_result (#at:nat) (#before #after:Reactor.state)
    (step:Reactor.transition at before after) (h:HS.mem) (st:stb) (res:resb) : prop =
  match step with
  | Reactor.HandshakeStep (Hs.TlsResult Hs.NeedMore _) _ _ ->
      B.get h res 0 == 0ul /\ B.get h res 3 == 0ul /\ phase_at h st == 1uy
  | Reactor.HandshakeStep (Hs.TlsResult Hs.CompatibilityCcs _) _ _ ->
      Prefix.native_handshake_report (Reactor.socket before) h st res None Hs.CompatibilityCcs
  | _ -> False

(* The two continuing native reports use the same frame as socket actions,
   with whole-state equality derived from the public input contract. *)
let frame_waiting_input (model:Trace.handshake_model)
    (#start:nat) (#before #after:Reactor.state)
    (prior:Reactor.observations start before) (at:nat{start <= at})
    (step:Reactor.transition at before after{frames_waiting_step step})
    (before_call after_call:HS.mem) (st:stb{waiting model prior (B.as_seq before_call st)})
    (res:resb{phase_one_result step after_call st res})
  : Lemma
      (requires handshake_input_result before_call after_call st (Reactor.pending_wire prior) res /\
        ((incomplete_record (Reactor.pending_wire prior) \/ compatibility_ccs_record (Reactor.pending_wire prior)) ==>
          B.as_seq after_call st == B.as_seq before_call st))
      (ensures B.as_seq after_call st == B.as_seq before_call st /\
        waiting model (Reactor.advance prior at step) (B.as_seq after_call st)) =
  (match step with
   | Reactor.HandshakeStep (Hs.TlsResult Hs.NeedMore _) _ _
   | Reactor.HandshakeStep (Hs.TlsResult Hs.CompatibilityCcs _) _ _ ->
       let Reactor.HandshakeHistory _ _ = prior in
       Native.continuing_handshake_input_frames_state before_call after_call st (Reactor.pending_wire prior) res
   | _ -> assert False);
  frame_waiting_step model prior at step (B.as_seq before_call st)
