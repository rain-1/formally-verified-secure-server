module Tls.WakeEpoch

module App = Tls.ApplicationDriver
module AppBytes = Tls.ApplicationBytes
module B = LowStar.Buffer
module Driver = Tls.DriverProgress
module HS = FStar.HyperStack
module Hs = Tls.HandshakeDriver
module Http = Tls.HttpTrace
module Reactor = Tls.Reactor
module S = FStar.Seq
module Terminal = Tls.TerminalEpoch
module Trace = Tls.Trace
module U32 = FStar.UInt32
open Tls.Conn
open Tls.State
open Tls.Util

#set-options "--fuel 2 --ifuel 1 --split_queries always --z3rlimit 400"

(* Each step carries private native evidence for the bytes in the reactor
   transition. The Rust observation does not contain a copy of the state. *)
let frames_application_state (event:App.event) : Tot bool =
  match event with
  | App.Transport _ | App.Parse _ | App.ParseFailed | App.RetireKeepAlive
  | App.Input App.NeedMore _ -> true
  | _ -> false

let loses_native_state (event:App.event) : Tot bool =
  match event with
  | App.Input App.InputFailed _ | App.Input (App.ShutdownOutputFailed _) _
  | App.SealFailed | App.RetireAndClose App.CloseFailed -> true
  | _ -> false

noextract let deliver_event (event:App.event) (wire payload:Spec.bytes) : prop =
  match event with
  | App.Input (App.Delivered consumed appended) _ ->
      5 <= S.length wire /\ consumed == 5 + read_be16 wire 3 /\ appended == S.length payload
  | _ -> False

noextract let alert_event (event:App.event) (opened:bool) (level desc:FStar.UInt8.t)
    (input output:Spec.bytes) : prop =
  match event with
  | App.Input (App.Terminal consumed emitted) _ ->
      S.length output == emitted /\ 5 <= S.length input /\
      (let length = read_be16 input 3 in
       if level = 2uy then
         consumed == (if length > 16640 then S.length input else 5 + length)
       else level == 1uy /\ desc == 0uy /\ consumed == 5 + length /\ opened == (S.index input 0 <> 21uy))
  | App.RetireAndClose (App.CloseOutput emitted) ->
      not opened /\ level == 1uy /\ desc == 0uy /\ S.length output == emitted
  | _ -> False

noextract
type change (model:Trace.handshake_model) (event:App.event) (input observed:Spec.bytes)
    (before:state_bytes) : option state_bytes -> Type0 =
  | Framed :
      after:state_bytes{after == before /\ frames_application_state event} ->
      change model event input observed before (Some after)
  | Delivered :
      after:state_bytes{deliver_event event input observed /\
        Trace.modeled_client_application_at model (Trace.client_sequence before) input observed /\
        Trace.application_record_step model before after Trace.ClientToServer} ->
      change model event input observed before (Some after)
  | Sealed :
      plain:Spec.bytes{S.length plain <= 16384} ->
      after:state_bytes{event == App.Seal /\
        observed == Trace.modeled_server_application_at model (Trace.server_sequence before) plain /\
        Trace.application_record_step model before after Trace.ServerToClient} ->
      change model event input observed before (Some after)
  | Alerted :
      opened:bool -> level:FStar.UInt8.t -> desc:FStar.UInt8.t ->
      received:state_bytes{Terminal.read_effect model before received opened} ->
      after:state_bytes{alert_event event opened level desc input observed /\
        (App.Input? event /\ level == 1uy /\ opened ==>
          Terminal.modeled_peer_alert model (Trace.client_sequence before) input) /\
        Trace.application_alert_step model received after level desc observed} ->
      change model event input observed before (Some after)
  | Removed :
      checked:unit{loses_native_state event} ->
      change model event input observed before None

noextract type epoch (model:Trace.handshake_model) : option state_bytes -> Type0 =
  | Live :
      state:state_bytes -> reads:nat -> writes:nat ->
      Trace.application_history model state reads writes -> epoch model (Some state)
  | Gone : epoch model None

(* Incomplete records frame all 512 bytes, even on a writable-only wake
   revisiting a buffered proper prefix. *)
#push-options "--fuel 3"
let incomplete_application_input_preserves_state
    (before after:HS.mem) (st:stb) (wire:ibuf) (out:ibuf{B.length out >= 24})
    (app:ibuf) (res:resb)
  : Lemma
      (requires application_input_result before after st wire out app res /\ B.get after res 0 == 0ul)
      (ensures B.as_seq after st == B.as_seq before st) =
  let input = B.as_seq before wire in
  if S.length input < 5 then ()
  else
    let length = read_be16 input 3 in
    if length > 16640 then assert (U32.v (S.index (B.as_seq after res) 0) == S.length input)
    else if S.length input < 5 + length then ()
    else assert (application_record_result before after st input (S.index input 0) length out app res)
#pop-options

noextract let frame_incomplete_input (model:Trace.handshake_model) (registered_ok:bool)
    (before after:HS.mem) (st:stb) (wire:ibuf) (out:ibuf{B.length out >= 24})
    (app:ibuf) (res:resb{
      application_input_result before after st wire out app res /\ B.get after res 0 == 0ul})
  : GTot (change model (App.Input App.NeedMore registered_ok) (B.as_seq before wire) S.empty
      (B.as_seq before st) (Some (B.as_seq after st))) =
  incomplete_application_input_preserves_state before after st wire out app res;
  Framed (B.as_seq after st)

noextract let dropped_event_removes_connection
    (before:App.connection) (event:App.event{loses_native_state event}) (at:nat)
    (after:App.connection{App.next before at event == Some after})
  : Lemma (after.socket.position == Hs.Removed) =
  match event with
  | App.Input result _ ->
      (match result with | App.InputFailed | App.ShutdownOutputFailed _ -> () | _ -> assert False)
  | App.SealFailed | App.RetireAndClose App.CloseFailed -> ()
  | _ -> assert False

noextract let advance_epoch (model:Trace.handshake_model)
    (#native:state_bytes) (#next:option state_bytes)
    (#event:App.event) (#input #observed:Spec.bytes)
    (prior:epoch model (Some native)) (step:change model event input observed native next)
  : GTot (epoch model next) =
  let Live _ reads writes history = prior in
  match step with
  | Framed after -> Live after reads writes history
  | Delivered after -> Live after (reads + 1) writes (Trace.ApplicationReceive history after)
  | Sealed _ after -> Live after reads (writes + 1) (Trace.ApplicationSeal history after)
  | Alerted opened _ _ received after ->
      let reads_after = reads + (if opened then 1 else 0) in
      let read_history : Trace.application_history model received reads_after writes =
        if opened then Trace.ApplicationReceive history received else history in
      if S.length observed = 0 then Live after reads_after writes read_history
      else Live after reads_after (writes + 1) (Trace.ApplicationSeal read_history after)
  | Removed _ -> Gone

(* One certificate per existing reactor action. In particular, two recorded
   operations share the same native state where their ranges meet. *)
noextract type application_report (model:Trace.handshake_model)
    (#start:nat) (#before:Reactor.state) (prior:Reactor.observations start before) (at:nat)
    (native:state_bytes)
    : #next:Reactor.state -> Reactor.transition at before next -> option state_bytes -> Type0 =
  | RecordedApplication :
      #initial:App.connection{before == Reactor.Established initial} ->
      event:App.event -> next:App.connection{App.next initial at event == Some next} ->
      observed:Spec.bytes{S.length observed == AppBytes.observed_length initial next event} ->
      #after:option state_bytes ->
      change model event (Reactor.pending_wire prior) observed native after ->
      application_report model prior at native (Reactor.ApplicationStep #at #initial event next observed) after

noextract type wake_reports (model:Trace.handshake_model)
    (#start:nat) (#before:Reactor.state) (#prior:Reactor.observations start before)
    : #end_time:nat -> #after:Reactor.state -> #seen:Reactor.observations end_time after ->
      Reactor.wake_steps prior end_time after seen -> option state_bytes -> option state_bytes -> Type0 =
  | NoActions :
      stopped:unit{not (Reactor.driving before)} -> native:option state_bytes ->
      wake_reports model #start #before #prior #start #before #prior
        (Reactor.Parked #start #before #prior stopped) native native
  | RecordAction :
      at:nat{start <= at} -> next:Reactor.state ->
      step:Reactor.transition at before next{Reactor.driving before /\ not (Reactor.readiness step) /\
        Reactor.transition_action step == Some (Reactor.action before) /\
        (Reactor.driving next ==> Driver.precedes (Reactor.socket before).drive (Reactor.socket next).drive)} ->
      native:state_bytes -> next_native:option state_bytes ->
      application_report model prior at native step next_native ->
      #end_time:nat -> #after:Reactor.state -> #seen:Reactor.observations end_time after ->
      tail:Reactor.wake_steps (Reactor.advance prior at step) end_time after seen ->
      #final:option state_bytes ->
      wake_reports model #at #next #(Reactor.advance prior at step) #end_time #after #seen tail next_native final ->
      wake_reports model #start #before #prior #end_time #after #seen
        (Reactor.Continue #start #before #prior at next step #end_time #after #seen tail) (Some native) final

noextract let rec replay_wake (model:Trace.handshake_model)
    (#start:nat) (#before:Reactor.state{Reactor.Established? before /\
      (Reactor.socket before).suite == Some model.suite})
    (#prior:Reactor.observations start before)
    (#end_time:nat) (#after:Reactor.state) (#seen:Reactor.observations end_time after)
    (wake:Reactor.wake_steps prior end_time after seen)
    (#initial:option state_bytes{None? initial ==> (Reactor.socket before).position == Hs.Removed})
    (#final:option state_bytes)
    (state:epoch model initial) (reports:wake_reports model wake initial final)
  : GTot (result:epoch model final{
      Reactor.Established? after /\ (Reactor.socket after).suite == Some model.suite /\
      (None? final ==> (Reactor.socket after).position == Hs.Removed)})
      (decreases reports) =
  match reports with
  | NoActions _ _ -> state
  | RecordAction at _ step _ _ report tail rest ->
      Reactor.step_keeps_cipher_selection prior at step;
      match report with
      | RecordedApplication event next_connection _ change_made ->
          let Reactor.Established initial_connection = before in
          (match change_made with
           | Removed _ -> dropped_event_removes_connection initial_connection event at next_connection
           | _ -> ());
          let carried = advance_epoch model state change_made in
          replay_wake model tail carried rest

noextract let application_notification (#at:nat) (#before #after:Reactor.state)
    (first:Reactor.transition at before after) : Tot bool =
  match first with
  | Reactor.ApplicationStep (App.Transport (Hs.SocketReady _ _)) _ _
  | Reactor.ApplicationStep (App.Transport Hs.Sweep) _ _
  | Reactor.ApplicationStep (App.Transport Hs.StopServer) _ _ -> true
  | _ -> false

(* The notification step only handles the socket. A retained result can be
   used as the starting epoch for the next observed poll. *)
noextract let replay_poll (model:Trace.handshake_model)
    (#start:nat) (#before:Reactor.state{Reactor.Established? before /\
      (Reactor.socket before).suite == Some model.suite /\ not (Reactor.driving before)})
    (prior:Reactor.observations start before)
    (at:nat{start <= at}) (#resumed:Reactor.state)
    (first:Reactor.transition at before resumed{application_notification first})
    (#end_time:nat) (#after:Reactor.state) (#seen:Reactor.observations end_time after)
    (wake:Reactor.wake_steps (Reactor.advance prior at first) end_time after seen)
    (#native:state_bytes) (#final:option state_bytes)
    (state:epoch model (Some native)) (reports:wake_reports model wake (Some native) final)
  : GTot (result:epoch model final{
      Reactor.Established? after /\ (Reactor.socket after).suite == Some model.suite /\
      (None? final ==> (Reactor.socket after).position == Hs.Removed)}) =
  Reactor.step_keeps_cipher_selection prior at first;
  match first with
  | Reactor.ApplicationStep _ _ _ -> replay_wake model wake state reports
  | Reactor.HandshakeStep _ _ _ -> assert False; FStar.Pervasives.false_elim ()

noextract let report_delivery (model:Trace.handshake_model)
    (before after:HS.mem) (st:stb{Trace.application_state (B.as_seq before st) model})
    (wire:ibuf) (out:ibuf{B.length out >= 24}) (app:ibuf)
    (res:resb{application_input_result before after st wire out app res})
    (consumed:pos) (appended:nat) (registered_ok:bool)
    (data:Spec.bytes{
      Http.reported_application_input after res None (App.Delivered consumed appended) /\
      Http.native_application_receive_bytes after after out app res (App.Delivered consumed appended) data})
  : GTot (change model (App.Input (App.Delivered consumed appended) registered_ok)
      (B.as_seq before wire) data (B.as_seq before st) (Some (B.as_seq after st))) =
  Trace.accepted_application_matches_model before after st wire out app res model;
  S.lemma_len_slice (B.as_seq after app) 0 appended;
  Delivered (B.as_seq after st)

noextract let report_seal (model:Trace.handshake_model) (input:Spec.bytes)
    (before after:HS.mem) (st:stb{Trace.application_state (B.as_seq before st) model})
    (plain:ibuf{B.length plain <= 16384}) (out:ibuf{B.length out >= B.length plain + 22})
    (written:nat{Trace.successful_application_seal before after st plain out written})
  : GTot (change model App.Seal input (S.slice (B.as_seq after out) 0 written)
      (B.as_seq before st) (Some (B.as_seq after st))) =
  Trace.accepted_application_seal_matches_model before after st plain out model written;
  Sealed (B.as_seq before plain) (B.as_seq after st)

noextract let report_shutdown (model:Trace.handshake_model) (registered_ok:bool)
    (before received after:HS.mem) (st:stb{Trace.application_state (B.as_seq before st) model})
    (wire:ibuf) (out:ibuf{B.length out >= 24}) (app:ibuf)
    (res:resb{application_input_result before received st wire out app res /\ B.get received res 3 == 2ul})
    (written:nat{written <= 24 /\ alert_output received st 1uy 0uy (B.as_seq after out) written after})
    (consumed:pos{U32.v (B.get received res 0) == consumed})
  : GTot (change model (App.Input (App.Terminal consumed written) registered_ok)
      (B.as_seq before wire) (S.slice (B.as_seq after out) 0 written)
      (B.as_seq before st) (Some (B.as_seq after st))) =
  Terminal.shutdown_input_matches_epoch model before received st wire out app res;
  let opened = S.index (B.as_seq before wire) 0 <> 21uy in
  Trace.certify_application_alert model (B.as_seq received st) (B.as_seq after st) 1uy 0uy
    (B.as_seq after out) written;
  Alerted opened 1uy 0uy (B.as_seq received st) (B.as_seq after st)

noextract let report_local_close (model:Trace.handshake_model) (input:Spec.bytes)
    (before after:HS.mem) (st:stb{Trace.application_state (B.as_seq before st) model})
    (out:ibuf{B.length out >= 24})
    (written:nat{(written == 0 \/ written == 24) /\
      alert_output before st 1uy 0uy (B.as_seq after out) written after})
  : GTot (change model (App.RetireAndClose (App.CloseOutput written)) input
      (S.slice (B.as_seq after out) 0 written) (B.as_seq before st) (Some (B.as_seq after st))) =
  Trace.certify_application_alert model (B.as_seq before st) (B.as_seq after st) 1uy 0uy
    (B.as_seq after out) written;
  Alerted false 1uy 0uy (B.as_seq before st) (B.as_seq after st)

noextract let report_failed_shutdown_reply (model:Trace.handshake_model)
    (#reads #writes:nat) (registered_ok:bool) (before received:HS.mem) (st:stb)
    (prior:Trace.application_history model (B.as_seq before st) reads writes)
    (wire:ibuf) (out:ibuf{B.length out >= 24}) (app:ibuf)
    (res:resb{application_input_result before received st wire out app res})
    (consumed:pos{Http.reported_application_input received res None (App.ShutdownOutputFailed consumed)})
  : GTot (report:change model (App.Input (App.ShutdownOutputFailed consumed) registered_ok)
      (B.as_seq before wire) S.empty (B.as_seq before st) None{
      let input = B.as_seq before wire in
      5 <= S.length input /\ consumed == 5 + read_be16 input 3 /\
      consumed <= S.length input /\ B.as_seq received app == B.as_seq before app /\
      Terminal.terminal_counts model (B.as_seq received st)
        (reads + (if S.index input 0 = 21uy then 0 else 1)) writes}) =
  Terminal.shutdown_failure_keeps_committed_read model before received st prior wire out app res consumed;
  Removed ()
