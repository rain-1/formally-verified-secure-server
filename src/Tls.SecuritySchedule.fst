module Tls.SecuritySchedule

module Epoch = Tls.ConnectionEpoch
module Events = Tls.ConnectionLifetime
module Hs = Tls.HandshakeDriver
module List = FStar.List.Tot
module PollEpoch = Tls.PollEpoch
module Projection = Tls.SecurityProjection
module Reactor = Tls.Reactor
module Poll = Tls.ReactorPoll
module State = Tls.State
module Table = Tls.PollTable
module U8 = FStar.UInt8
module U32 = FStar.UInt32
open Tls.ReactorPoll
open Tls.PollTable
open Tls.SecurityTrace

#set-options "--fuel 2 --ifuel 1 --split_queries always --z3rlimit 250"

noextract noeq type projected_history (aes:bool) (id:pos) = {
  time: nat;
  state: Reactor.state;
  seen: Reactor.observations time state;
  history: Reactor.poll_history seen;
  stage: Epoch.epoch;
  reports: Epoch.poll_reports aes history stage;
  checkpoint: value:Projection.server_projection aes id seen stage{
    value == Projection.project_server_history aes id history reports};
}

noextract type connection_histories (aes:bool) = id:pos -> GTot (option (projected_history aes id))

private noextract let history_events (#aes:bool) (#id:pos)
    (entry:option (projected_history aes id)) : GTot (Projection.server_events id) =
  match entry with
  | None -> []
  | Some completed -> Projection.projection_events completed.checkpoint

noextract noeq type schedule (aes:bool) = {
  events: list event;
  histories: connection_histories aes;
  exact: proof:unit{forall (id:pos).
    List.filter (Projection.belongs_to_server id) events == history_events (histories id)};
}

noextract let empty_schedule (aes:bool) : schedule aes =
  {events = []; histories = (fun _ -> None); exact = ()}

private let rec filter_append (id:pos) (prefix suffix:list event)
  : Lemma (List.filter (Projection.belongs_to_server id) (List.append prefix suffix) ==
      List.append (List.filter (Projection.belongs_to_server id) prefix)
        (List.filter (Projection.belongs_to_server id) suffix)) =
  match prefix with
  | [] -> ()
  | _ :: rest -> filter_append id rest suffix

private let exclusive_owner (reader:pos) (writer:pos{reader <> writer}) (entry:event)
  : Lemma (requires Projection.belongs_to_server writer entry)
      (ensures not (Projection.belongs_to_server reader entry)) =
  match entry with
  | ServerFlightSealed _ _ | ServerEstablished _ _ | ApplicationSealed _ _
  | ApplicationDelivered _ _ | ApplicationSent _ _ | ReceiveGateOpened _ | AuthenticationFailed _
  | Wire (NetworkRead _ _) | Wire (NetworkWrite _ _) | Wire (ConnectionClosed _) -> ()
  | _ -> assert False

private let rec filter_contribution (reader writer:pos) (delta:Projection.server_events writer)
  : Lemma (List.filter (Projection.belongs_to_server reader) delta ==
      (if reader = writer then delta else [])) =
  match delta with
  | [] -> ()
  | entry :: rest ->
      if reader <> writer then exclusive_owner reader writer entry;
      filter_contribution reader writer rest

(* Each notification contributes a contiguous suffix for its own connection.
   The per-connection filter of the shared log is the exact replay of the
   latest certified history, even after other connections advance. *)
private noextract let append_contribution (aes:bool) (id:pos) (prior:schedule aes)
    (delta:Projection.server_events id)
    (completed:projected_history aes id{
      history_events (Some completed) == List.append (history_events (prior.histories id)) delta})
  : GTot (updated:schedule aes{updated.events == List.append prior.events delta /\
      updated.histories id == Some completed /\
      (forall (other:pos). other <> id ==> updated.histories other == prior.histories other)}) =
  let events = List.append prior.events delta in
  let histories : connection_histories aes =
    fun requested -> if requested = id then Some completed else prior.histories requested in
  let show (requested:pos)
    : Lemma (List.filter (Projection.belongs_to_server requested) events == history_events (histories requested)) =
    filter_append requested prior.events delta;
    filter_contribution requested id delta;
    List.append_l_nil (history_events (prior.histories requested)) in
  introduce forall (requested:pos).
    List.filter (Projection.belongs_to_server requested) events == history_events (histories requested)
  with show requested;
  {events; histories; exact = ()}

private noextract let matches_history (aes:bool) (id:pos) (time:nat) (state:Reactor.state)
    (seen:Reactor.observations time state) (history:Reactor.poll_history seen)
    (stage:Epoch.epoch) (reports:Epoch.poll_reports aes history stage)
    (value:option (projected_history aes id)) : prop =
  match value with
  | None -> False
  | Some stored ->
      stored.time == time /\ stored.state == state /\ stored.seen == seen /\
      stored.history == history /\ stored.stage == stage /\ stored.reports == reports

noextract let saved_checkpoint (aes:bool) (id:pos) (before:Table.saved_connection aes)
    (value:option (projected_history aes id)) : prop =
  matches_history aes id before.time before.state before.observed before.history before.stage before.reports value

private noextract let get_checkpoint (aes:bool) (id:pos) (before:Table.saved_connection aes)
    (value:option (projected_history aes id){saved_checkpoint aes id before value})
  : GTot (checkpoint:Projection.server_projection aes id before.observed before.stage{
      checkpoint == Projection.project_server_history aes id before.history before.reports /\
      checkpoint == (Some?.v value).checkpoint}) =
  let Some stored = value in
  stored.checkpoint

(* One successful reservation contributes the initial gate event. A failed
   reservation can leave an unused ID and contributes no security events. *)
noextract let append_admission
    (#live:nat{live < 4096}) (#next:pos{next < 18446744073709551615}) (#ids:list nat)
    (slots:Events.connection_slots live) (reserved:Events.connection_ids next ids)
    (at:nat) (aes:bool) (prior:schedule aes{None? (prior.histories next)})
    (native:State.state_bytes{native == State.initial_state (if aes then 1uy else 0uy)})
    (observed:Poll.boundary_view{
      observed.connection == {Poll.initial_view aes with native_phase = U8.v (FStar.Seq.index native (U32.v State.o_phase))} /\
      observed.last_activity == at /\ not observed.lingering})
  : GTot (Events.connection_slots (live + 1) & Events.connection_ids (next + 1) (next :: ids) &
      saved:Table.saved_connection aes{saved.time == at /\ saved.view == observed /\ saved.stage == Epoch.Initial native} &
      updated:schedule aes{updated.events == List.append prior.events [ReceiveGateOpened (ServerRun next)] /\
        saved_checkpoint aes next saved (updated.histories next) /\
        (forall (other:pos). other <> next ==> updated.histories other == prior.histories other)}) =
  let (| id, slots, ids, (| view, history, reports |) |) =
    PollEpoch.accept_observed_epoch slots reserved at aes native observed in
  let seen = Reactor.accepted at aes in
  let stage = Epoch.Initial native in
  let state = Reactor.Handshaking (Tls.HandshakeDriver.accept at aes) in
  let saved : Table.saved_connection aes = {time = at; state; observed = seen; history; stage; reports; view} in
  let checkpoint = Projection.project_server_history aes id history reports in
  let completed : projected_history aes id = {time = at; state; seen; history; stage; reports; checkpoint} in
  let updated = append_contribution aes id prior [ReceiveGateOpened (ServerRun id)] completed in
  (| slots, ids, saved, updated |)

noextract let poll_checkpoint (aes:bool) (id:pos) (at:nat) (raw:U32.t)
    (#old:option (Table.saved_connection aes)) (#outcome:option Reactor.dispatch_outcome)
    (selected:Table.selected_poll aes at raw old outcome)
    (stored:option (projected_history aes id)) : prop =
  match selected with
  | Table.Missing -> True
  | Table.Selected _ _ _ completed ->
      let (| time, state, seen, _, (| history, stage, reports, _, _ |) |) = completed in
      matches_history aes id time state seen history stage reports stored

(* Missing epoll tokens contribute no event. The completed poll is used even
   when the connection table evicts the socket in that same dispatch. *)
noextract let append_selected_poll (aes:bool) (id:pos) (at:nat) (raw:U32.t)
    (prior:schedule aes)
    (#old:option (Table.saved_connection aes){
      match old with | None -> True | Some before -> saved_checkpoint aes id before (prior.histories id)})
    (#outcome:option Reactor.dispatch_outcome)
    (selected:Table.selected_poll aes at raw old outcome)
  : GTot (delta:Projection.server_events id & updated:schedule aes{
      updated.events == List.append prior.events delta /\
      (None? old ==> updated == prior) /\
      poll_checkpoint aes id at raw selected (updated.histories id) /\
      (match Table.retained_after_poll aes at raw selected with
       | None -> True
       | Some saved -> saved_checkpoint aes id saved (updated.histories id)) /\
      (forall (other:pos). other <> id ==> updated.histories other == prior.histories other)}) =
  match selected with
  | Table.Missing -> List.append_l_nil prior.events; (| [], prior |)
  | Table.Selected before _ _ completed ->
      let (| time, state, seen, _, (| history, stage, reports, origin, _ |) |) = completed in
      let checkpoint = get_checkpoint aes id before (prior.histories id) in
      let PollEpoch.ReadinessAndWake first notification wake certified = origin in
      let (| delta, checkpoint |) = Projection.extend_server_projection aes id before.history before.reports
        checkpoint at first notification wake certified in
      let after : projected_history aes id = {time; state; seen; history; stage; reports; checkpoint} in
      (| delta, append_contribution aes id prior delta after |)

noextract let tracks_live_connections (aes:bool) (#next:pos)
    (live:Table.live_connections aes next) (recorded:schedule aes) : prop =
  forall (id:pos). match live id with
    | None -> True
    | Some saved -> saved_checkpoint aes id saved (recorded.histories id)

(* Use the same token lookup for dispatch and projection. Each live entry
   continues to have its own checkpoint, including across stale tokens. *)
noextract let install_and_record_poll (aes:bool) (#next:pos) (id:pos) (at:nat) (raw:U32.t)
    (live:Table.live_connections aes next)
    (recorded:schedule aes{tracks_live_connections aes live recorded})
    (#outcome:option Reactor.dispatch_outcome)
    (selected:Table.selected_poll aes at raw (live id) outcome)
  : GTot (remaining:Table.live_connections aes next{remaining id == Table.retained_after_poll aes at raw selected} &
      delta:Projection.server_events id & updated:schedule aes{
        tracks_live_connections aes remaining updated /\
        updated.events == List.append recorded.events delta /\
        Table.selected_entry_matches aes at raw (live id) (remaining id) outcome /\
        poll_checkpoint aes id at raw selected (updated.histories id) /\
        (None? (live id) ==> updated == recorded) /\
        (forall (other:pos). other <> id ==> remaining other == live other /\
          updated.histories other == recorded.histories other)}) =
  let remaining = Table.apply_selected_poll aes id at raw live selected in
  let (| delta, updated |) = append_selected_poll aes id at raw recorded selected in
  (| remaining, delta, updated |)

noextract let shutdown_checkpoint (aes:bool) (id:pos) (before:Table.saved_connection aes) (at:nat)
    (entry:option (projected_history aes id)) : prop =
  match entry with
  | None -> False
  | Some closed ->
      closed.time == at /\ (Reactor.socket closed.state).position == Hs.Removed /\
      (match closed.history with
       | Reactor.Poll previous sampled step (Reactor.Parked _) ->
           previous === before.history /\ sampled == at /\ Reactor.transport_event step == Some Hs.StopServer
       | _ -> False)

(* Shutdown and idle sweep use the same accumulator as readiness. The
   final projection is kept regardless of the new live-table membership. *)
noextract let append_lifetime_event (aes:bool) (id:pos) (prior:schedule aes)
    (before:Table.saved_connection aes{saved_checkpoint aes id before (prior.histories id)})
    (at:nat{before.time <= at}) (stop:bool)
  : GTot (retained:option (Table.saved_connection aes){
      (None? retained <==> Poll.lifetime_position before.state at stop == Hs.Removed) /\
      (match retained with | None -> True | Some saved -> saved.time == at)} &
      delta:Projection.server_events id & updated:schedule aes{
      updated.events == List.append prior.events delta /\
      (match retained with | None -> True | Some saved -> saved_checkpoint aes id saved (updated.histories id)) /\
      (stop ==> shutdown_checkpoint aes id before at (updated.histories id)) /\
      (forall (other:pos). other <> id ==> updated.histories other == prior.histories other)}) =
  let (| state, step, history, notification, reports |) =
    PollEpoch.apply_lifetime_epoch aes before.history before.reports at before.view.connection stop in
  let seen = Reactor.advance before.observed at step in
  let wake : Reactor.wake_steps seen at state seen = Reactor.Parked () in
  let checked = Epoch.Parked #aes #at #state #seen () before.stage in
  let checkpoint = get_checkpoint aes id before (prior.histories id) in
  let (| delta, checkpoint |) =
    Projection.extend_server_projection aes id before.history before.reports checkpoint at step notification wake checked in
  let completed : projected_history aes id = {
    time = at; state; seen; history; stage = before.stage; reports; checkpoint
  } in
  assert (stop ==> shutdown_checkpoint aes id before at (Some completed));
  let retained =
    if (Reactor.socket state).position = Hs.Removed then None
    else (
      assert (Poll.parked state);
      let view = Poll.capture_boundary seen before.view.connection in
      let saved : Table.saved_connection aes = {time = at; state; observed = seen; history; stage = before.stage; reports; view} in
      Some saved) in
  (| retained, delta, append_contribution aes id prior delta completed |)
