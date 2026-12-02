module Tls.PollEpoch

module Accept = Tls.AcceptWake
module App = Tls.ApplicationDriver
module Driver = Tls.DriverProgress
module Epoch = Tls.ConnectionEpoch
module Events = Tls.ConnectionLifetime
module Gate = Tls.ReceiveGateEpoch
module Hs = Tls.HandshakeDriver
module L = FStar.List.Tot
module Poll = Tls.ReactorPoll
module Reactor = Tls.Reactor
module S = FStar.Seq
module Snapshot = Tls.ReactorSnapshot
module State = Tls.State
module U8 = FStar.UInt8
module U32 = FStar.UInt32
module Wake = Tls.WakeEpoch

#set-options "--fuel 2 --ifuel 1 --split_queries always --z3rlimit 350"

(* Poll notifications can extend the stream ledger or remove the socket.
   They carry the same native state into the first driver action. *)
noextract let certify_notification
    (aes:bool) (#now:nat) (#before:Reactor.state{Poll.parked before})
    (prior:Reactor.observations now before) (at:nat{now <= at}) (#after:Reactor.state)
    (step:Reactor.transition at before after{
      match Reactor.transport_event step with | Some event -> Epoch.notification event | None -> false})
    (stage:Epoch.epoch) (current:Epoch.invariant aes prior stage)
  : GTot (Epoch.step_report aes prior at step stage stage) =
  match stage with
  | Epoch.Initial native ->
      let Epoch.BeforeFlight history = current in
      Accept.initial_history_keeps_state aes history;
      (match step with
       | Reactor.HandshakeStep _ _ _ -> Epoch.InitialFrame native ()
       | _ -> assert False; FStar.Pervasives.false_elim ())
  | Epoch.Waiting model native ->
      let Epoch.AfterFlight _ _ = current in
      let Reactor.HandshakeHistory _ _ = prior in
      (match step with
       | Reactor.HandshakeStep event _ _ ->
           (match event with
            | Hs.SocketReady _ transfer -> (match transfer with | Hs.Retry | Hs.Transferred _ | Hs.IoFailed -> ())
            | Hs.Sweep | Hs.StopServer -> ()
            | _ -> assert False);
           Epoch.WaitingFrame model native ()
       | _ -> assert False; FStar.Pervasives.false_elim ())
  | Epoch.HandshakeStopped model ->
      let Epoch.StoppedHandshake _ _ = current in
      (match step with
       | Reactor.HandshakeStep event _ _ ->
           (match event with
            | Hs.SocketReady _ transfer -> (match transfer with | Hs.Retry | Hs.Transferred _ | Hs.IoFailed -> ())
            | Hs.Sweep | Hs.StopServer -> ()
            | _ -> assert False);
           Epoch.StoppedTransport model ()
       | _ -> assert False; FStar.Pervasives.false_elim ())
  | Epoch.Application model snapshot ->
      let Epoch.Established _ _ _ = current in
      match step with
      | Reactor.ApplicationStep #_ #connection event next data ->
          (match snapshot with
           | Some native ->
               let certificate:Wake.application_report model prior at native step (Some native) =
                 Wake.RecordedApplication #model #now #before #prior #at #native #connection
                   event next data (Wake.Framed native) in
               Epoch.ApplicationStep model native (Some native) certificate (Gate.Unchanged ())
           | None -> assert False; FStar.Pervasives.false_elim ())
      | _ -> assert False; FStar.Pervasives.false_elim ()

private let reported_transfer (report:option Poll.wake_read) : Tot Reactor.observed_transfer =
  match report with | Some read -> read.transfer | None -> Reactor.TransferSkipped

noextract noeq type observed_poll_start
    (aes:bool) (#now:nat) (#before:Reactor.state{Poll.parked before})
    (prior:Reactor.observations now before) (at:nat{now <= at})
    (initial:Poll.boundary_view{Poll.boundary_agrees prior initial})
    (ready:Events.socket_readiness)
    (report:option Poll.wake_read{Poll.wake_read_matches prior initial at ready report})
    (stage:Epoch.epoch) = {
  transfer: data:Reactor.observed_transfer{Poll.valid_readiness_report before initial.connection ready data /\
    data == reported_transfer report};
  resumed: after:Reactor.state{(Reactor.socket after).last_activity == Poll.after_readiness_activity before at transfer};
  first: step:Reactor.transition at before resumed{
    Reactor.observation_bytes step == Reactor.transfer_bytes transfer /\
    Reactor.transport_event step == Some (Hs.SocketReady ready (Poll.read_result transfer))};
  starting_view: view:Snapshot.iteration{view == Poll.after_readiness before initial.connection ready transfer /\
    Snapshot.agrees (Reactor.advance prior at first) view};
  notification: Epoch.step_report aes prior at first stage stage;
}

noextract let begin_observed_poll
    (aes:bool) (#now:nat) (#before:Reactor.state{Poll.parked before})
    (prior:Reactor.observations now before) (at:nat{now <= at})
    (initial:Poll.boundary_view{Poll.boundary_agrees prior initial})
    (ready:Events.socket_readiness)
    (report:option Poll.wake_read{Poll.wake_read_matches prior initial at ready report})
    (stage:Epoch.epoch) (current:Epoch.invariant aes prior stage)
  : GTot (observed_poll_start aes prior at initial ready report stage) =
  let transfer = Poll.bind_wake_read prior initial at ready report in
  let (| after, step, _ |) = Poll.begin_readiness prior at initial.connection ready transfer in
  let view = Poll.after_readiness before initial.connection ready transfer in
  let checked = certify_notification aes prior at step stage current in
  {transfer; resumed = after; first = step; starting_view = view; notification = checked}

(* Publish the same completed wake to the socket ledger and the native
   epoch history, with the registration result used by the Rust dispatcher. *)
noextract let finish_observed_poll
    (aes:bool) (#now:nat) (#before:Reactor.state{Poll.parked before})
    (#prior:Reactor.observations now before) (history:Reactor.poll_history prior)
    (at:nat{now <= at}) (ready:Events.socket_readiness) (transfer:Reactor.observed_transfer)
    (#resumed:Reactor.state)
    (first:Reactor.transition at before resumed{
      Reactor.transport_event first == Some (Hs.SocketReady ready (Poll.read_result transfer)) /\
      Reactor.observation_bytes first == Reactor.transfer_bytes transfer})
    (#later:nat) (#after:Reactor.state{not (Reactor.driving after)})
    (#seen:Reactor.observations later after)
    (wake:Reactor.wake_steps (Reactor.advance prior at first) later after seen)
    (views:list Snapshot.iteration{Snapshot.wake_reports_agree wake views})
    (#stage:Epoch.epoch) (prior_epochs:Epoch.poll_reports aes history stage)
    (notification:Epoch.step_report aes prior at first stage stage)
    (#final:Epoch.epoch) (certified:Epoch.wake_reports aes wake stage final)
  : GTot (outcome:Reactor.dispatch_outcome{
        Reactor.matches_readiness (Reactor.socket before).registered ready outcome /\
        Reactor.retained_interest (Reactor.socket before).registered outcome ==
          (if Hs.Removed? (Reactor.socket after).position then None else Some (Reactor.socket after).registered)} &
      extended:Reactor.poll_history seen{extended == Reactor.Poll history at first wake} &
      updated:Epoch.poll_reports aes extended final{
        updated == Epoch.Polled history prior_epochs at first notification wake certified}) =
  let (| outcome, extended |) = Poll.finish_readiness history at ready transfer first wake views in
  (| outcome, extended, Epoch.Polled history prior_epochs at first notification wake certified |)

(* A witness is tied to the exact guarded actions and snapshots returned
   by the observed driver. Including it prevents a separate epoch replay
   from proving a different wake with the same final phase. *)
noextract type certified_wake (aes:bool) (#at:nat) (#before:Reactor.state)
    (prior:Reactor.observations at before) (stage:Epoch.epoch) =
  (observed:Poll.observed_wake prior & final:Epoch.epoch &
   (let (| _, _, _, wake, _ |) = observed in Epoch.wake_reports aes wake stage final))

noextract type run_certified_wake (aes:bool) =
  #at:nat -> before:Reactor.state{Reactor.driving before} -> prior:Reactor.observations at before ->
  live:Snapshot.iteration{Snapshot.agrees prior live} -> stage:Epoch.epoch ->
  Epoch.invariant aes prior stage -> GTot (certified_wake aes prior stage)

noextract type certified_action (aes:bool) (#start:nat) (#before:Reactor.state)
    (prior:Reactor.observations start before) (stage:Epoch.epoch) =
  (observed:Poll.observed_action prior & final:Epoch.epoch &
    (let (| at, _, step, _ |) = observed in Epoch.step_report aes prior at step stage final))

noextract type observe_certified_action (aes:bool) =
  #start:nat -> before:Reactor.state{Reactor.driving before} -> prior:Reactor.observations start before ->
  live:Snapshot.iteration{Snapshot.agrees prior live} ->
  stage:Epoch.epoch -> Epoch.invariant aes prior stage ->
  GTot (certified_action aes prior stage)

noextract let rec run_certified_actions
    (aes:bool) (perform:observe_certified_action aes)
    (#start:nat) (before:Reactor.state{Reactor.driving before}) (prior:Reactor.observations start before)
    (live:Snapshot.iteration{Snapshot.agrees prior live}) (stage:Epoch.epoch)
    (current:Epoch.invariant aes prior stage)
  : GTot (certified_wake aes prior stage)
      (decreases %[(Snapshot.capture live).wire_pending; (Snapshot.capture live).request_pending;
        Driver.phase_rank (Snapshot.capture live).mode; (Snapshot.capture live).response_remaining;
        (Snapshot.capture live).output_pending]) =
  let (| observed, middle, checked |) = perform before prior live stage current in
  let (| at, next, step, next_view |) = observed in
  let seen = Reactor.advance prior at step in
  Reactor.driving_uses_selected_action step;
  let advanced = Epoch.check_step aes prior at step current checked in
  if Reactor.driving next then (
    Reactor.continuing_step_decreases prior at step;
    Snapshot.continuing_capture_decreases prior at step live next_view;
    let (| rest, final, certificates |) = run_certified_actions aes perform next seen next_view middle advanced in
    let (| later, after, final_seen, tail, (| views, final_view |) |) = rest in
    let wake : Poll.observed_wake prior =
      (| later, after, final_seen, Reactor.Continue at next step tail, (| live :: views, final_view |) |) in
    (| wake, final, Epoch.Continue #aes #start #before #prior at next step #stage #middle checked
        #later #after #final_seen tail #final certificates |)
  ) else (
    let stop : Reactor.wake_steps seen at next seen = Reactor.Parked () in
    let wake : Poll.observed_wake prior =
      (| at, next, seen, Reactor.Continue at next step stop, (| [live], next_view |) |) in
    (| wake, middle, Epoch.Continue #aes #start #before #prior at next step #stage #middle checked #at #next #seen stop #middle
        (Epoch.Parked #aes #at #next #seen () middle) |)
  )

noextract noeq type observed_poll_extension
    (aes:bool) (#now:nat) (#before:Reactor.state{Poll.parked before})
    (#prior:Reactor.observations now before) (history:Reactor.poll_history prior)
    (#stage:Epoch.epoch) (epochs:Epoch.poll_reports aes history stage)
    (at:nat{now <= at}) (ready:Events.socket_readiness) (report:option Poll.wake_read)
    (#later:nat) (#after:Reactor.state{not (Reactor.driving after)})
    (#seen:Reactor.observations later after)
    : extended:Reactor.poll_history seen -> final:Epoch.epoch -> Epoch.poll_reports aes extended final -> Type u#1 =
  | ReadinessAndWake :
      #resumed:Reactor.state ->
      first:Reactor.transition at before resumed{
        Reactor.transport_event first == Some (Hs.SocketReady ready (Poll.read_result (reported_transfer report))) /\
        Reactor.observation_bytes first == Reactor.transfer_bytes (reported_transfer report)} ->
      notification:Epoch.step_report aes prior at first stage stage ->
      wake:Reactor.wake_steps (Reactor.advance prior at first) later after seen ->
      #final:Epoch.epoch -> certified:Epoch.wake_reports aes wake stage final ->
      observed_poll_extension aes history epochs at ready report (Reactor.Poll history at first wake) final
        (Epoch.Polled history epochs at first notification wake certified)

noextract type observed_poll_result
    (aes:bool)
    (#now:nat) (#before:Reactor.state{Poll.parked before})
    (#prior:Reactor.observations now before) (history:Reactor.poll_history prior)
    (#stage:Epoch.epoch) (epochs:Epoch.poll_reports aes history stage)
    (at:nat{now <= at}) (initial:Poll.boundary_view{Poll.boundary_agrees prior initial})
    (ready:Events.socket_readiness)
    (report:option Poll.wake_read{Poll.wake_read_matches prior initial at ready report}) =
  (later:nat{at <= later} & after:Reactor.state{not (Reactor.driving after)} &
      seen:Reactor.observations later after &
      outcome:Reactor.dispatch_outcome{Reactor.matches_readiness initial.connection.registered ready outcome} &
      (extended:Reactor.poll_history seen & final:Epoch.epoch & updated:Epoch.poll_reports aes extended final &
       observed_poll_extension aes history epochs at ready report extended final updated &
       retained:option Poll.boundary_view{
         match retained with
         | None -> (Reactor.socket after).position == Hs.Removed /\
             Reactor.retained_interest initial.connection.registered outcome == None
         | Some view -> Poll.boundary_agrees seen view /\
             Reactor.retained_interest initial.connection.registered outcome == Some view.connection.registered}))

noextract let completion_agrees (aes:bool) (#now:nat) (#before:Reactor.state)
    (#prior:Reactor.observations now before) (#stage:Epoch.epoch)
    (continued:certified_wake aes prior stage) (retained:option Poll.boundary_view) : prop =
  let (| observed, _, _ |) = continued in
  let (| _, after, seen, _, (| _, final_view |) |) = observed in
  match retained with
  | None -> (Reactor.socket after).position == Hs.Removed
  | Some view -> Poll.boundary_agrees seen view /\ view.connection == {final_view with parse_pending = false}

noextract let finish_started_poll
    (aes:bool)
    (#now:nat) (#before:Reactor.state{Poll.parked before})
    (#prior:Reactor.observations now before) (history:Reactor.poll_history prior)
    (#stage:Epoch.epoch) (epochs:Epoch.poll_reports aes history stage)
    (at:nat{now <= at}) (initial:Poll.boundary_view{Poll.boundary_agrees prior initial})
    (ready:Events.socket_readiness)
    (report:option Poll.wake_read{Poll.wake_read_matches prior initial at ready report})
    (entry:observed_poll_start aes prior at initial ready report stage)
    (continued:certified_wake aes (Reactor.advance prior at entry.first) stage)
    (retained:option Poll.boundary_view{completion_agrees aes continued retained})
  : GTot (result:observed_poll_result aes history epochs at initial ready report{
      let (| _, _, _, _, (| _, _, _, _, boundary |) |) = result in boundary == retained}) =
  let (| observed, final, certified |) = continued in
  let (| later, after, seen, wake, (| views, _ |) |) = observed in
  Snapshot.capture_agrees prior initial.connection;
  let (| outcome, extended, updated |) =
    finish_observed_poll aes history at ready entry.transfer entry.first wake views epochs entry.notification certified in
  let origin : observed_poll_extension aes history epochs at ready report extended final updated =
    ReadinessAndWake entry.first entry.notification wake certified in
  (| later, after, seen, outcome, (| extended, final, updated, origin, retained |) |)

noextract let complete_observed_poll
    (aes:bool) (drive:run_certified_wake aes)
    (#now:nat) (#before:Reactor.state{Poll.parked before})
    (#prior:Reactor.observations now before) (history:Reactor.poll_history prior)
    (#stage:Epoch.epoch) (epochs:Epoch.poll_reports aes history stage)
    (at:nat{now <= at}) (initial:Poll.boundary_view{Poll.boundary_agrees prior initial})
    (ready:Events.socket_readiness)
    (report:option Poll.wake_read{Poll.wake_read_matches prior initial at ready report})
  : GTot (observed_poll_result aes history epochs at initial ready report) =
  let current = Epoch.check_poll_history aes history epochs in
  let entry = begin_observed_poll aes prior at initial ready report stage current in
  let resumed = entry.resumed in
  let view = entry.starting_view in
  let starting = Reactor.advance prior at entry.first in
  let current = Epoch.check_step aes prior at entry.first current entry.notification in
  let continued : certified_wake aes starting stage =
    if Reactor.driving resumed then drive resumed starting view stage current
    else (
      let stop : Reactor.wake_steps starting at resumed starting = Reactor.Parked () in
      let observed : Poll.observed_wake starting = (| at, resumed, starting, stop, (| [], view |) |) in
      (| observed, stage, Epoch.Parked #aes #at #resumed #starting () stage |)) in
  let (| observed, _, _ |) = continued in
  let (| _, after, seen, _, (| _, final_view |) |) = observed in
  let retained =
    if Poll.parked after then Some (Poll.capture_boundary seen final_view)
    else (
      (match seen with
       | Reactor.HandshakeHistory _ _ -> ()
       | Reactor.ApplicationHistory trace _ -> App.reachable_application_driver trace);
      None) in
  let (| later, after, seen, outcome, (| extended, final, updated, origin, retained |) |) =
    finish_started_poll aes history epochs at initial ready report entry continued retained in
  (| later, after, seen, outcome, (| extended, final, updated, origin, retained |) |)

(* Successful registration and a matching native init report establish
   the first boundary view and epoch for the allocated socket. *)
noextract let accept_observed_epoch
    (#live:nat{live < 4096}) (#next:nat{next < 18446744073709551615}) (#ids:list nat)
    (slots:Events.connection_slots live) (reserved:Events.connection_ids next ids)
    (at:nat) (aes:bool)
    (native:State.state_bytes{native == State.initial_state (if aes then 1uy else 0uy)})
    (observed:Poll.boundary_view{
      observed.connection == {Poll.initial_view aes with native_phase = U8.v (S.index native (U32.v State.o_phase))} /\
      observed.last_activity == at /\ not observed.lingering})
  : GTot (id:nat{id == next /\ id > 0 /\ ~(L.memP id ids)} &
      Events.connection_slots (live + 1) & Events.connection_ids (next + 1) (next :: ids) &
      (view:Poll.boundary_view{view == observed /\ Poll.boundary_agrees (Reactor.accepted at aes) view} &
       history:Reactor.poll_history (Reactor.accepted at aes){history == Reactor.Accept at aes} &
       epochs:Epoch.poll_reports aes history (Epoch.Initial native){epochs == Epoch.Accepted #aes at})) =
  let (| id, slots, ids, (| view, history |) |) = Poll.accept_registered_tls slots reserved at aes native observed in
  (| id, slots, ids, (| view, history, Epoch.Accepted #aes at |) |)

noextract let apply_lifetime_epoch
    (aes:bool) (#now:nat) (#before:Reactor.state{Poll.parked before})
    (#prior:Reactor.observations now before) (history:Reactor.poll_history prior)
    (#stage:Epoch.epoch) (epochs:Epoch.poll_reports aes history stage)
    (at:nat{now <= at}) (live:Snapshot.iteration{Snapshot.agrees prior live}) (stop:bool)
  : GTot (after:Reactor.state{not (Reactor.driving after) /\
        (Reactor.socket after).position == Poll.lifetime_position before at stop} &
      step:Reactor.transition at before after{
        Reactor.transport_event step == Some (Poll.lifetime_event stop) /\
        Reactor.observation_bytes step == S.empty /\
        Snapshot.agrees (Reactor.advance prior at step) live} &
      extended:Reactor.poll_history (Reactor.advance prior at step){
        extended == Reactor.Poll history at step (Reactor.Parked ())} &
      notification:Epoch.step_report aes prior at step stage stage &
      updated:Epoch.poll_reports aes extended stage{
        updated == Epoch.Polled history epochs at step notification (Reactor.Parked ())
          (Epoch.Parked () stage)}) =
  let (| after, step, extended |) = Poll.apply_lifetime_event history at live stop in
  let current = Epoch.check_poll_history aes history epochs in
  let notification = certify_notification aes prior at step stage current in
  let seen = Reactor.advance prior at step in
  let wake : Reactor.wake_steps seen at after seen = Reactor.Parked () in
  let checked = Epoch.Parked #aes #at #after #seen () stage in
  (| after, step, extended, notification, Epoch.Polled history epochs at step notification wake checked |)
