module Tls.PollTable

module Epoch = Tls.ConnectionEpoch
module Events = Tls.ConnectionLifetime
module Poll = Tls.ReactorPoll
module Process = Tls.PollEpoch
module Reactor = Tls.Reactor
module U32 = FStar.UInt32

#set-options "--fuel 2 --ifuel 1 --split_queries always --z3rlimit 350"

noextract noeq type saved_connection (aes:bool) = {
  time: nat;
  state: s:Reactor.state{Poll.parked s};
  observed: Reactor.observations time state;
  history: Reactor.poll_history observed;
  stage: Epoch.epoch;
  reports: Epoch.poll_reports aes history stage;
  view: v:Poll.boundary_view{Poll.boundary_agrees observed v};
}

noextract type live_connections (aes:bool) (next:pos) =
  slots:(nat -> GTot (option (saved_connection aes))){
    forall id. Some? (slots id) ==> 0 < id /\ id < next}

noextract let empty_table (aes:bool) : live_connections aes 1 = fun _ -> None

noextract let publish_reserved_connection (aes:bool) (#next:pos{next < 18446744073709551615})
    (connections:live_connections aes next) (accepted:option (saved_connection aes))
  : GTot (updated:live_connections aes (next + 1){
      updated next == accepted /\ (forall id. id <> next ==> updated id == connections id)}) =
  fun id -> if id = next then accepted else connections id

noextract let selected_entry_matches (aes:bool) (at:nat) (raw:U32.t)
    (old next:option (saved_connection aes)) (outcome:option Reactor.dispatch_outcome) : prop =
  match old, outcome with
  | None, None -> next == None
  | Some before, Some result ->
      before.time <= at /\
      Reactor.matches_readiness before.view.connection.registered (Events.epoll_readiness raw) result /\
      (match next with
       | None -> Reactor.retained_interest before.view.connection.registered result == None
       | Some after ->
           Reactor.retained_interest before.view.connection.registered result ==
             Some after.view.connection.registered /\
           (exists (read:option Poll.wake_read) (origin:Process.observed_poll_extension
              aes before.history before.reports at (Events.epoll_readiness raw) read
              after.history after.stage after.reports).
             Poll.wake_read_matches before.observed before.view at (Events.epoll_readiness raw) read))
  | _, _ -> False

(* The table drops a removed socket, while the proof retains the poll result
   that removed it. Missing and stale IDs have no poll result. *)
noextract noeq type selected_poll (aes:bool) (at:nat) (raw:U32.t)
    : option (saved_connection aes) -> option Reactor.dispatch_outcome -> Type u#1 =
  | Missing : selected_poll aes at raw None None
  | Selected :
      before:saved_connection aes{before.time <= at} -> outcome:Reactor.dispatch_outcome ->
      read:option Poll.wake_read{
        Poll.wake_read_matches before.observed before.view at (Events.epoll_readiness raw) read} ->
      completed:Process.observed_poll_result aes before.history before.reports at before.view (Events.epoll_readiness raw) read{
        let (| _, _, _, dispatch, _ |) = completed in outcome == dispatch} ->
      selected_poll aes at raw (Some before) (Some outcome)

noextract let retained_after_poll (aes:bool) (at:nat) (raw:U32.t)
    (#old:option (saved_connection aes)) (#outcome:option Reactor.dispatch_outcome)
    (selected:selected_poll aes at raw old outcome) : GTot (option (saved_connection aes)) =
  match selected with
  | Missing -> None
  | Selected _ _ _ completed ->
      let (| time, state, observed, _, (| history, stage, reports, _, retained |) |) = completed in
      (match retained with
       | None -> None
       | Some view -> Some {time; state; observed; history; stage; reports; view})

noextract let apply_selected_poll (aes:bool) (#next:pos)
    (id at:nat) (raw:U32.t)
    (connections:live_connections aes next)
    (#outcome:option Reactor.dispatch_outcome)
    (selected:selected_poll aes at raw (connections id) outcome)
  : GTot (updated:live_connections aes next{
      selected_entry_matches aes at raw (connections id) (updated id) outcome /\
      (forall other. other <> id ==> updated other == connections other) /\
        updated id == retained_after_poll aes at raw selected}) =
  match selected with
  | Missing -> connections
  | Selected before dispatch read completed ->
      let (| later, after, observed, _, (| history, stage, reports, origin, retained |) |) = completed in
      let replacement : slot:option (saved_connection aes){
          selected_entry_matches aes at raw (Some before) slot (Some dispatch)} =
        match retained with
        | None -> None
        | Some view ->
            let saved = {time = later; state = after; observed; history; stage; reports; view} in
            let witnessed (r:option Poll.wake_read)
              (_:Process.observed_poll_extension aes before.history before.reports
                at (Events.epoll_readiness raw) r saved.history saved.stage saved.reports) =
              Poll.wake_read_matches before.observed before.view at (Events.epoll_readiness raw) r in
            FStar.Classical.exists_intro (witnessed read) origin;
            FStar.Classical.exists_intro
              (fun r -> exists (proof:Process.observed_poll_extension
                aes before.history before.reports at (Events.epoll_readiness raw) r
                saved.history saved.stage saved.reports). witnessed r proof) read;
            Some saved in
      fun other -> if other = id then replacement else connections other
