module Tls.ConnectionLifetime

module L = FStar.List.Tot
module S = FStar.Seq
module U32 = FStar.UInt32

type connection_phase =
  | Active
  | Lingering

let idle_timeout (phase:connection_phase) : Tot nat =
  match phase with
  | Active -> 15000000000
  | Lingering -> 2000000000

noextract let retained_at_sweep (phase:connection_phase) (anchor swept:nat) : prop =
  swept <= anchor + idle_timeout phase

(* Times are monotonic nanoseconds. This model starts at the call that
   enters linger. Reading and discarding input does not extend its lifetime. *)
noextract
type linger_history (started:nat) : nat -> nat -> Type0 =
  | BeginLinger : linger_history started started started
  | LingerWake :
      #now:nat -> #anchor:nat -> prior:linger_history started now anchor ->
      later:nat{now <= later} -> linger_history started later anchor

let rec linger_keeps_its_deadline (started:nat) (#now #anchor:nat)
    (history:linger_history started now anchor)
  : Lemma (ensures anchor == started /\ started <= now) (decreases history) =
  match history with
  | BeginLinger -> ()
  | LingerWake prior _ -> linger_keeps_its_deadline started prior

(* The sweep interval in the driver does not by itself bound scheduling
   delay. The caller supplies a bound on the age of the latest sweep. *)
let retained_connection_age (phase:connection_phase) (anchor swept now sweep_gap:nat)
  : Lemma
      (requires swept <= now /\ now <= swept + sweep_gap /\ retained_at_sweep phase anchor swept)
      (ensures now <= anchor + idle_timeout phase + sweep_gap) =
  ()

let lingering_reap_bound (started swept sweep_gap:nat) (#now #anchor:nat)
    (history:linger_history started now anchor)
  : Lemma
      (requires swept <= now /\ now <= swept + sweep_gap /\ retained_at_sweep Lingering anchor swept)
      (ensures now <= started + 2000000000 + sweep_gap) =
  linger_keeps_its_deadline started history;
  retained_connection_age Lingering anchor swept now sweep_gap

noextract
type sweep_history : nat -> nat -> Type0 =
  | SweepStart : at:nat -> sweep_history at at
  | CheckForExpiry :
      #sampled:nat -> #swept:nat -> prior:sweep_history sampled swept ->
      later:nat{sampled <= later} ->
      sweep_history later (if swept + 1000000000 <= later then later else swept)

let rec sweep_follows_periodic_check (#sampled #swept:nat) (history:sweep_history sampled swept)
  : Lemma (ensures swept <= sampled /\ sampled < swept + 1000000000) (decreases history) =
  match history with
  | SweepStart _ -> ()
  | CheckForExpiry prior _ -> sweep_follows_periodic_check prior

let scheduled_reap_bound (phase:connection_phase) (anchor now iteration_gap:nat)
    (#sampled #swept:nat) (schedule:sweep_history sampled swept)
  : Lemma
      (requires sampled <= now /\ now <= sampled + iteration_gap /\
        retained_at_sweep phase anchor swept)
      (ensures now <= anchor + idle_timeout phase + 1000000000 + iteration_gap) =
  sweep_follows_periodic_check schedule;
  retained_connection_age phase anchor swept now (1000000000 + iteration_gap)

let scheduled_linger_reap_bound (started iteration_gap:nat) (#now #anchor #sampled #swept:nat)
    (history:linger_history started now anchor) (schedule:sweep_history sampled swept)
  : Lemma
      (requires sampled <= now /\ now <= sampled + iteration_gap /\
        retained_at_sweep Lingering anchor swept)
      (ensures now <= started + 3000000000 + iteration_gap) =
  linger_keeps_its_deadline started history;
  scheduled_reap_bound Lingering anchor now iteration_gap schedule

(* The real allocator starts at 1, reserving 0 for listener readiness.
   Unsuccessful admissions can skip an ID, but never make it reusable. *)
noextract
type connection_ids : nat -> list nat -> Type0 =
  | FirstConnectionId : connection_ids 1 []
  | ReserveId :
      #next:nat -> #ids:list nat -> prior:connection_ids next ids ->
      next_after:nat{next_after == next + 1 /\ next_after <= 18446744073709551615} ->
      connection_ids next_after (next :: ids)

let rec connection_ids_are_fresh (#next:nat) (#ids:list nat) (history:connection_ids next ids)
  : Lemma
      (ensures 0 < next /\ L.no_repeats_p ids /\
        (forall id. L.memP id ids ==> 0 < id /\ id < next))
      (decreases history) =
  match history with
  | FirstConnectionId -> L.no_repeats_p_nil #nat
  | ReserveId #before #prior_ids prior _ ->
      connection_ids_are_fresh prior;
      L.no_repeats_p_cons before prior_ids

noextract
type connection_slots : nat -> Type0 =
  | EmptyTable : connection_slots 0
  | AcceptConnection :
      #live:nat{live < 4096} -> prior:connection_slots live -> connection_slots (live + 1)
  | RemoveConnection :
      #live:pos -> prior:connection_slots live -> connection_slots (live - 1)
  | LeaveTableUnchanged :
      #live:nat -> prior:connection_slots live -> connection_slots live

let rec connection_table_stays_bounded (#live:nat) (history:connection_slots live)
  : Lemma (ensures live <= 4096) (decreases history) =
  match history with
  | EmptyTable -> ()
  | AcceptConnection _ -> ()
  | RemoveConnection prior -> connection_table_stays_bounded prior
  | LeaveTableUnchanged prior -> connection_table_stays_bounded prior

type socket_interest =
  | WatchRead
  | WatchWrite

type socket_readiness = {
  readable: bool;
  writable: bool;
  hung_up: bool;
}

type event_decision =
  | Remove
  | Ignore
  | Drive of (read_first:bool)

noextract let decide_event (registered:socket_interest) (event:socket_readiness) : Tot event_decision =
  if event.hung_up then Remove
  else match registered with
  | WatchRead -> if event.readable then Drive true else Ignore
  | WatchWrite -> if event.writable then Drive false else Ignore

(* Linux epoll uses IN and RDHUP for read readiness, OUT for write readiness,
   and ERR or HUP for removal. The Rust decoder is checked at these bit positions. *)
private let epoll_flag (mask:U32.t) (place:pos) : Tot bool =
  U32.v mask / place % 2 = 1

let epoll_watch_mask (watch:socket_interest) : Tot U32.t =
  match watch with
  | WatchRead -> 0x2001ul
  | WatchWrite -> 0x0004ul

noextract let epoll_readiness (mask:U32.t) : Tot socket_readiness = {
  readable = epoll_flag mask 1 || epoll_flag mask 8192;
  writable = epoll_flag mask 4;
  hung_up = epoll_flag mask 8 || epoll_flag mask 16;
}

let epoll_decision_matches_the_registered_watch (watch:socket_interest) (mask:U32.t)
  : Lemma (
      (let decision = decide_event watch (epoll_readiness mask) in
       let fatal = epoll_flag mask 8 || epoll_flag mask 16 in
       (decision == Remove <==> fatal) /\
       (decision == Drive true <==> not fatal /\ watch == WatchRead /\
         (epoll_flag mask 1 || epoll_flag mask 8192)) /\
       (decision == Drive false <==> not fatal /\ watch == WatchWrite /\ epoll_flag mask 4))) =
  match watch with | WatchRead -> () | WatchWrite -> ()

let epoll_watch_mask_enables_its_own_wake (watch:socket_interest)
  : Lemma (decide_event watch (epoll_readiness (epoll_watch_mask watch)) ==
      Drive (WatchRead? watch)) =
  match watch with | WatchRead -> () | WatchWrite -> ()

noextract let checked_epoll_batch (#a:Type0) (events:S.seq a{S.length events == 128}) (count:nat)
  : Tot (result:option (S.seq a){
      match result with
      | None -> count > 128
      | Some ready -> count <= 128 /\ S.length ready == count /\ ready == S.slice events 0 count}) =
  if count > 128 then None else Some (S.slice events 0 count)

let write_interest_never_requests_a_read (event:socket_readiness)
  : Lemma
      (ensures
        decide_event WatchWrite event <> Drive true /\
        (decide_event WatchWrite event == Remove <==> event.hung_up) /\
        (decide_event WatchWrite event == Drive false <==> event.writable /\ not event.hung_up)) =
  ()

private let rec first_relevant_event (registered:socket_interest) (events:list socket_readiness)
  : Tot event_decision (decreases events) =
  match events with
  | [] -> Ignore
  | event :: remaining ->
      match decide_event registered event with
      | Ignore -> first_relevant_event registered remaining
      | decision -> decision

(* A matching readiness event may be preceded by any finite number of
   notifications that are irrelevant to the current watch. *)
noextract
type watch_resume (registered:socket_interest) : list socket_readiness -> Type0 =
  | ResumeDriver :
      event:socket_readiness{decide_event registered event == Drive (WatchRead? registered)} ->
      watch_resume registered [event]
  | IgnoreWhileWaiting :
      #later:list socket_readiness ->
      event:socket_readiness{decide_event registered event == Ignore} ->
      watch_resume registered later -> watch_resume registered (event :: later)

noextract let watch_resumption (registered:socket_interest) =
  (events:list socket_readiness & watch_resume registered events)

let rec a_resumption_uses_the_registered_interest
    (#registered:socket_interest) (#events:list socket_readiness)
    (resume:watch_resume registered events)
  : Lemma (ensures first_relevant_event registered events == Drive (WatchRead? registered))
      (decreases resume) =
  match resume with
  | ResumeDriver _ -> ()
  | IgnoreWhileWaiting _ rest -> a_resumption_uses_the_registered_interest rest
