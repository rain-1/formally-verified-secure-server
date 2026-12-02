module Tls.ServerLoop

module Events = Tls.ConnectionLifetime
module Epoch = Tls.ConnectionEpoch
module Hs = Tls.HandshakeDriver
module List = FStar.List.Tot
module Poll = Tls.ReactorPoll
module Reactor = Tls.Reactor
module Schedule = Tls.SecuritySchedule
module Seq = FStar.Seq
module State = Tls.State
module Table = Tls.PollTable
module U8 = FStar.UInt8
module U32 = FStar.UInt32
module U64 = FStar.UInt64
module U128 = FStar.UInt128
open Tls.PollTable
open Tls.ReactorPoll
open Tls.SecuritySchedule
open Tls.SecurityTrace

#set-options "--fuel 2 --ifuel 1 --split_queries always --z3rlimit 300"

noextract type present_ids (aes:bool) (#next:pos) (table:Table.live_connections aes next) =
  ids:list pos{List.no_repeats_p ids /\ List.length ids <= 4096 /\
    (forall (id:pos). List.memP id ids <==> Some? (table id))}

noextract noeq type loop_state (aes:bool) = {
  next: id:pos{id <= 18446744073709551615};
  allocated: list nat;
  reservations: Events.connection_ids next allocated;
  table: Table.live_connections aes next;
  present: present_ids aes table;
  slots: Events.connection_slots (List.length present);
  log: recorded:Schedule.schedule aes{
    Schedule.tracks_live_connections aes table recorded /\
    (forall (id:pos). next <= id ==> None? (recorded.histories id))};
}

noextract let start (aes:bool) : loop_state aes =
  List.no_repeats_p_nil #pos;
  {next = 1; allocated = []; reservations = Events.FirstConnectionId;
   table = Table.empty_table aes; present = []; slots = Events.EmptyTable;
   log = Schedule.empty_schedule aes}

private let rec omit (id:pos) (ids:list pos{List.no_repeats_p ids})
  : Tot (rest:list pos{List.no_repeats_p rest /\
      List.length rest + (if List.mem id ids then 1 else 0) == List.length ids /\
      (forall other. List.memP other rest <==> other <> id /\ List.memP other ids)}) =
  match ids with
  | [] -> []
  | first :: tail ->
      if first = id then tail else (
        let kept = omit id tail in
        List.no_repeats_p_cons first kept;
        first :: kept)

private noextract let update_presence (aes:bool) (id:pos) (before:loop_state aes)
    (table:Table.live_connections aes before.next{
      (Some? (table id) ==> Some? (before.table id)) /\
      (forall other. other <> id ==> table other == before.table other)})
    (recorded:Schedule.schedule aes{
      Schedule.tracks_live_connections aes table recorded /\
      (None? (before.table id) ==> recorded.histories id == before.log.histories id) /\
      (forall (other:pos). other <> id ==> recorded.histories other == before.log.histories other)})
  : GTot (updated:loop_state aes{updated.next == before.next /\ updated.table == table /\ updated.log == recorded /\
      List.length updated.present + (if Some? (before.table id) && None? (table id) then 1 else 0) ==
        List.length before.present}) =
  let present = if Some? (before.table id) && None? (table id) then omit id before.present else before.present in
  let slots : Events.connection_slots (List.length present) =
    if Some? (before.table id) && None? (table id) then Events.RemoveConnection before.slots else before.slots in
  {next = before.next; allocated = before.allocated; reservations = before.reservations; table; present; slots; log = recorded}

type dispatch_report = {
  id: U64.t;
  mask: U32.t;
  live_before: nat;
  live_after: nat;
  outcome: option Reactor.dispatch_outcome;
  retained: option Events.socket_interest;
}

noextract let dispatch_agrees (aes:bool) (before:loop_state aes) (id:pos) (mask:U32.t)
    (report:dispatch_report) : GTot bool =
  U64.v report.id = id && U32.v report.mask = U32.v mask && report.live_before = List.length before.present &&
  (match before.table id, report.outcome with
   | None, None -> None? report.retained && report.live_after = report.live_before
   | Some saved, Some outcome ->
       report.retained = Reactor.retained_interest saved.view.connection.registered outcome &&
       report.live_after + (if None? report.retained then 1 else 0) = report.live_before
   | _, _ -> false)

noextract type observed_dispatch (aes:bool) (before:loop_state aes) (id:pos) (mask:U32.t) =
  (report:dispatch_report{dispatch_agrees aes before id mask report} & at:nat &
    Table.selected_poll aes at mask (before.table id) report.outcome)

noextract let check_dispatch_report (aes:bool) (before:loop_state aes) (id:pos) (mask:U32.t)
    (report:dispatch_report) (at:nat) (#outcome:option Reactor.dispatch_outcome)
    (selected:Table.selected_poll aes at mask (before.table id) outcome)
  : GTot (checked:option (observed_dispatch aes before id mask){
      (Some? checked <==> dispatch_agrees aes before id mask report /\ report.outcome == outcome) /\
      (match checked with
       | None -> True
       | Some (| actual, checked_at, evidence |) ->
           actual == report /\ checked_at == at /\ evidence == selected)}) =
  if dispatch_agrees aes before id mask report && report.outcome = outcome then Some (| report, at, selected |)
  else None

private noextract let installed_watch (aes:bool) (entry:option (Table.saved_connection aes))
  : GTot (option Events.socket_interest) =
  match entry with
  | None -> None
  | Some saved -> Some saved.view.connection.registered

(* Install the exact poll certificate that was reported for this token. The
   selected certificate remains in the security log after a removal. *)
noextract let apply_dispatch_report (aes:bool) (id:pos) (mask:U32.t)
    (before:loop_state aes) (observed:observed_dispatch aes before id mask)
  : GTot (after:loop_state aes{
      let (| report, at, selected |) = observed in
      after.next == before.next /\ List.length after.present == report.live_after /\
      installed_watch aes (after.table id) == report.retained /\
      after.table id == Table.retained_after_poll aes at mask selected /\
      Schedule.poll_checkpoint aes id at mask selected (after.log.histories id) /\
      (None? report.outcome ==> after == before) /\
      (forall (other:pos). other <> id ==> after.table other == before.table other /\
        after.log.histories other == before.log.histories other)}) =
  let (| report, at, selected |) = observed in
  match selected with
  | Table.Missing -> before
  | Table.Selected _ _ _ _ ->
      let (| remaining, _, recorded |) =
        Schedule.install_and_record_poll aes id at mask before.table before.log selected in
      update_presence aes id before remaining recorded

noextract let reserve_failed_registration (aes:bool)
    (before:loop_state aes{List.length before.present < 4096 /\ before.next < 18446744073709551615})
  : GTot (after:loop_state aes{after.next == before.next + 1 /\ after.log == before.log /\
      after.present == before.present /\
      (forall id. after.table id == before.table id)}) =
  let next = before.next + 1 in
  let table = Table.publish_reserved_connection aes before.table None in
  {next; allocated = before.next :: before.allocated; reservations = Events.ReserveId before.reservations next;
   table; present = before.present; slots = before.slots; log = before.log}

noextract type initialized_socket (aes:bool) =
  (at:nat & native:State.state_bytes{native == State.initial_state (if aes then 1uy else 0uy)} &
   view:Poll.boundary_view{
     view.connection == {Poll.initial_view aes with native_phase = U8.v (Seq.index native (U32.v State.o_phase))} /\
     view.last_activity == at /\ not view.lingering})

noextract let admit_registered (aes:bool)
    (before:loop_state aes{List.length before.present < 4096 /\ before.next < 18446744073709551615})
    (initialized:initialized_socket aes)
  : GTot (after:loop_state aes{after.next == before.next + 1 /\ Some? (after.table before.next) /\
      after.present == before.next :: before.present /\
      after.log.events == List.append before.log.events [ReceiveGateOpened (ServerRun before.next)] /\
      (let (| at, native, view |) = initialized in
       match after.table before.next with
       | Some saved -> saved.time == at /\ saved.view == view /\ saved.stage == Epoch.Initial native
       | None -> False) /\
      (forall other. other <> before.next ==> after.table other == before.table other)}) =
  let (| at, native, observed |) = initialized in
  let (| slots, reservations, saved, recorded |) =
    Schedule.append_admission before.slots before.reservations at aes before.log native observed in
  let table = Table.publish_reserved_connection aes before.table (Some saved) in
  List.no_repeats_p_cons before.next before.present;
  {next = before.next + 1; allocated = before.next :: before.allocated; reservations;
   table; present = before.next :: before.present; slots; log = recorded}

noextract let kept_at (#aes:bool) (at:nat) (stop:bool) (saved:option (Table.saved_connection aes)) : Tot bool =
  match saved with
  | None -> false
  | Some connection -> Poll.lifetime_position connection.state at stop <> Hs.Removed

private noextract let record_expiry (aes:bool) (id:pos) (at:nat) (stop:bool)
    (before:loop_state aes{match before.table id with | None -> True | Some saved -> saved.time <= at})
  : GTot (after:loop_state aes{after.next == before.next /\
      (Some? (after.table id) <==> kept_at at stop (before.table id)) /\
      (match before.table id with
       | None -> True
       | Some saved -> stop ==> Schedule.shutdown_checkpoint aes id saved at (after.log.histories id)) /\
      (forall (other:pos). other <> id ==> after.table other == before.table other /\
        after.log.histories other == before.log.histories other)}) =
  match before.table id with
  | None -> before
  | Some saved ->
      let (| retained, _, recorded |) = Schedule.append_lifetime_event aes id before.log saved at stop in
      let remaining : Table.live_connections aes before.next =
        fun other -> if other = id then retained else before.table other in
      update_presence aes id before remaining recorded

private noextract let rec record_expiries (aes:bool) (at:nat) (stop:bool) (before:loop_state aes)
    (order:list pos{List.no_repeats_p order /\
      (forall (id:pos). List.memP id order ==>
        (match before.table id with | None -> True | Some saved -> saved.time <= at))})
  : GTot (after:loop_state aes{after.next == before.next /\
      (forall (id:pos). List.memP id order ==> (Some? (after.table id) <==> kept_at at stop (before.table id))) /\
      (forall (id:pos). stop /\ List.memP id order ==>
        (match before.table id with
         | None -> True
         | Some saved -> Schedule.shutdown_checkpoint aes id saved at (after.log.histories id))) /\
      (forall (id:pos). ~(List.memP id order) ==> after.table id == before.table id /\
        after.log.histories id == before.log.histories id)})
    (decreases order) =
  match order with
  | [] -> before
  | id :: rest ->
      let middle = record_expiry aes id at stop before in
      record_expiries aes at stop middle rest

(* HashMap traversal can visit the live sockets in any order. All entries
   are visited once at the same time sample, and expired sockets retain
   their final security histories without retaining a live socket. *)
noextract let lifetime_order_agrees (aes:bool) (before:loop_state aes) (at:nat) (ids:list pos) : prop =
    List.no_repeats_p ids /\
    (forall (id:pos). List.memP id ids <==> Some? (before.table id)) /\
    (forall (id:pos). match before.table id with | None -> True | Some saved -> saved.time <= at)

noextract type lifetime_order (aes:bool) (before:loop_state aes) (at:nat) =
  ids:list pos{lifetime_order_agrees aes before at ids}

private let covers_live_order (aes:bool) (before:loop_state aes) (at:nat{
      forall (id:pos). match before.table id with | None -> True | Some saved -> saved.time <= at})
    (ids:list pos{List.no_repeats_p ids /\
      (forall (id:pos). List.memP id ids <==> List.memP id before.present)})
  : Lemma (lifetime_order_agrees aes before at ids) =
  let agrees (id:pos) : Lemma (List.memP id ids <==> Some? (before.table id)) =
    assert (List.memP id ids <==> List.memP id before.present);
    assert (List.memP id before.present <==> Some? (before.table id)) in
  introduce forall (id:pos). List.memP id ids <==> Some? (before.table id) with agrees id

noextract let finish_lifetimes (aes:bool) (at:nat) (stop:bool) (before:loop_state aes)
    (order:lifetime_order aes before at)
  : GTot (after:loop_state aes{after.next == before.next /\
      (forall (id:pos). Some? (after.table id) <==> kept_at at stop (before.table id)) /\
      (forall (id:pos). stop ==>
        (match before.table id with
         | None -> True
         | Some saved -> Schedule.shutdown_checkpoint aes id saved at (after.log.histories id))) /\
      (stop ==> after.present == [])}) =
  let after = record_expiries aes at stop before order in
  (if stop then
     match after.present with
     | [] -> ()
     | id :: _ ->
         assert (List.memP id after.present);
         assert (Some? (after.table id));
         assert False);
  after

type idle_observation = {
  id: token:U64.t{U64.v token > 0};
  sampled_at: U128.t;
  last_activity: U128.t;
  lingering: bool;
  retained: bool;
}

type idle_callback = {
  token: U64.t;
  sample_time: U128.t;
  activity_time: U128.t;
  in_linger: bool;
  kept: bool;
}

let idle_id (report:idle_observation) : Tot pos = U64.v report.id

let callback_of_idle (report:idle_observation) : Tot idle_callback =
  {token = report.id; sample_time = report.sampled_at; activity_time = report.last_activity;
   in_linger = report.lingering; kept = report.retained}

noextract let idle_agrees (aes:bool) (before:loop_state aes) (at:nat) (report:idle_observation) : prop =
  U128.v report.sampled_at == at /\
  (match before.table (idle_id report) with
   | None -> False
   | Some saved ->
       U128.v report.last_activity == saved.view.last_activity /\ report.lingering == saved.view.lingering /\
       (report.retained <==> Events.retained_at_sweep (if report.lingering then Events.Lingering else Events.Active)
         (U128.v report.last_activity) at))

noextract type idle_reports (aes:bool) (before:loop_state aes) (at:nat) =
  reports:list idle_observation{
    lifetime_order_agrees aes before at (List.map idle_id reports) /\
    (forall report. List.memP report reports ==> idle_agrees aes before at report)}

private noextract let idle_from_callback (aes:bool) (before:loop_state aes) (at:nat) (raw:idle_callback)
  : GTot (option (report:idle_observation{idle_agrees aes before at report /\ callback_of_idle report == raw})) =
  let id = U64.v raw.token in
  if id = 0 || U128.v raw.sample_time <> at then None
  else
    match before.table id with
    | None -> None
    | Some saved ->
        let phase = if raw.in_linger then Events.Lingering else Events.Active in
        if U128.v raw.activity_time = saved.view.last_activity && raw.in_linger = saved.view.lingering &&
           raw.kept = (at <= U128.v raw.activity_time + Events.idle_timeout phase) then
          Some {id = raw.token; sampled_at = raw.sample_time; last_activity = raw.activity_time;
            lingering = raw.in_linger; retained = raw.kept}
        else None

(* Consume one still-expected token for each validated callback, preserving
   the observed traversal order in the result. *)
private noextract let rec check_idle_pass (aes:bool) (before:loop_state aes) (at:nat)
    (expected:list pos{List.no_repeats_p expected}) (raw:list idle_callback)
  : GTot (option (reports:list idle_observation{
      List.map callback_of_idle reports == raw /\
      List.no_repeats_p (List.map idle_id reports) /\
      (forall (id:pos). List.memP id (List.map idle_id reports) <==> List.memP id expected) /\
      (forall report. List.memP report reports ==> idle_agrees aes before at report)}))
    (decreases raw) =
  match raw with
  | [] ->
      if Nil? expected then (List.no_repeats_p_nil #pos; Some []) else None
  | first :: rest ->
      match idle_from_callback aes before at first with
      | None -> None
      | Some report ->
          let id = idle_id report in
          if List.mem id expected then (
            List.mem_memP id expected;
            let remaining = omit id expected in
            match check_idle_pass aes before at remaining rest with
            | None -> None
            | Some reports ->
                List.no_repeats_p_cons id (List.map idle_id reports);
                Some (report :: reports)
          ) else None

noextract let check_idle_callbacks (aes:bool) (before:loop_state aes) (at:nat{
      forall (id:pos). match before.table id with | None -> True | Some saved -> saved.time <= at})
    (raw:list idle_callback)
  : GTot (option (reports:idle_reports aes before at{List.map callback_of_idle reports == raw})) =
  match check_idle_pass aes before at before.present raw with
  | None -> None
  | Some reports ->
      covers_live_order aes before at (List.map idle_id reports);
      Some reports

private let idle_agrees_with_lifetime (aes:bool) (before:loop_state aes) (at:nat)
    (report:idle_observation{idle_agrees aes before at report})
  : Lemma (report.retained <==> kept_at at false (before.table (idle_id report))) =
  let Some saved = before.table (idle_id report) in
  assert (Poll.boundary_agrees saved.observed saved.view)

(* Report order comes from retain's traversal. The saved clock and linger
   state determine the same decision in the implementation and the model. *)
noextract let finish_idle (aes:bool) (at:nat) (before:loop_state aes)
    (reports:idle_reports aes before at)
  : GTot (after:loop_state aes{after.next == before.next /\
      (forall (report:idle_observation). List.memP report reports ==>
        (Some? (after.table (idle_id report)) <==> report.retained))}) =
  let after = finish_lifetimes aes at false before (List.map idle_id reports) in
  let agrees (report:idle_observation) :
    Lemma (requires List.memP report reports)
      (ensures Some? (after.table (idle_id report)) <==> report.retained) =
    idle_agrees_with_lifetime aes before at report in
  introduce forall (report:idle_observation). List.memP report reports ==>
    (Some? (after.table (idle_id report)) <==> report.retained)
  with introduce List.memP report reports ==> (Some? (after.table (idle_id report)) <==> report.retained)
    with _proof. agrees report;
  after

(* Apply one complete observation pass. The installed table reflects the
   decision on each original callback, including those that expired. *)
noextract let apply_idle_callbacks (aes:bool) (before:loop_state aes) (at:nat{
      forall (id:pos). match before.table id with | None -> True | Some saved -> saved.time <= at})
    (raw:list idle_callback)
  : GTot (result:option (after:loop_state aes{after.next == before.next /\
      (forall callback. List.memP callback raw ==>
        (Some? (after.table (U64.v callback.token)) <==> callback.kept))}){
      Some? result <==> Some? (check_idle_callbacks aes before at raw)}) =
  match check_idle_callbacks aes before at raw with
  | None -> None
  | Some reports ->
      let after = finish_idle aes at before reports in
      let agrees (callback:idle_callback) : Lemma (requires List.memP callback raw)
          (ensures Some? (after.table (U64.v callback.token)) <==> callback.kept) =
        List.memP_map_elim callback_of_idle callback reports;
        FStar.Classical.exists_elim (Some? (after.table (U64.v callback.token)) <==> callback.kept)
          #idle_observation #(fun report -> List.memP report reports /\ callback_of_idle report == callback)
          () (fun report -> assert (Some? (after.table (idle_id report)) <==> report.retained)) in
      introduce forall (callback:idle_callback). List.memP callback raw ==>
        (Some? (after.table (U64.v callback.token)) <==> callback.kept)
      with introduce List.memP callback raw ==> (Some? (after.table (U64.v callback.token)) <==> callback.kept)
        with _proof. agrees callback;
      Some after

type shutdown_callback = {
  shutdown_token: U64.t;
  shutdown_time: U128.t;
}

let shutdown_id (row:shutdown_callback) : Tot nat = U64.v row.shutdown_token

private let natural_id (id:pos) : Tot nat = id

private noextract let rec check_shutdown_pass (at:nat)
    (expected:list pos{List.no_repeats_p expected}) (raw:list shutdown_callback)
  : GTot (option (ids:list pos{List.no_repeats_p ids /\
      (forall (id:pos). List.memP id ids <==> List.memP id expected) /\
      List.map natural_id ids == List.map shutdown_id raw /\
      (forall row. List.memP row raw ==> U128.v row.shutdown_time == at)}))
    (decreases raw) =
  match raw with
  | [] -> if Nil? expected then (List.no_repeats_p_nil #pos; Some []) else None
  | row :: rest ->
      let id = shutdown_id row in
      if id = 0 || U128.v row.shutdown_time <> at then None
      else if List.mem id expected then (
        List.mem_memP id expected;
        match check_shutdown_pass at (omit id expected) rest with
        | None -> None
        | Some ids ->
            List.no_repeats_p_cons id ids;
            Some (id :: ids)
      ) else None

noextract let check_shutdown_callbacks (aes:bool) (before:loop_state aes) (at:nat{
      forall (id:pos). match before.table id with | None -> True | Some saved -> saved.time <= at})
    (raw:list shutdown_callback)
  : GTot (option (order:lifetime_order aes before at{
      List.map natural_id order == List.map shutdown_id raw /\
      (forall row. List.memP row raw ==> U128.v row.shutdown_time == at)})) =
  match check_shutdown_pass at before.present raw with
  | None -> None
  | Some ids ->
      covers_live_order aes before at ids;
      Some ids

noextract let apply_shutdown_callbacks (aes:bool) (before:loop_state aes) (at:nat{
      forall (id:pos). match before.table id with | None -> True | Some saved -> saved.time <= at})
    (raw:list shutdown_callback)
  : GTot (result:option (after:loop_state aes{after.present == [] /\ after.next == before.next /\
      (forall (id:pos). match before.table id with
       | None -> True
       | Some saved -> Schedule.shutdown_checkpoint aes id saved at (after.log.histories id))}){
      Some? result <==> Some? (check_shutdown_callbacks aes before at raw)}) =
  match check_shutdown_callbacks aes before at raw with
  | None -> None
  | Some order -> Some (finish_lifetimes aes at true before order)
