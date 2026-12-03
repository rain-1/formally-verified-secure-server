module Tls.PollTranscript

module Driver = Tls.DriverProgress
module Operation = Tls.ActionEpoch
module Epoch = Tls.ConnectionEpoch
module Events = Tls.ConnectionLifetime
module Hs = Tls.HandshakeDriver
module Http = Tls.HttpTrace
module List = FStar.List.Tot
module Poll = Tls.ReactorPoll
module PollEpoch = Tls.PollEpoch
module Reactor = Tls.Reactor
module Seq = FStar.Seq
module Snapshot = Tls.ReactorSnapshot
module Table = Tls.PollTable
module U8 = FStar.UInt8
module U32 = FStar.UInt32
module U128 = FStar.UInt128
open Tls.PollTable
open Tls.PollEpoch
open Tls.ReactorPoll
open Tls.ActionEpoch

#set-options "--fuel 2 --ifuel 1 --split_queries always --z3rlimit 325"

type tls_view_callback = {
  phase: nat;
  aes_capable: bool;
  negotiated_suite: option U8.t;
  receiving: bool;
  watch: Events.socket_interest;
  activity: U128.t;
  in_linger: bool;
  wire_span: option (Seq.seq U8.t);
  request_span: option (Seq.seq U8.t);
  transmit: Seq.seq U8.t;
  close_queued: bool;
  parsing: bool;
  cursor: nat;
  selected_reply: option Operation.reply_selection;
  response_spans: option (Seq.seq U8.t & Seq.seq U8.t);
}

private let reply_matches_view (raw:tls_view_callback) (reply:option Snapshot.reply_view) : prop =
  match raw.selected_reply, raw.response_spans, reply with
  | None, None, None -> True
  | Some selected, Some (header, body), Some view -> Operation.selected_reply_matches selected header body view
  | _, _, _ -> False

let view_matches_callback (raw:tls_view_callback) (view:Poll.boundary_view) : prop =
  let tls = view.connection in
  view.last_activity == U128.v raw.activity /\ view.lingering == raw.in_linger /\
  tls.native_phase == raw.phase /\ tls.aes_enabled == raw.aes_capable /\
  tls.suite == raw.negotiated_suite /\ tls.gate_open == raw.receiving /\ tls.registered == raw.watch /\
  raw.wire_span == Some tls.wire /\ raw.request_span == Some tls.request /\ tls.queued == raw.transmit /\
  tls.closing == raw.close_queued /\ tls.parse_pending == raw.parsing /\ tls.sent == raw.cursor /\
  reply_matches_view raw tls.reply

let view_from_callback (raw:tls_view_callback)
  : Tot (decoded:option Poll.boundary_view{
      match decoded with | None -> True | Some view -> view_matches_callback raw view}) =
  match raw.wire_span, raw.request_span with
  | Some wire, Some request ->
      let reply : option (value:option Snapshot.reply_view{reply_matches_view raw value}) =
        match raw.selected_reply, raw.response_spans with
        | None, None -> Some None
        | Some selected, Some (header, body) ->
            (match Operation.reply_from_slices selected header body with
             | Some view -> Some (Some view)
             | None -> None)
        | _, _ -> None in
      (match reply with
       | None -> None
       | Some response ->
           let valid_cursor = match response with
             | None -> raw.cursor = 0
             | Some view -> raw.cursor <= Snapshot.response_length view in
           if valid_cursor then
             Some {Poll.connection =
               {Snapshot.native_phase = raw.phase; Snapshot.aes_enabled = raw.aes_capable;
                Snapshot.suite = raw.negotiated_suite; Snapshot.gate_open = raw.receiving;
                Snapshot.registered = raw.watch; Snapshot.wire = wire; Snapshot.request = request;
                Snapshot.queued = raw.transmit; Snapshot.closing = raw.close_queued;
                Snapshot.parse_pending = raw.parsing; Snapshot.reply = response; Snapshot.sent = raw.cursor};
               Poll.last_activity = U128.v raw.activity; Poll.lingering = raw.in_linger}
           else None)
  | _, _ -> None

(* A removed socket omits its view. A present view must be well formed and
   captured outside the driver, where no per-wake parse flag is active. *)
let boundary_from_callback (raw:option tls_view_callback)
  : Tot (decoded:option (option Poll.boundary_view){
      match decoded with
      | None -> True
      | Some None -> raw == None
      | Some (Some view) ->
          (match raw with
           | None -> False
           | Some sample -> view_matches_callback sample view /\ not view.connection.parse_pending)}) =
  match raw with
  | None -> Some None
  | Some sample ->
      (match view_from_callback sample with
       | Some view -> if view.connection.parse_pending then None else Some (Some view)
       | None -> None)

type guard_callback = {
  tls: tls_view_callback;
  measured_counters: Driver.drive_state;
  has_tls: bool;
  has_reply: bool;
  selected_action: Driver.drive_action;
}

type guard_sample = {
  snapshot: Snapshot.iteration;
  counters: Driver.drive_state;
  tls_enabled: bool;
  reply_active: bool;
  action: Driver.drive_action;
}

let guard_from_callback (raw:guard_callback)
  : Tot (decoded:option guard_sample{
    match decoded with
    | None -> True
    | Some guard ->
      guard.counters == raw.measured_counters /\ guard.tls_enabled == raw.has_tls /\
      guard.reply_active == raw.has_reply /\ guard.action == raw.selected_action /\
      guard.counters == Snapshot.capture guard.snapshot /\ guard.tls_enabled /\
      guard.reply_active == Some? guard.snapshot.reply /\
      guard.action == Driver.next_action guard.counters guard.tls_enabled guard.reply_active /\
      (match view_from_callback raw.tls with
       | Some view -> guard.snapshot == view.connection /\ not view.lingering
       | None -> False)}) =
  match view_from_callback raw.tls with
  | None -> None
  | Some view ->
      let live = view.connection in
      if raw.has_tls && not view.lingering &&
         raw.measured_counters = Snapshot.capture live && raw.has_reply = Some? live.reply &&
         raw.selected_action = Driver.next_action raw.measured_counters raw.has_tls raw.has_reply then
        Some {snapshot = live; counters = raw.measured_counters; tls_enabled = raw.has_tls;
          reply_active = raw.has_reply; action = raw.selected_action}
      else None

type action_report = {
  guard: guard_callback;
  operation: Operation.callback_report;
}

noextract let guard_agrees (#at:nat) (#before:Reactor.state)
    (prior:Reactor.observations at before) (guard:guard_sample) : prop =
  Reactor.driving before /\ Snapshot.agrees prior guard.snapshot /\
  guard.counters == Snapshot.capture guard.snapshot /\ guard.tls_enabled /\
  guard.reply_active == Some? guard.snapshot.reply /\
  guard.action == Driver.next_action guard.counters guard.tls_enabled guard.reply_active

private noextract let observed_guard_agrees (#at:nat) (#before:Reactor.state)
    (prior:Reactor.observations at before) (raw:guard_callback) (guard:guard_sample) : prop =
  guard_from_callback raw == Some guard /\ guard_agrees prior guard /\
  U128.v raw.tls.activity == (Reactor.socket before).last_activity /\ not raw.tls.in_linger

private noextract let terminal_boundary (#at:nat) (#after:Reactor.state)
    (seen:Reactor.observations at after) (expected:Snapshot.iteration)
    (retained:option Poll.boundary_view) : prop =
  match retained with
  | None -> (Reactor.socket after).position == Hs.Removed
  | Some view -> Poll.boundary_agrees seen view /\ view.connection == {expected with parse_pending = false}

(* Each node consumes its own admitted action and carries the resulting
   reactor and native state into the remainder of the finite transcript. *)
noextract noeq type wake_transcript (aes:bool) (site:Http.http_site) (#at:nat) (#before:Reactor.state)
    (prior:Reactor.observations at before) (expected:Snapshot.iteration) (stage:Epoch.epoch)
    (completed:Reactor.dispatch_outcome)
    : list action_report -> option Poll.boundary_view -> Type u#1 =
  | Finished :
      stopped:unit{not (Reactor.driving before)} ->
      retained:option Poll.boundary_view{terminal_boundary prior expected retained} ->
      wake_transcript aes site prior expected stage completed [] retained
  | Action :
      raw_guard:guard_callback ->
      guard:guard_sample{observed_guard_agrees prior raw_guard guard /\ guard.snapshot == expected} ->
      measured:Operation.operation_sample #at before guard.snapshot completed{
        Operation.operation_uses_http_site site measured} ->
      decoded:Operation.operation_step prior{
        decoded == Operation.decode_operation before prior guard.snapshot measured /\
        not (Reactor.readiness decoded.transition) /\
        Reactor.transition_action decoded.transition == Some guard.action /\ guard.action == Reactor.action before /\
        (Reactor.driving decoded.destination ==>
          Driver.precedes (Reactor.socket before).drive (Reactor.socket decoded.destination).drive)} ->
      checked:Operation.certified_operation aes prior stage decoded{
        Operation.certificate_matches_callback aes (Operation.callback_of_sample measured) checked} ->
      #reports:list action_report -> #retained:option Poll.boundary_view ->
      remaining:wake_transcript aes site (Reactor.advance prior decoded.observed_at decoded.transition)
        decoded.following checked.result_epoch completed reports retained ->
      wake_transcript aes site prior expected stage completed
        ({guard = raw_guard; operation = Operation.callback_of_sample measured} :: reports) retained

(* The sampled Rust guard must select the same transition as the certificate. *)
noextract let record_action (aes:bool) (#site:Http.http_site) (#start:nat) (#before:Reactor.state)
    (prior:Reactor.observations start before) (raw_guard:guard_callback)
    (guard:guard_sample{observed_guard_agrees prior raw_guard guard})
    (#completed:Reactor.dispatch_outcome)
    (measured:Operation.operation_sample #start before guard.snapshot completed{
      Operation.operation_uses_http_site site measured})
    (decoded:Operation.operation_step prior{
      decoded == Operation.decode_operation before prior guard.snapshot measured})
    (stage:Epoch.epoch) (checked:Operation.certified_operation aes prior stage decoded{
      Operation.certificate_matches_callback aes (Operation.callback_of_sample measured) checked})
    (#reports:list action_report) (#retained:option Poll.boundary_view)
    (rest:wake_transcript aes site (Reactor.advance prior decoded.observed_at decoded.transition)
      decoded.following checked.result_epoch completed reports retained)
  : GTot (wake_transcript aes site prior guard.snapshot stage completed
      ({guard = raw_guard; operation = Operation.callback_of_sample measured} :: reports) retained) =
  Snapshot.capture_agrees prior guard.snapshot;
  Reactor.driving_uses_selected_action decoded.transition;
  (if Reactor.driving decoded.destination then Reactor.continuing_step_decreases prior decoded.observed_at decoded.transition);
  Action raw_guard guard measured decoded checked rest

private noextract let check_observed_guard (#at:nat) (#before:Reactor.state{Reactor.driving before})
    (prior:Reactor.observations at before) (expected:Snapshot.iteration{Snapshot.agrees prior expected})
    (raw:guard_callback)
  : GTot (option (guard:guard_sample{observed_guard_agrees prior raw guard /\ guard.snapshot == expected})) =
  match guard_from_callback raw with
  | Some guard ->
      if guard.snapshot = expected && U128.v raw.tls.activity = (Reactor.socket before).last_activity &&
         not raw.tls.in_linger then Some guard
      else None
  | None -> None

private noextract let check_terminal_boundary (#at:nat) (#after:Reactor.state)
    (seen:Reactor.observations at after)
    (expected:Snapshot.iteration{Poll.parked after ==> Snapshot.agrees seen expected})
    (retained:option Poll.boundary_view)
  : GTot (matched:bool{matched ==> terminal_boundary seen expected retained}) =
  match retained with
  | None -> (Reactor.socket after).position = Hs.Removed
  | Some view ->
      if Poll.parked after then
        view = Poll.capture_boundary seen expected && view.connection = {expected with parse_pending = false}
      else false

(* Consume exactly one guard and operation per driving step. The step's
   certificate establishes the invariant for checking the next callback. *)
noextract let rec build_wake_transcript (aes:bool) (#site:Http.http_site) (#at:nat) (#before:Reactor.state)
    (prior:Reactor.observations at before)
    (expected:Snapshot.iteration{(Reactor.driving before || Poll.parked before) ==> Snapshot.agrees prior expected})
    (stage:Epoch.epoch) (current:Epoch.invariant aes prior stage)
    (completed:Reactor.dispatch_outcome) (reports:list action_report)
    (retained:option Poll.boundary_view) (position:nat)
    (observe_native:(nat -> GTot (Operation.observe_native_action aes)))
    (observe_http:(nat -> GTot (http:Operation.observe_http_call{http.site == site})))
  : GTot (option (wake_transcript aes site prior expected stage completed reports retained))
    (decreases reports) =
  match reports with
  | [] ->
      if not (Reactor.driving before) && check_terminal_boundary prior expected retained then
        Some (Finished () retained)
      else None
  | head :: tail ->
      if Reactor.driving before then
        match check_observed_guard prior expected head.guard with
        | None -> None
        | Some guard ->
            (match Operation.check_operation_callback #at before guard.snapshot completed head.operation
                     (observe_http position) with
             | None -> None
             | Some measured ->
                 let decoded = Operation.decode_operation before prior guard.snapshot measured in
                 let evidence : option (Operation.operation_native_report aes prior stage decoded) =
                   if Operation.needs_native_report decoded then
                     (match observe_native position prior guard.snapshot completed measured decoded stage current with
                      | None -> None
                      | Some proved -> Some (Some proved))
                   else Some None in
                 (match evidence with
                  | None -> None
                  | Some native ->
                      let checked = Operation.certify_operation aes prior stage current decoded native in
                      if Operation.check_callback_certificate aes head.operation checked then
                        let next = Reactor.advance prior decoded.observed_at decoded.transition in
                        let invariant = Epoch.check_step aes prior decoded.observed_at decoded.transition current
                          checked.step_certificate in
                        (match build_wake_transcript aes #site next decoded.following checked.result_epoch invariant
                                 completed tail retained (position + 2) observe_native observe_http with
                         | None -> None
                         | Some rest -> Some (record_action aes prior head.guard guard #completed measured
                             decoded stage checked rest))
                      else None))
      else None

private let sampled_view (sample:action_report) : Tot (option Snapshot.iteration) =
  match guard_from_callback sample.guard with
  | None -> None
  | Some guard -> Some guard.snapshot

private let recorded_view (view:Snapshot.iteration) : Tot (option Snapshot.iteration) = Some view

noextract let rec replay_wake (aes:bool) (#site:Http.http_site) (#start:nat) (#before:Reactor.state)
    (#prior:Reactor.observations start before) (#expected:Snapshot.iteration) (#stage:Epoch.epoch)
    (#completed:Reactor.dispatch_outcome)
    (#reports:list action_report) (#retained:option Poll.boundary_view)
    (trace:wake_transcript aes site prior expected stage completed reports retained)
  : GTot (completed:PollEpoch.certified_wake aes prior stage{
      PollEpoch.completion_agrees aes completed retained /\
      (let (| observed, _, _ |) = completed in
       let (| _, _, _, _, (| actual_views, _ |) |) = observed in
       List.map recorded_view actual_views == List.map sampled_view reports)})
    (decreases trace) =
  match trace with
  | Finished stopped retained ->
      let final_view = match retained with
        | None -> Poll.initial_view aes
        | Some view -> view.connection in
      let stop : Reactor.wake_steps prior start before prior = Reactor.Parked stopped in
      let observed : Poll.observed_wake prior = (| start, before, prior, stop, (| [], final_view |) |) in
      (| observed, stage, Epoch.Parked #aes #start #before #prior stopped stage |)
  | Action _ guard _ decoded checked remaining ->
      let at = decoded.observed_at in
      let next = decoded.destination in
      let step = decoded.transition in
      let middle = checked.result_epoch in
      let (| suffix, final, native |) = replay_wake aes remaining in
      let (| later, after, final_seen, tail, (| remaining_views, final_view |) |) = suffix in
      let whole : Poll.observed_wake prior =
        (| later, after, final_seen, Reactor.Continue at next step tail, (| guard.snapshot :: remaining_views, final_view |) |) in
      (| whole, final, Epoch.Continue #aes #start #before #prior at next step #stage #middle checked.step_certificate
        #later #after #final_seen tail #final native |)

type read_target =
  | Wire
  | Request
  | Linger

type read_callback = {
  target_buffer: read_target;
  buffer_capacity: nat;
  filled_prefix: option (Seq.seq U8.t);
  read_transfer: Reactor.observed_transfer;
  read_activity: U128.t;
}

(* Only an active wire transfer updates the activity clock. A bypass or
   a read that preserves activity uses the saved poll time. *)
private let opening_time (previous:nat) (view:Poll.boundary_view) (sample:option read_callback) : Tot nat =
  match sample with
  | None -> previous
  | Some read ->
      if not view.lingering && Reactor.TransferBytes? read.read_transfer then U128.v read.read_activity else previous

noextract noeq type checked_opening_read (aes:bool) (saved:Table.saved_connection aes) (mask:U32.t) = {
  read_time: at:nat{saved.time <= at};
  read: report:option Poll.wake_read{
    Poll.wake_read_matches saved.observed saved.view read_time (Events.epoll_readiness mask) report};
}

noextract let read_matches_callback (sample:option read_callback) (decoded:option Poll.wake_read) : prop =
  match sample, decoded with
  | None, None -> True
  | Some callback, Some read ->
      let {Poll.target = target; capacity; pending; transfer; last_activity} = read in
      (match callback.target_buffer with
       | Wire -> target == Poll.WireRead
       | Linger -> target == Poll.LingerRead
       | Request -> False) /\
      callback.buffer_capacity == capacity /\ callback.filled_prefix == Some pending /\
      callback.read_transfer == transfer /\ U128.v callback.read_activity == last_activity
  | _, _ -> False

(* A missing callback is distinct from a present callback with a skipped
   read. Check the full filled prefix as well as the newly received slice. *)
noextract let read_from_callback (aes:bool) (saved:Table.saved_connection aes) (mask:U32.t)
    (sample:option read_callback)
  : GTot (decoded:option (checked_opening_read aes saved mask){
      match decoded with
      | None -> True
      | Some result -> result.read_time == opening_time saved.time saved.view sample /\
          read_matches_callback sample result.read}) =
  let view = saved.view in
  let decision = Events.decide_event view.connection.registered (Events.epoll_readiness mask) in
  match sample with
  | None ->
      if decision = Events.Remove || decision = Events.Ignore then
        Some {read_time = saved.time; read = None}
      else None
  | Some callback ->
      match callback.filled_prefix with
      | None -> None
      | Some pending ->
          let at = opening_time saved.time view sample in
          let capacity = if view.lingering then 1024 else 16700 in
          let target = if view.lingering then Linger else Wire in
          let old = if view.lingering then Seq.empty else view.connection.wire in
          let filled = Seq.append old (Reactor.transfer_bytes callback.read_transfer) in
          let changed = not view.lingering && Reactor.TransferBytes? callback.read_transfer in
          if saved.time <= at && decision = Events.Drive (not (Reactor.TransferSkipped? callback.read_transfer)) &&
             callback.buffer_capacity = capacity && callback.target_buffer = target &&
             Seq.length pending <= capacity &&
             (not (Reactor.TransferRetry? callback.read_transfer) || Seq.length old < capacity) &&
             U128.v callback.read_activity = (if changed then at else view.last_activity) &&
             Seq.eq pending filled then (
            Seq.lemma_eq_elim pending filled;
            let read : Poll.wake_read =
              {Poll.target = if view.lingering then Poll.LingerRead else Poll.WireRead;
               Poll.capacity = callback.buffer_capacity; Poll.pending = pending; Poll.transfer = callback.read_transfer;
               Poll.last_activity = U128.v callback.read_activity} in
            Some {read_time = at; read = Some read}
          ) else None

noextract let start_transcript (aes:bool) (saved:Table.saved_connection aes)
    (at:nat{saved.time <= at}) (mask:U32.t)
    (read:option Poll.wake_read{
      Poll.wake_read_matches saved.observed saved.view at (Events.epoll_readiness mask) read}) =
  let current = Epoch.check_poll_history aes saved.history saved.reports in
  PollEpoch.begin_observed_poll aes saved.observed at saved.view (Events.epoll_readiness mask) read saved.stage current

(* The completed certificate comes from the opening transfer and the finite
   transcript for this particular saved slot, including its retained view. *)
noextract let finish_transcript (aes:bool) (#site:Http.http_site) (saved:Table.saved_connection aes)
    (at:nat{saved.time <= at}) (mask:U32.t)
    (read:option Poll.wake_read{
      Poll.wake_read_matches saved.observed saved.view at (Events.epoll_readiness mask) read})
    (opening:PollEpoch.observed_poll_start aes saved.observed at saved.view (Events.epoll_readiness mask) read saved.stage{
      opening == start_transcript aes saved at mask read})
    (#completed:Reactor.dispatch_outcome) (#reports:list action_report) (#retained:option Poll.boundary_view)
    (trace:wake_transcript aes site (Reactor.advance saved.observed at opening.first)
      opening.starting_view saved.stage completed reports retained)
  : GTot (outcome:Reactor.dispatch_outcome &
      selected:Table.selected_poll aes at mask (Some saved) (Some outcome){
        match Table.retained_after_poll aes at mask selected, retained with
        | None, None -> True
        | Some installed, Some view -> installed.view == view
        | _, _ -> False}) =
  let completed = PollEpoch.finish_started_poll aes saved.history saved.reports at saved.view
    (Events.epoll_readiness mask) read opening (replay_wake aes trace) retained in
  let (| _, _, _, outcome, _ |) = completed in
  (| outcome, Table.Selected saved outcome read completed |)
