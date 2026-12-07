module Tls.ServerBatch

module Events = Tls.ConnectionLifetime
module Epoch = Tls.ConnectionEpoch
module Http = Tls.HttpTrace
module Operation = Tls.ActionEpoch
module List = FStar.List.Tot
module Loop = Tls.ServerLoop
module Abi = Tls.ReceiveAbi
module Native = Tls.NativeReceive
module Poll = Tls.ReactorPoll
module PollEpoch = Tls.PollEpoch
module Reactor = Tls.Reactor
module Security = Tls.SecurityTrace
module Seq = FStar.Seq
module Snapshot = Tls.ReactorSnapshot
module State = Tls.State
module Table = Tls.PollTable
module Transcript = Tls.PollTranscript
module U8 = FStar.UInt8
module U32 = FStar.UInt32
module U64 = FStar.UInt64
module U128 = FStar.UInt128
open Tls.ServerLoop
open Tls.PollTable
open Tls.PollEpoch
open Tls.PollTranscript

#set-options "--fuel 2 --ifuel 1 --split_queries always --z3rlimit 250"

type raw_event = {token: U64.t; mask: U32.t}

type poll_target =
  | Listener
  | Connection : id:pos -> mask:U32.t -> poll_target

let target (notice:raw_event) : Tot poll_target =
  let id = U64.v notice.token in
  if id = 0 then Listener else Connection id notice.mask

(* The native initializer supplies the initial state bytes. The admission
   callback supplies the public socket view and the time it was created. *)
noextract let initialized_from_callback (aes:bool)
    (native:State.state_bytes{native == State.initial_state (if aes then 1uy else 0uy)})
    (raw:Transcript.tls_view_callback)
  : GTot (decoded:option (Loop.initialized_socket aes){
      match decoded with
      | None -> True
      | Some (| at, state, view |) ->
          at == U128.v raw.activity /\ state == native /\ Transcript.view_matches_callback raw view}) =
  match Transcript.boundary_from_callback (Some raw) with
  | Some (Some view) ->
      let expected = {Poll.initial_view aes with Snapshot.native_phase = U8.v (Seq.index native (U32.v State.o_phase))} in
      if view.connection = expected && not view.lingering then
        Some (| view.last_activity, native, view |)
      else None
  | _ -> None

noextract noeq type admission_change (aes:bool) =
  | QueueDrained
  | TransientAcceptError
  | FatalAcceptError
  | AtCapacity
  | IdsExhausted
  | RegistrationFailed : U64.t -> admission_change aes
  | Registered :
      id:U64.t -> raw:Transcript.tls_view_callback ->
      installed:Loop.initialized_socket aes{
        let (| _, native, _ |) = installed in initialized_from_callback aes native raw == Some installed} ->
      admission_change aes

noeq type admission_observation (change_type:Type0) = {
  live_before: nat;
  live_after: nat;
  next_before: U64.t;
  next_after: U64.t;
  change: change_type;
}

type admission_callback_change =
  | ObservedQueueDrained
  | ObservedTransientError
  | ObservedFatalError
  | ObservedAtCapacity
  | ObservedIdsExhausted
  | ObservedRegistrationFailure of U64.t
  | ObservedRegistration : id:U64.t -> view:Transcript.tls_view_callback -> admission_callback_change

type admission_callback = admission_observation admission_callback_change

noextract type admission_report (aes:bool) = admission_observation (admission_change aes)

noextract let callback_of_admission_change (aes:bool) (change:admission_change aes)
  : Tot admission_callback_change =
  match change with
  | QueueDrained -> ObservedQueueDrained
  | TransientAcceptError -> ObservedTransientError
  | FatalAcceptError -> ObservedFatalError
  | AtCapacity -> ObservedAtCapacity
  | IdsExhausted -> ObservedIdsExhausted
  | RegistrationFailed id -> ObservedRegistrationFailure id
  | Registered id raw _ -> ObservedRegistration id raw

noextract let callback_of_admission (aes:bool) (report:admission_report aes) : Tot admission_callback =
  {live_before = report.live_before; live_after = report.live_after;
   next_before = report.next_before; next_after = report.next_after;
   change = callback_of_admission_change aes report.change}

noextract let admission_agrees (aes:bool) (before:Loop.loop_state aes) (report:admission_report aes) : GTot bool =
  let live = report.live_before in
  let next = U64.v report.next_before in
  let live_after = report.live_after in
  let next_after = U64.v report.next_after in
  let unchanged = live_after = live && next_after = next in
  live = List.length before.present && next = before.next &&
  (match report.change with
   | QueueDrained | TransientAcceptError | FatalAcceptError -> unchanged
   | AtCapacity -> live = 4096 && unchanged
   | IdsExhausted -> live < 4096 && next = 18446744073709551615 && unchanged
   | RegistrationFailed id ->
       live < 4096 && next < 18446744073709551615 && U64.v id = next &&
       live_after = live && next_after = next + 1
   | Registered id _ _ ->
       live < 4096 && next < 18446744073709551615 && U64.v id = next &&
       live_after = live + 1 && next_after = next + 1)

private noextract let admission_change_from_callback (aes:bool) (raw:admission_callback_change)
  : GTot (option (decoded:admission_change aes{callback_of_admission_change aes decoded == raw})) =
  match raw with
  | ObservedQueueDrained -> Some QueueDrained
  | ObservedTransientError -> Some TransientAcceptError
  | ObservedFatalError -> Some FatalAcceptError
  | ObservedAtCapacity -> Some AtCapacity
  | ObservedIdsExhausted -> Some IdsExhausted
  | ObservedRegistrationFailure id -> Some (RegistrationFailed id)
  | ObservedRegistration id view ->
      let native = State.initial_state (if aes then 1uy else 0uy) in
      (match initialized_from_callback aes native view with
       | None -> None
       | Some installed -> Some (Registered id view installed))

noextract let check_admission_callback (aes:bool) (before:Loop.loop_state aes) (raw:admission_callback)
  : GTot (option (report:admission_report aes{
      admission_agrees aes before report /\ callback_of_admission aes report == raw})) =
  match admission_change_from_callback aes raw.change with
  | None -> None
  | Some change ->
      let report : admission_report aes =
        {live_before = raw.live_before; live_after = raw.live_after;
         next_before = raw.next_before; next_after = raw.next_after; change} in
      if admission_agrees aes before report then Some report else None

noextract type observe_listener_callbacks (aes:bool) =
  before:Loop.loop_state aes -> GTot (list admission_callback)

type listener_control =
  | ContinueAccept
  | StopAccept
  | AbortListener

noextract let control_of_admission (aes:bool) (change:admission_change aes) : Tot listener_control =
  match change with
  | QueueDrained | TransientAcceptError -> StopAccept
  | FatalAcceptError | IdsExhausted | RegistrationFailed _ -> AbortListener
  | AtCapacity | Registered _ _ _ -> ContinueAccept

(* One report uses the actual token allocator and the before and after table
   sizes. A successful report also carries the installed TLS boundary. *)
noextract let apply_admission_report (aes:bool) (before:Loop.loop_state aes)
    (report:admission_report aes{admission_agrees aes before report})
  : GTot (control:listener_control{control == control_of_admission aes report.change} & after:Loop.loop_state aes{
      after.next == U64.v report.next_after /\ List.length after.present == report.live_after /\
      (StopAccept? control ==> after == before) /\
      (match report.change with
       | Registered id raw (| at, native, view |) ->
           after.log.events == List.append before.log.events [Security.ReceiveGateOpened (Security.ServerRun (U64.v id))] /\
           (match after.table (U64.v id) with
            | Some saved -> saved.time == at /\ saved.time == U128.v raw.activity /\
                saved.view == view /\ Transcript.view_matches_callback raw saved.view /\
                saved.stage == Epoch.Initial native
            | None -> False)
       | RegistrationFailed id ->
           after.table (U64.v id) == None /\ after.present == before.present /\ after.log == before.log
       | _ -> after == before)}) =
  match report.change with
  | QueueDrained | TransientAcceptError -> (| StopAccept, before |)
  | FatalAcceptError | IdsExhausted -> (| AbortListener, before |)
  | AtCapacity -> (| ContinueAccept, before |)
  | RegistrationFailed id ->
      assert (U64.v id == before.next);
      assert (before.table before.next == None);
      (| AbortListener, Loop.reserve_failed_registration aes before |)
  | Registered id _ initialized ->
      assert (U64.v id == before.next);
      (| ContinueAccept, Loop.admit_registered aes before initialized |)

(* One listener notification tries up to 128 accepts. A registration error
   spends its reserved ID and aborts the batch. A full table discards the
   accepted socket and continues the accept loop. *)
private noextract let rec process_listener (aes:bool) (attempts:nat)
    (before:Loop.loop_state aes) (callbacks:list admission_callback)
  : GTot (accepted:bool & after:Loop.loop_state aes{
      if attempts = 0 then after == before /\ (accepted <==> Nil? callbacks)
      else match callbacks with
           | [] -> not accepted /\ after == before
           | first :: rest ->
               (match check_admission_callback aes before first with
                | None -> not accepted /\ after == before
                | Some report ->
                    (match control_of_admission aes report.change with
                     | StopAccept -> (accepted <==> Nil? rest) /\ after == before
                     | AbortListener -> not accepted
                     | ContinueAccept -> True))})
    (decreases attempts) =
  if attempts = 0 then (| Nil? callbacks, before |)
  else
    let remaining : (count:nat{count < attempts}) = attempts - 1 in
    match callbacks with
    | [] -> (| false, before |)
    | raw :: rest ->
        (match check_admission_callback aes before raw with
         | None -> (| false, before |)
         | Some report ->
             let (| control, after |) = apply_admission_report aes before report in
             match control with
             | StopAccept -> (| Nil? rest, after |)
             | AbortListener -> (| false, after |)
             | ContinueAccept ->
                 let (| accepted, final |) = process_listener aes remaining after rest in
                 (| accepted, final |))

type wake_callback (payload:Type0) = {
  token: U64.t;
  raw_mask: U32.t;
  observation: payload;
}

type begin_callback = {
  ready: Events.socket_readiness;
  initial: option Transcript.tls_view_callback;
}

type complete_callback = {
  outcome: Reactor.dispatch_outcome;
  retained_view: option Transcript.tls_view_callback;
}

type wake_report =
  | BeginReport of begin_callback
  | ReadReport of Transcript.read_callback
  | GuardReport of Transcript.guard_callback
  | OperationReport of Operation.callback_report
  | CompleteReport of complete_callback

type dispatch_callback =
  | WakeCallback of (wake_callback wake_report)
  | TableCallback of Loop.dispatch_report

private let wake_callback_at (token:U64.t) (mask:U32.t) (observation:wake_report) : Tot dispatch_callback =
  WakeCallback {token; raw_mask = mask; observation}

private let rec body_callbacks (token:U64.t) (mask:U32.t) (reports:list Transcript.action_report)
    (tail:list dispatch_callback) : Tot (list dispatch_callback) (decreases reports) =
  match reports with
  | [] -> tail
  | {Transcript.guard = guard; Transcript.operation = operation} :: rest ->
      wake_callback_at token mask (GuardReport guard) ::
      wake_callback_at token mask (OperationReport operation) ::
      body_callbacks token mask rest tail

private let read_callback_prefix (reading:option (wake_callback Transcript.read_callback))
    (body:list dispatch_callback) : Tot (list dispatch_callback) =
  match reading with
  | None -> body
  | Some read -> wake_callback_at read.token read.raw_mask (ReadReport read.observation) :: body

(* The live dispatcher emits a single ordered stream. Every guard is
   immediately followed by its operation, with the same token and mask. *)
let live_callback_stream (beginning:wake_callback begin_callback)
    (reading:option (wake_callback Transcript.read_callback)) (reports:list Transcript.action_report)
    (completed:wake_callback complete_callback) (table:Loop.dispatch_report) : Tot (list dispatch_callback) =
  let tail = [wake_callback_at completed.token completed.raw_mask (CompleteReport completed.observation); TableCallback table] in
  let body = body_callbacks beginning.token beginning.raw_mask reports tail in
  wake_callback_at beginning.token beginning.raw_mask (BeginReport beginning.observation) ::
  read_callback_prefix reading body

private let first_operation_position (beginning:nat) (has_read:bool) : Tot nat =
  beginning + (if has_read then 3 else 2)

private let rec operation_in_body (token:U64.t) (mask:U32.t) (reports:list Transcript.action_report)
    (tail:list dispatch_callback) (index:nat)
  : Lemma (ensures (
      match List.nth reports index with
      | None -> True
      | Some row ->
          List.nth (body_callbacks token mask reports tail) (index + index) ==
            Some (wake_callback_at token mask (GuardReport row.guard)) /\
          List.nth (body_callbacks token mask reports tail) (index + index + 1) ==
            Some (wake_callback_at token mask (OperationReport row.operation))))
    (decreases reports) =
  match reports with
  | [] -> ()
  | _ :: rest -> if index > 0 then operation_in_body token mask rest tail (index - 1)

let operation_in_callback_stream (beginning:wake_callback begin_callback)
    (reading:option (wake_callback Transcript.read_callback)) (reports:list Transcript.action_report)
    (completed:wake_callback complete_callback) (table:Loop.dispatch_report) (index:nat)
  : Lemma (match List.nth reports index with
      | None -> True
      | Some row ->
          List.nth (live_callback_stream beginning reading reports completed table)
            (first_operation_position 0 (Some? reading) + index + index - 1) ==
          Some (wake_callback_at beginning.token beginning.raw_mask (GuardReport row.guard)) /\
          List.nth (live_callback_stream beginning reading reports completed table)
            (first_operation_position 0 (Some? reading) + index + index) ==
          Some (wake_callback_at beginning.token beginning.raw_mask (OperationReport row.operation))) =
  operation_in_body beginning.token beginning.raw_mask reports
    [wake_callback_at completed.token completed.raw_mask (CompleteReport completed.observation); TableCallback table] index;
  match reading with | None -> () | Some _ -> ()

let names_notification (#payload:Type0) (id:pos) (mask:U32.t) (sample:wake_callback payload)
  : Tot bool =
  U64.v sample.token = id && U32.v sample.raw_mask = U32.v mask

private let read_for_notification (id:pos) (mask:U32.t)
    (sample:option (wake_callback Transcript.read_callback)) : Tot bool =
  match sample with | None -> true | Some tagged -> names_notification id mask tagged

private let read_payload (sample:option (wake_callback Transcript.read_callback))
  : Tot (option Transcript.read_callback) =
  match sample with | None -> None | Some tagged -> Some tagged.observation

type live_dispatch_reports = {
  beginning: wake_callback begin_callback;
  opening_read: option (wake_callback Transcript.read_callback);
  actions: list Transcript.action_report;
  completed: wake_callback complete_callback;
  table: Loop.dispatch_report;
}

private let tagged_as (#a #b:Type0) (tag:wake_callback a) (payload:b) : Tot (wake_callback b) =
  {token = tag.token; raw_mask = tag.raw_mask; observation = payload}

private let has_wake_tag (token:U64.t) (mask:U32.t) (sample:wake_callback wake_report) : Tot bool =
  sample.token = token && sample.raw_mask = mask

private type dispatch_tail = {
  remaining_actions: list Transcript.action_report;
  final_report: wake_callback complete_callback;
  table_report: Loop.dispatch_report;
}

private let rec parse_callback_body (token:U64.t) (mask:U32.t) (stream:list dispatch_callback)
  : Tot (decoded:option dispatch_tail{
      match decoded with
      | None -> True
      | Some tail ->
          let completed = tail.final_report in
          let table = tail.table_report in
          completed.token == token /\ completed.raw_mask == mask /\ table.id == token /\ table.mask == mask /\
          stream == body_callbacks token mask tail.remaining_actions
            [wake_callback_at completed.token completed.raw_mask (CompleteReport completed.observation); TableCallback table]})
    (decreases stream) =
  match stream with
  | [WakeCallback end_report; TableCallback table] ->
      (match end_report.observation with
       | CompleteReport completed ->
           if has_wake_tag token mask end_report && table.id = token && table.mask = mask then
             Some {remaining_actions = []; final_report = tagged_as end_report completed; table_report = table}
           else None
       | _ -> None)
  | WakeCallback guard :: WakeCallback operation :: rest ->
      (match guard.observation, operation.observation with
       | GuardReport guard_sample, OperationReport operation_sample ->
           if has_wake_tag token mask guard && has_wake_tag token mask operation then
             (match parse_callback_body token mask rest with
              | None -> None
              | Some tail ->
                  let action = {Transcript.guard = guard_sample; Transcript.operation = operation_sample} in
                  Some {tail with remaining_actions = action :: tail.remaining_actions})
           else None
       | _, _ -> None)
  | _ -> None

(* Decode only complete live dispatches. Every accepted field comes from the
   stream, including both reports in each guard/operation pair. *)
let parse_live_callback_stream (id:pos) (mask:U32.t) (stream:list dispatch_callback)
  : Tot (decoded:option live_dispatch_reports{
      match decoded with
      | None -> True
      | Some reports ->
          stream == live_callback_stream reports.beginning reports.opening_read reports.actions reports.completed reports.table /\
          names_notification id mask reports.beginning /\ names_notification id mask reports.completed /\
          read_for_notification id mask reports.opening_read /\
          reports.table.id == reports.beginning.token /\ reports.table.mask == reports.beginning.raw_mask}) =
  match stream with
  | WakeCallback first :: rest ->
      (match first.observation with
       | BeginReport beginning ->
           if not (names_notification id mask first) then None
           else
             let (| reading, body |) :
               (reading:option (wake_callback Transcript.read_callback) &
                body:list dispatch_callback{rest == read_callback_prefix reading body}) =
               match rest with
               | WakeCallback candidate :: body ->
                   (match candidate.observation with
                    | ReadReport read -> (| Some (tagged_as candidate read), body |)
                    | _ -> (| None, rest |))
               | _ -> (| None, rest |) in
             if not (read_for_notification id mask reading) then None
             else
               (match parse_callback_body first.token first.raw_mask body with
                | None -> None
                | Some tail ->
                    Some {beginning = tagged_as first beginning; opening_read = reading; actions = tail.remaining_actions;
                      completed = tail.final_report; table = tail.table_report})
       | _ -> None)
  | _ -> None

private let rec callback_body_round_trip (token:U64.t) (mask:U32.t)
    (actions:list Transcript.action_report)
    (completed:wake_callback complete_callback{completed.token == token /\ completed.raw_mask == mask})
    (table:Loop.dispatch_report{table.id == token /\ table.mask == mask})
  : Lemma
      (ensures
        parse_callback_body token mask (body_callbacks token mask actions
          [wake_callback_at token mask (CompleteReport completed.observation); TableCallback table]) ==
        Some {remaining_actions = actions; final_report = completed; table_report = table})
      (decreases actions) =
  match actions with
  | [] -> ()
  | _ :: rest -> callback_body_round_trip token mask rest completed table

let live_callback_stream_round_trip (id:pos) (mask:U32.t)
    (reports:live_dispatch_reports{
      names_notification id mask reports.beginning /\ read_for_notification id mask reports.opening_read /\
      reports.completed.token == reports.beginning.token /\ reports.completed.raw_mask == reports.beginning.raw_mask /\
      reports.table.id == reports.beginning.token /\ reports.table.mask == reports.beginning.raw_mask})
  : Lemma (ensures (
      let stream = live_callback_stream reports.beginning reports.opening_read reports.actions reports.completed reports.table in
      parse_live_callback_stream id mask stream == Some reports)) =
  callback_body_round_trip reports.beginning.token reports.beginning.raw_mask reports.actions reports.completed reports.table;
  match reports.opening_read, reports.actions with
  | None, [] | None, _ :: _ | Some _, _ -> ()

noextract let check_opening_read (aes:bool) (id:pos) (mask:U32.t) (saved:Table.saved_connection aes)
    (sample:option (wake_callback Transcript.read_callback))
  : GTot (decoded:option (Transcript.checked_opening_read aes saved mask){
      match decoded with
      | None -> True
      | Some reading -> read_for_notification id mask sample /\
          Transcript.read_matches_callback (read_payload sample) reading.read}) =
  if read_for_notification id mask sample then Transcript.read_from_callback aes saved mask (read_payload sample)
  else None

noextract noeq type checked_dispatch_start (aes:bool) (id:pos) (mask:U32.t)
    (saved:Table.saved_connection aes) (reports:live_dispatch_reports) = {
  retained: view:option Poll.boundary_view{
    Transcript.boundary_from_callback reports.completed.observation.retained_view == Some view};
  reading: read:Transcript.checked_opening_read aes saved mask{
    check_opening_read aes id mask saved reports.opening_read == Some read};
  opening: opened:PollEpoch.observed_poll_start aes saved.observed reading.read_time saved.view
    (Events.epoll_readiness mask) reading.read saved.stage{
    opened == Transcript.start_transcript aes saved reading.read_time mask reading.read};
}

noextract let check_dispatch_start (aes:bool) (id:pos) (mask:U32.t)
    (saved:Table.saved_connection aes) (reports:live_dispatch_reports)
  : GTot (decoded:option (checked_dispatch_start aes id mask saved reports){
      Some? decoded ==>
        reports.beginning.observation.ready == Events.epoll_readiness mask /\
        Transcript.boundary_from_callback reports.beginning.observation.initial == Some (Some saved.view)}) =
  if reports.beginning.observation.ready = Events.epoll_readiness mask &&
     Transcript.boundary_from_callback reports.beginning.observation.initial = Some (Some saved.view) then
    match check_opening_read aes id mask saved reports.opening_read,
          Transcript.boundary_from_callback reports.completed.observation.retained_view with
    | Some reading, Some retained ->
        let opening = Transcript.start_transcript aes saved reading.read_time mask reading.read in
        Some {retained; reading; opening}
    | _, _ -> None
  else None

(* A stale token produces only the final table observation. *)
noextract let check_stale_dispatch_stream (aes:bool) (before:Loop.loop_state aes) (id:pos) (mask:U32.t)
    (stream:list dispatch_callback)
  : GTot (checked:option (Loop.observed_dispatch aes before id mask){
      match checked with
      | None -> True
      | Some (| report, _, _ |) ->
          before.table id == None /\ None? report.outcome /\ stream == [TableCallback report]}) =
  match before.table id, stream with
  | None, [TableCallback report] ->
      let selected : Table.selected_poll aes 0 mask (before.table id) None = Table.Missing in
      Loop.check_dispatch_report aes before id mask report 0 selected
  | _, _ -> None

(* The opening boundary, optional read, completion, and table report
   identify the same notification. *)
noextract let check_transcript_dispatch (aes:bool) (#site:Http.http_site) (before:Loop.loop_state aes) (id:pos) (mask:U32.t)
    (saved:Table.saved_connection aes{before.table id == Some saved})
    (stream:list dispatch_callback)
    (reports:live_dispatch_reports{parse_live_callback_stream id mask stream == Some reports})
    (start:checked_dispatch_start aes id mask saved reports{
      check_dispatch_start aes id mask saved reports == Some start})
    (trace:Transcript.wake_transcript aes site
      (Reactor.advance saved.observed start.reading.read_time start.opening.first)
      start.opening.starting_view saved.stage reports.completed.observation.outcome reports.actions start.retained)
  : GTot (checked:option (Loop.observed_dispatch aes before id mask){
      match checked with
      | None -> True
      | Some (| actual, sampled_at, selected |) ->
          stream == live_callback_stream reports.beginning reports.opening_read reports.actions reports.completed actual /\
          names_notification id mask reports.beginning /\ names_notification id mask reports.completed /\
          read_for_notification id mask reports.opening_read /\
          Transcript.read_matches_callback (read_payload reports.opening_read) start.reading.read /\
          reports.beginning.observation.ready == Events.epoll_readiness mask /\
          Transcript.boundary_from_callback reports.beginning.observation.initial == Some (Some saved.view) /\
          Transcript.boundary_from_callback reports.completed.observation.retained_view == Some start.retained /\
          actual == reports.table /\ sampled_at == start.reading.read_time /\
          actual.outcome == Some reports.completed.observation.outcome /\
          (match Table.retained_after_poll aes sampled_at mask selected, start.retained with
           | None, None -> True
           | Some installed, Some view -> installed.view == view
           | _, _ -> False)}) =
  let at = start.reading.read_time in
  let read = start.reading.read in
  let (| outcome, selected |) = Transcript.finish_transcript aes saved at mask read start.opening trace in
  if reports.completed.observation.outcome = outcome then
    Loop.check_dispatch_report aes before id mask reports.table at selected
  else None

noextract noeq type native_observers (aes:bool) = {
  receive: Operation.observe_receive_call;
  seal: Operation.observe_seal_call;
  close: Operation.observe_close_call;
  http: Operation.observe_http_call;
}

noextract noeq type positioned_native_observers (aes:bool) = {
  site: Http.http_site;
  observe_at: position:nat -> GTot (native:native_observers aes{native.http.site == site});
}

noextract noeq type captured_call =
  | CapturedReceive of Abi.receive_call
  | CapturedSeal of Abi.seal_call
  | CapturedClose of Abi.close_call
  | CapturedHttp of Http.measured_http_call

noextract noeq type positioned_capture = {
  callback_position: nat;
  call: captured_call;
}

noextract noeq type captured_calls = {
  captured_site: Http.http_site;
  capture_at: position:nat -> GTot (option (entry:positioned_capture{entry.callback_position == position}));
}

(* Each raw operation row selects one captured call. The action and HTTP
   checkers still compare its inputs and results with the callback. *)
noextract let observers_from_captures (aes:bool) (captures:captured_calls)
  : GTot (positioned:positioned_native_observers aes{positioned.site == captures.captured_site}) =
  { site = captures.captured_site;
    observe_at = (fun position ->
      let captured = match captures.capture_at position with
        | None -> None | Some entry -> Some entry.call in
      let http : Operation.observe_http_call = {
        site = captures.captured_site;
        measure = (fun request ->
          match captured with
          | Some (CapturedHttp call) ->
              if Http.http_call_site call = captures.captured_site && Seq.eq (Http.http_offered_request call) request then (
                Seq.lemma_eq_elim (Http.http_offered_request call) request;
                Some call
              ) else None
          | _ -> None);
      } in
      { receive = (fun _ live sample ->
          match captured with
          | Some (CapturedReceive call) ->
              if sample.input_phase = live.native_phase && Operation.receive_callback_matches live.wire live.request sample call
              then Native.classical_receive call
              else None
          | _ -> None);
        seal = (fun _ _ _ -> match captured with | Some (CapturedSeal call) -> Some call | _ -> None);
        close = (fun _ _ -> match captured with | Some (CapturedClose call) -> Some call | _ -> None);
        http }) }

noextract type observe_socket_callbacks (aes:bool) =
  before:Loop.loop_state aes -> id:pos -> mask:U32.t -> GTot (list dispatch_callback)

(* The stream supplies all callback data. Each action is checked in the
   state reached by the preceding callbacks. *)
noextract let check_socket_callback_stream_at (aes:bool) (before:Loop.loop_state aes)
    (id:pos) (mask:U32.t) (stream:list dispatch_callback) (position:nat) (native:positioned_native_observers aes)
  : GTot (checked:option (Loop.observed_dispatch aes before id mask){
      match checked with
      | None -> True
      | Some (| report, at, selected |) ->
          (before.table id == None /\ None? report.outcome /\ stream == [TableCallback report]) \/
          (match before.table id, parse_live_callback_stream id mask stream with
           | Some saved, Some reports ->
               report == reports.table /\ report.outcome == Some reports.completed.observation.outcome /\
               reports.beginning.observation.ready == Events.epoll_readiness mask /\
               Transcript.boundary_from_callback reports.beginning.observation.initial == Some (Some saved.view) /\
               (match Table.retained_after_poll aes at mask selected with
                | None -> Transcript.boundary_from_callback reports.completed.observation.retained_view == Some None
                | Some installed -> Transcript.boundary_from_callback reports.completed.observation.retained_view ==
                    Some (Some installed.view))
           | _, _ -> False)}) =
  match before.table id with
  | None ->
      (match check_stale_dispatch_stream aes before id mask stream with
       | None -> None
       | Some checked ->
           let (| report, _, _ |) = checked in
           assert (before.table id == None /\ None? report.outcome /\ stream == [TableCallback report]);
           Some checked)
  | Some saved ->
      match parse_live_callback_stream id mask stream with
      | None -> None
      | Some reports ->
          (match check_dispatch_start aes id mask saved reports with
           | None -> None
           | Some start ->
               let at = start.reading.read_time in
               let first = start.opening.first in
               let resumed = Reactor.advance saved.observed at first in
               let saved_invariant = Epoch.check_poll_history aes saved.history saved.reports in
               let invariant = Epoch.check_step aes saved.observed at first saved_invariant start.opening.notification in
               let observe_native (position:nat) : GTot (Operation.observe_native_action aes) =
                 let calls = native.observe_at position in
                 fun #time #state prior view completed sample decoded stage current ->
                   Operation.observe_action_from_native aes calls.receive calls.seal calls.close #time #state
                     prior view completed sample decoded stage current in
               let observe_http (position:nat) : GTot (http:Operation.observe_http_call{http.site == native.site}) =
                 (native.observe_at position).http in
               let first_operation = first_operation_position position (Some? reports.opening_read) in
               (match Transcript.build_wake_transcript aes #(native.site) resumed start.opening.starting_view saved.stage invariant
                        reports.completed.observation.outcome reports.actions start.retained first_operation observe_native observe_http with
                | None -> None
                | Some trace -> check_transcript_dispatch aes before id mask saved stream reports start trace))

noextract let check_socket_callback_stream (aes:bool) (before:Loop.loop_state aes)
    (id:pos) (mask:U32.t) (stream:list dispatch_callback) (native:native_observers aes) =
  check_socket_callback_stream_at aes before id mask stream 0
    {site = native.http.site; observe_at = (fun _ -> native)}

(* An invalid callback stream contributes neither a table update nor a
   security-log entry. The caller still owns the state of the earlier events. *)
noextract let apply_socket_callback_stream_at (aes:bool) (before:Loop.loop_state aes)
    (id:pos) (mask:U32.t) (stream:list dispatch_callback) (position:nat) (native:positioned_native_observers aes)
  : GTot (accepted:bool & after:Loop.loop_state aes{
      match check_socket_callback_stream_at aes before id mask stream position native with
      | None -> not accepted /\ after == before
      | Some witness -> accepted /\ after == Loop.apply_dispatch_report aes id mask before witness}) =
  match check_socket_callback_stream_at aes before id mask stream position native with
  | None -> (| false, before |)
  | Some witness -> (| true, Loop.apply_dispatch_report aes id mask before witness |)

noextract let apply_socket_callback_stream (aes:bool) (before:Loop.loop_state aes)
    (id:pos) (mask:U32.t) (stream:list dispatch_callback) (native:native_observers aes)
  : GTot (accepted:bool & after:Loop.loop_state aes{
      match check_socket_callback_stream aes before id mask stream native with
      | None -> not accepted /\ after == before
      | Some witness -> accepted /\ after == Loop.apply_dispatch_report aes id mask before witness}) =
  apply_socket_callback_stream_at aes before id mask stream 0
    {site = native.http.site; observe_at = (fun _ -> native)}

noextract type batch_result (aes:bool) (prefix:list raw_event) =
  (handled:list raw_event & remaining:list raw_event{prefix == List.append handled remaining} &
   completed:bool{(completed ==> remaining == []) /\ (not completed ==> List.length handled > 0)} &
   Loop.loop_state aes)

(* Walk the checked kernel prefix in order. A listener failure or a rejected
   socket stream stops the walk at that event and leaves the suffix untouched. *)
noextract let rec process_ready (aes:bool) (before:Loop.loop_state aes) (prefix:list raw_event)
    (accept:observe_listener_callbacks aes) (socket:observe_socket_callbacks aes) (native:native_observers aes)
  : GTot (result:batch_result aes prefix{
      match prefix with
      | [] -> True
      | first :: rest ->
          (match target first with
           | Listener -> True
           | Connection id mask ->
               None? (check_socket_callback_stream aes before id mask (socket before id mask) native) ==>
                 (let (| handled, remaining, completed, after |) = result in
                  handled == [first] /\ remaining == rest /\ not completed /\ after == before))})
    (decreases prefix) =
  match prefix with
  | [] -> (| [], [], true, before |)
  | first :: rest ->
      let (ok, middle) =
        match target first with
        | Listener ->
            let (| accepted, after |) = process_listener aes 128 before (accept before) in
            (accepted, after)
        | Connection id mask ->
            let (| accepted, after |) = apply_socket_callback_stream aes before id mask (socket before id mask) native in
            (accepted, after) in
      if not ok then (| [first], rest, false, middle |)
      else
        let (| handled, remaining, completed, after |) = process_ready aes middle rest accept socket native in
        (| first :: handled, remaining, completed, after |)

noextract let process_epoll (aes:bool) (before:Loop.loop_state aes)
    (received:Seq.seq raw_event{Seq.length received == 128}) (count:nat)
    (accept:observe_listener_callbacks aes) (socket:observe_socket_callbacks aes) (native:native_observers aes)
  : GTot (result:option (batch_result aes
      (Seq.seq_to_list (Seq.slice received 0 (if count <= 128 then count else 128)))){
      None? result <==> count > 128}) =
  match Events.checked_epoll_batch received count with
  | None -> None
  | Some prefix -> Some (process_ready aes before (Seq.seq_to_list prefix) accept socket native)

noextract noeq type iteration_state (aes:bool) (site:Http.http_site) = {
  current: Loop.loop_state aes;
  checked_at: nat;
  swept_at: nat;
  timer: Events.sweep_history checked_at swept_at;
}

noextract let start_iterations (aes:bool) (site:Http.http_site) (raw:U128.t)
  : GTot (started:iteration_state aes site{
      started.checked_at == U128.v raw /\ started.swept_at == U128.v raw}) =
  let at = U128.v raw in
  {current = Loop.start aes; checked_at = at; swept_at = at; timer = Events.SweepStart at}

type wait_observation =
  | StopRequested
  | WaitFailed
  | WaitReady : storage:Seq.seq raw_event{Seq.length storage == 128} -> count:nat -> wait_observation

noextract noeq type iteration_result (aes:bool) (site:Http.http_site) =
  | Continue : iteration_state aes site -> iteration_result aes site
  | Exit : success:bool -> final:Loop.loop_state aes{final.present == []} -> iteration_result aes site
  | ShutdownReportRejected : previous:Loop.loop_state aes -> iteration_result aes site
  | ClockReportRejected : previous:Loop.loop_state aes -> iteration_result aes site

private noextract let clock_covers (aes:bool) (before:Loop.loop_state aes) (at:nat) (id:pos) : GTot bool =
  match before.table id with
  | None -> true
  | Some saved -> saved.time <= at && saved.view.last_activity <= at

private noextract let rec clock_covers_tokens (aes:bool) (before:Loop.loop_state aes)
    (at:nat) (ids:list pos)
  : GTot (valid:bool{valid <==> (forall (id:pos). List.memP id ids ==> clock_covers aes before at id)})
    (decreases ids) =
  match ids with
  | [] -> true
  | id :: rest -> clock_covers aes before at id && clock_covers_tokens aes before at rest

private noextract let clock_covers_table (aes:bool) (before:Loop.loop_state aes) (at:nat) : prop =
  forall (id:pos). match before.table id with
  | None -> True
  | Some saved -> saved.time <= at /\ saved.view.last_activity <= at

noextract type checked_clock (aes:bool) (before:Loop.loop_state aes) (earliest:nat) =
  at:nat{earliest <= at /\ clock_covers_table aes before at}

private noextract let check_clock_table (aes:bool) (before:Loop.loop_state aes) (at:nat)
  : GTot (valid:bool{valid <==> clock_covers_table aes before at}) =
  let valid = clock_covers_tokens aes before at before.present in
  let sound () : Lemma (requires valid) (ensures clock_covers_table aes before at) =
    let covers (id:pos) : Lemma
        (match before.table id with
         | None -> True
         | Some saved -> saved.time <= at /\ saved.view.last_activity <= at) =
      match before.table id with
      | None -> ()
      | Some _ ->
          assert (List.memP id before.present);
          assert (clock_covers aes before at id) in
    introduce forall (id:pos). (match before.table id with
      | None -> True
      | Some saved -> saved.time <= at /\ saved.view.last_activity <= at)
    with covers id in
  let complete () : Lemma (requires clock_covers_table aes before at) (ensures valid) =
    introduce forall (id:pos). List.memP id before.present ==> clock_covers aes before at id
    with introduce List.memP id before.present ==> clock_covers aes before at id
    with _member. (match before.table id with | None -> () | Some _ -> ()) in
  FStar.Classical.move_requires sound ();
  FStar.Classical.move_requires complete ();
  valid

noextract let check_clock_sample (aes:bool) (before:Loop.loop_state aes) (earliest:nat) (raw:U128.t)
  : GTot (checked:option (at:checked_clock aes before earliest{at == U128.v raw}){
      Some? checked <==> earliest <= U128.v raw /\ clock_covers_table aes before (U128.v raw)}) =
  let at = U128.v raw in
  if earliest <= at && check_clock_table aes before at then Some at else None

noextract type observe_clock (aes:bool) =
  before:Loop.loop_state aes -> earliest:nat -> GTot U128.t

noextract type observe_shutdown_callbacks (aes:bool) =
  before:Loop.loop_state aes ->
  at:nat{forall (id:pos). match before.table id with | None -> True | Some saved -> saved.time <= at} ->
  GTot (list Loop.shutdown_callback)

noextract type observe_idle_callbacks (aes:bool) =
  before:Loop.loop_state aes ->
  at:nat{forall (id:pos). match before.table id with | None -> True | Some saved -> saved.time <= at} ->
  GTot (list Loop.idle_callback)

noextract let timer_due (#aes:bool) (#site:Http.http_site) (before:iteration_state aes site) (now:nat)
  : Tot bool =
  before.swept_at + 1000000000 <= now

noextract let advance_timer (#aes:bool) (#site:Http.http_site) (before:iteration_state aes site)
    (after:Loop.loop_state aes) (now:nat{before.checked_at <= now}) : GTot (iteration_state aes site) =
  {current = after; checked_at = now; swept_at = if timer_due before now then now else before.swept_at;
   timer = Events.CheckForExpiry before.timer now}

private noextract let finish (aes:bool) (#site:Http.http_site) (success:bool)
    (before:Loop.loop_state aes) (earliest:nat) (sample:observe_clock aes)
    (observe:observe_shutdown_callbacks aes) : GTot (iteration_result aes site) =
  match check_clock_sample aes before earliest (sample before earliest) with
  | None -> ClockReportRejected before
  | Some at ->
      (match Loop.apply_shutdown_callbacks aes before at (observe before at) with
       | None -> ShutdownReportRejected before
       | Some closed -> Exit success closed)

private noextract let finish_ready_batch (aes:bool) (#site:Http.http_site)
    (before:iteration_state aes site) (current:Loop.loop_state aes)
    (now:checked_clock aes current before.checked_at) (sample:observe_clock aes)
    (sweep:observe_idle_callbacks aes) (shutdown:observe_shutdown_callbacks aes)
  : GTot (iteration_result aes site) =
  if timer_due before now then
    match Loop.apply_idle_callbacks aes current now (sweep current now) with
    | None -> finish aes false current now sample shutdown
    | Some after -> Continue (advance_timer before after now)
  else Continue (advance_timer before current now)

(* The periodic check occurs after a complete batch. Normal stop and any
   error that propagates out of the loop drop every remaining live socket. *)
noextract let iteration (aes:bool) (#site:Http.http_site) (before:iteration_state aes site) (input:wait_observation)
    (accept:observe_listener_callbacks aes) (socket:observe_socket_callbacks aes)
    (native:native_observers aes{native.http.site == site})
    (sample:observe_clock aes) (sweep:observe_idle_callbacks aes) (shutdown:observe_shutdown_callbacks aes)
  : GTot (iteration_result aes site) =
  match input with
  | StopRequested -> finish aes true before.current before.checked_at sample shutdown
  | WaitFailed -> finish aes false before.current before.checked_at sample shutdown
  | WaitReady storage count ->
      match process_epoll aes before.current storage count accept socket native with
      | None -> finish aes false before.current before.checked_at sample shutdown
      | Some (| _, _, completed, current |) ->
          if not completed then finish aes false current before.checked_at sample shutdown
          else
            (match check_clock_sample aes current before.checked_at (sample current before.checked_at) with
             | None -> ClockReportRejected current
             | Some now -> finish_ready_batch aes before current now sample sweep shutdown)

noextract type replayed_iterations (aes:bool) (site:Http.http_site) (input:list wait_observation) =
  (visited:list wait_observation & pending:list wait_observation{input == List.append visited pending} &
   result:iteration_result aes site{Continue? result ==> pending == []})

(* Replay a finite prefix under the same observers and startup site. A
   terminal step leaves the remaining wait observations unvisited. *)
noextract let rec replay_iterations (aes:bool) (#site:Http.http_site)
    (before:iteration_state aes site) (input:list wait_observation)
    (accept:observe_listener_callbacks aes) (socket:observe_socket_callbacks aes)
    (native:native_observers aes{native.http.site == site})
    (sample:observe_clock aes) (sweep:observe_idle_callbacks aes) (shutdown:observe_shutdown_callbacks aes)
  : GTot (replayed_iterations aes site input)
    (decreases input) =
  match input with
  | [] -> (| [], [], Continue before |)
  | ready :: rest ->
      let result = iteration aes before ready accept socket native sample sweep shutdown in
      match result with
      | Continue after ->
          let (| visited, pending, ended |) =
            replay_iterations aes after rest accept socket native sample sweep shutdown in
          (| ready :: visited, pending, ended |)
      | Exit _ _ | ShutdownReportRejected _ | ClockReportRejected _ ->
          (| [ready], rest, result |)
