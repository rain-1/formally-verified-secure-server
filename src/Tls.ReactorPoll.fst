module Tls.ReactorPoll

module S = FStar.Seq
module App = Tls.ApplicationDriver
module Driver = Tls.DriverProgress
module Events = Tls.ConnectionLifetime
module Hs = Tls.HandshakeDriver
module L = FStar.List.Tot
module Reactor = Tls.Reactor
module Snapshot = Tls.ReactorSnapshot
module State = Tls.State
module U8 = FStar.UInt8
module U32 = FStar.UInt32

let parked (state:Reactor.state) : Tot bool =
  let position = (Reactor.socket state).position in
  Hs.Waiting? position || Hs.Lingering? position

let initial_view (aes_enabled:bool) : Snapshot.iteration = {
  native_phase = 0;
  aes_enabled = aes_enabled;
  suite = None;
  gate_open = true;
  registered = Events.WatchRead;
  wire = S.empty;
  request = S.empty;
  queued = S.empty;
  closing = false;
  parse_pending = false;
  reply = None;
  sent = 0;
}

let initial_view_agrees (at:nat) (aes_enabled:bool)
  : Lemma (ensures Snapshot.agrees (Reactor.accepted at aes_enabled) (initial_view aes_enabled)) = ()

let read_result (transfer:Reactor.observed_transfer) : Tot Hs.io_result =
  match Reactor.transfer_result transfer with | None -> Hs.Retry | Some result -> result

noextract let valid_readiness_report (before:Reactor.state) (live:Snapshot.iteration)
    (ready:Events.socket_readiness) (transfer:Reactor.observed_transfer) : prop =
  (not (Reactor.TransferSkipped? transfer) <==> Events.decide_event live.registered ready == Events.Drive true) /\
  (match transfer with
   | Reactor.TransferBytes bytes ->
       if Hs.Lingering? (Reactor.socket before).position then S.length bytes <= 1024
       else S.length live.wire + S.length bytes <= 16700
   | Reactor.TransferRetry -> Hs.Waiting? (Reactor.socket before).position ==> S.length live.wire < 16700
   | _ -> True)

let readiness_position (before:Reactor.state) (decision:Events.event_decision)
    (transfer:Reactor.observed_transfer) : Tot Hs.driver_position =
  let position = (Reactor.socket before).position in
  match decision with
  | Events.Remove -> Hs.Removed
  | Events.Ignore -> position
  | Events.Drive _ ->
      if Reactor.TransferError? transfer then Hs.Removed
      else if Hs.Lingering? position then Hs.Lingering else Hs.Driving

noextract let after_readiness (before:Reactor.state) (live:Snapshot.iteration)
    (ready:Events.socket_readiness) (transfer:Reactor.observed_transfer) : GTot Snapshot.iteration =
  let decision = Events.decide_event live.registered ready in
  if Hs.Driving? (readiness_position before decision transfer) then
    let pending =
      match transfer with
      | Reactor.TransferBytes bytes -> S.append live.wire bytes
      | _ -> live.wire in
    {live with wire = pending; parse_pending = (S.length live.request <> 0)}
  else live

noextract let after_readiness_activity (before:Reactor.state) (at:nat) (transfer:Reactor.observed_transfer) : nat =
  if Hs.Waiting? (Reactor.socket before).position && Reactor.TransferBytes? transfer
  then at else (Reactor.socket before).last_activity

noextract let immediate_outcome (decision:Events.event_decision) (next:Reactor.state)
  : Tot (option Reactor.dispatch_outcome) =
  if Reactor.driving next then None
  else Some (match decision with
    | Events.Remove -> Reactor.Hangup
    | Events.Ignore -> Reactor.Ignored
    | Events.Drive _ -> if Hs.Removed? (Reactor.socket next).position then Reactor.DriveFailed else Reactor.InterestUnchanged)

#set-options "--fuel 2 --ifuel 1 --split_queries always --z3rlimit 350"

private let readiness_updates_view
    (#earlier:nat) (#before:Reactor.state{parked before}) (#after:Reactor.state)
    (prior:Reactor.observations earlier before) (at:nat{earlier <= at})
    (live:Snapshot.iteration{Snapshot.agrees prior live}) (ready:Events.socket_readiness)
    (transfer:Reactor.observed_transfer{valid_readiness_report before live ready transfer})
    (step:Reactor.transition at before after{
      Reactor.transport_event step == Some (Hs.SocketReady ready (read_result transfer)) /\
      Reactor.read_updates prior (Reactor.advance prior at step)
        (Reactor.transfer_result transfer) (Reactor.transfer_bytes transfer)})
  : Lemma (ensures
      (Reactor.socket after).position == readiness_position before (Events.decide_event live.registered ready) transfer /\
      (Reactor.socket after).last_activity == after_readiness_activity before at transfer /\
      (let seen = Reactor.advance prior at step in
       Snapshot.agrees seen (after_readiness before live ready transfer) /\
       Reactor.written_wire seen == Reactor.written_wire prior)) =
  Reactor.advance_updates_receive_gate prior at step;
  (match prior with
   | Reactor.HandshakeHistory trace _ -> Hs.reachable_handshake_has_no_http_work trace
   | Reactor.ApplicationHistory trace _ -> App.reachable_application_driver trace);
  match step with
  | Reactor.HandshakeStep _ _ _ | Reactor.ApplicationStep _ _ _ ->
      (match transfer with
       | Reactor.TransferSkipped | Reactor.TransferRetry | Reactor.TransferError | Reactor.TransferBytes _ -> ())

(* The poll notification starts a wake only on a live connection. If
   there is no wake, the outcome is already the dispatcher's final result. *)
noextract let begin_readiness
    (#earlier:nat) (#before:Reactor.state{parked before})
    (prior:Reactor.observations earlier before) (at:nat{earlier <= at})
    (live:Snapshot.iteration{Snapshot.agrees prior live}) (ready:Events.socket_readiness)
    (transfer:Reactor.observed_transfer{valid_readiness_report before live ready transfer})
  : GTot (after:Reactor.state{
        (Reactor.socket after).position == readiness_position before (Events.decide_event live.registered ready) transfer /\
        (Reactor.socket after).last_activity == after_readiness_activity before at transfer} &
      step:Reactor.transition at before after{
        Reactor.transport_event step == Some (Hs.SocketReady ready (read_result transfer)) /\
        Reactor.observation_bytes step == Reactor.transfer_bytes transfer /\
        (let seen = Reactor.advance prior at step in
         Snapshot.agrees seen (after_readiness before live ready transfer) /\
         Reactor.written_wire seen == Reactor.written_wire prior /\
         Reactor.read_updates prior seen (Reactor.transfer_result transfer) (Reactor.transfer_bytes transfer))} &
      outcome:option Reactor.dispatch_outcome{outcome == immediate_outcome (Events.decide_event live.registered ready) after /\
        (match outcome with
         | None -> Reactor.driving after
         | Some result -> Reactor.retained_interest live.registered result ==
             (if Hs.Removed? (Reactor.socket after).position then None else Some (Reactor.socket after).registered))}) =
  Snapshot.capture_agrees prior live;
  let (| after, step |) = Reactor.observe_live_read prior at ready transfer in
  readiness_updates_view prior at live ready transfer step;
  let outcome =
    if Reactor.driving after then None
    else (
      let wake : Reactor.wake_steps (Reactor.advance prior at step) at after (Reactor.advance prior at step) =
        Reactor.Parked () in
      Some (Reactor.observe_socket_dispatch prior at ready (read_result transfer) step wake)
    ) in
  (| after, step, outcome |)

(* Compose the initial socket observation with the guarded iterations that
   followed it. All three streams remain tied to the same poll history. *)
noextract let finish_readiness
    (#earlier:nat) (#before:Reactor.state{parked before})
    (#prior:Reactor.observations earlier before) (history:Reactor.poll_history prior)
    (at:nat{earlier <= at}) (ready:Events.socket_readiness) (transfer:Reactor.observed_transfer)
    (#resumed:Reactor.state)
    (first:Reactor.transition at before resumed{
      Reactor.transport_event first == Some (Hs.SocketReady ready (read_result transfer)) /\
      Reactor.observation_bytes first == Reactor.transfer_bytes transfer})
    (#later:nat) (#after:Reactor.state{not (Reactor.driving after)}) (#seen:Reactor.observations later after)
    (wake:Reactor.wake_steps (Reactor.advance prior at first) later after seen)
    (reports:list Snapshot.iteration{Snapshot.wake_reports_agree wake reports})
  : GTot (outcome:Reactor.dispatch_outcome{
        Reactor.matches_readiness (Reactor.socket before).registered ready outcome /\
        Reactor.retained_interest (Reactor.socket before).registered outcome ==
          (if Hs.Removed? (Reactor.socket after).position then None else Some (Reactor.socket after).registered) /\
        Snapshot.wake_reports_pass wake None reports} &
      extended:Reactor.poll_history seen{extended == Reactor.Poll history at first wake}) =
  Snapshot.agreeing_wake_reports_pass wake None reports;
  let outcome = Reactor.observe_socket_dispatch prior at ready (read_result transfer) first wake in
  (| outcome, Reactor.Poll history at first wake |)

type boundary_view = {
  connection: Snapshot.iteration;
  last_activity: nat;
  lingering: bool;
}

noextract let boundary_agrees (#at:nat) (#c:Reactor.state)
    (prior:Reactor.observations at c) (view:boundary_view) : prop =
  parked c /\ Snapshot.agrees prior view.connection /\ not view.connection.parse_pending /\
  view.last_activity == (Reactor.socket c).last_activity /\
  (view.lingering <==> Hs.Lingering? (Reactor.socket c).position)

noextract let capture_boundary (#at:nat) (#c:Reactor.state{parked c})
    (prior:Reactor.observations at c) (live:Snapshot.iteration{Snapshot.agrees prior live})
  : GTot (view:boundary_view{boundary_agrees prior view}) =
  (match prior with
   | Reactor.HandshakeHistory trace _ -> Hs.reachable_handshake_has_no_http_work trace
   | Reactor.ApplicationHistory trace _ -> App.reachable_application_driver trace);
  { connection = {live with parse_pending = false};
    last_activity = (Reactor.socket c).last_activity;
    lingering = Hs.Lingering? (Reactor.socket c).position }

type read_target =
  | WireRead
  | LingerRead

type wake_read = {
  target: read_target;
  capacity: nat;
  pending: S.seq U8.t;
  transfer: Reactor.observed_transfer;
  last_activity: nat;
}

noextract let wake_read_matches (#earlier:nat) (#before:Reactor.state)
    (prior:Reactor.observations earlier before) (initial:boundary_view{boundary_agrees prior initial})
    (at:nat) (ready:Events.socket_readiness) (report:option wake_read) : prop =
  let decision = Events.decide_event initial.connection.registered ready in
  match report with
  | None -> decision == Events.Remove \/ decision == Events.Ignore
  | Some read ->
      let old = if initial.lingering then S.empty else initial.connection.wire in
      decision == Events.Drive (not (Reactor.TransferSkipped? read.transfer)) /\
      read.target == (if initial.lingering then LingerRead else WireRead) /\
      read.capacity == (if initial.lingering then 1024 else 16700) /\
      read.pending == S.append old (Reactor.transfer_bytes read.transfer) /\
      S.length read.pending <= read.capacity /\
      (Reactor.TransferRetry? read.transfer ==> S.length old < read.capacity) /\
      read.last_activity == (if not initial.lingering && Reactor.TransferBytes? read.transfer
                             then at else initial.last_activity)

noextract let bind_wake_read (#earlier:nat) (#before:Reactor.state{parked before})
    (prior:Reactor.observations earlier before) (initial:boundary_view{boundary_agrees prior initial})
    (at:nat) (ready:Events.socket_readiness)
    (report:option wake_read{wake_read_matches prior initial at ready report})
  : GTot (transfer:Reactor.observed_transfer{
      valid_readiness_report before initial.connection ready transfer /\
      (match report with
       | None -> transfer == Reactor.TransferSkipped
       | Some read -> transfer == read.transfer /\
           read.last_activity == after_readiness_activity before at transfer /\
           (if initial.lingering then read.pending == Reactor.transfer_bytes transfer
            else (after_readiness before initial.connection ready transfer).wire == read.pending))}) =
  match report with
  | None -> Reactor.TransferSkipped
  | Some read ->
      if initial.lingering then S.append_empty_l (Reactor.transfer_bytes read.transfer)
      else S.append_empty_r initial.connection.wire;
      (match read.transfer with
       | Reactor.TransferBytes data -> S.lemma_len_append
           (if initial.lingering then S.empty else initial.connection.wire) data
       | _ -> ());
      read.transfer

noextract type observed_wake (#at:nat) (#before:Reactor.state) (prior:Reactor.observations at before) =
  (later:nat{at <= later} & after:Reactor.state{not (Reactor.driving after)} & seen:Reactor.observations later after &
   wake:Reactor.wake_steps prior later after seen &
    (reports:list Snapshot.iteration{Snapshot.wake_reports_agree wake reports} &
     final_view:Snapshot.iteration{parked after ==> Snapshot.agrees seen final_view}))

type queued_write = {
  offered: S.seq U8.t;
  remaining: S.seq U8.t;
  transfer: Reactor.observed_transfer;
  last_activity: nat;
  completion: option Reactor.dispatch_outcome;
}

noextract let queued_write_matches (before:Reactor.state) (at:nat) (live:Snapshot.iteration)
    (report:queued_write) : prop =
  report.offered == live.queued /\
  (match report.transfer with
   | Reactor.TransferSkipped -> False
   | Reactor.TransferBytes data ->
       S.length data <= S.length live.queued /\ data == S.slice live.queued 0 (S.length data) /\
       report.remaining == (Snapshot.after_positive_write live (S.length data)).queued /\
       report.last_activity == at /\ report.completion == None
   | Reactor.TransferRetry -> report.remaining == live.queued /\
       report.last_activity == (Reactor.socket before).last_activity /\
       (if live.registered = Events.WatchWrite then report.completion == Some Reactor.InterestUnchanged
        else report.completion == Some (Reactor.InterestChanged Events.WatchWrite) \/
          report.completion == Some (Reactor.RegistrationFailed Events.WatchWrite))
   | Reactor.TransferError -> report.remaining == live.queued /\
       report.last_activity == (Reactor.socket before).last_activity /\
       report.completion == Some Reactor.DriveFailed)

noextract type observe_queued_write =
  #now:nat -> before:Reactor.state{Reactor.driving before} -> prior:Reactor.observations now before ->
  live:Snapshot.iteration{Snapshot.agrees prior live /\
    Driver.next_action (Snapshot.capture live) true (Some? live.reply) == Driver.WriteTls} ->
  GTot (at:nat{now <= at} & report:queued_write{queued_write_matches before at live report})

noextract type observed_action (#now:nat) (#before:Reactor.state) (prior:Reactor.observations now before) =
  (at:nat{now <= at} & next:Reactor.state & step:Reactor.transition at before next &
   view:Snapshot.iteration{(Reactor.driving next || parked next) ==>
    Snapshot.agrees (Reactor.advance prior at step) view})

noextract let frames_native_action (#at:nat) (#before #after:Reactor.state)
    (step:Reactor.transition at before after) : Tot bool =
  match step with
  | Reactor.HandshakeStep (Hs.SocketWrite _ _) _ _
  | Reactor.HandshakeStep (Hs.AwaitInput _) _ _
  | Reactor.HandshakeStep (Hs.HalfClose _ _) _ _
  | Reactor.ApplicationStep (App.Transport (Hs.SocketWrite _ _)) _ _
  | Reactor.ApplicationStep (App.Transport (Hs.AwaitInput _)) _ _
  | Reactor.ApplicationStep (App.Transport (Hs.HalfClose _ _)) _ _
  | Reactor.ApplicationStep (App.Parse _) _ _
  | Reactor.ApplicationStep App.ParseFailed _ _
  | Reactor.ApplicationStep App.RetireKeepAlive _ _ -> true
  | _ -> false

noextract let drops_native_action (#at:nat) (#before #after:Reactor.state)
    (step:Reactor.transition at before after) : Tot bool =
  match step with
  | Reactor.ApplicationStep App.SealFailed _ _
  | Reactor.ApplicationStep (App.RetireAndClose App.CloseFailed) _ _ -> true
  | _ -> false

noextract let apply_observed_write_report
    (#now:nat) (before:Reactor.state{Reactor.driving before}) (prior:Reactor.observations now before)
    (live:Snapshot.iteration{Snapshot.agrees prior live /\
      Driver.next_action (Snapshot.capture live) true (Some? live.reply) == Driver.WriteTls})
    (at:nat{now <= at}) (report:queued_write{queued_write_matches before at live report})
  : GTot (witness:observed_action prior{
      let (| time, _, step, _ |) = witness in time == at /\ frames_native_action step}) =
  match report.transfer with
  | Reactor.TransferBytes data ->
      let (| next, step |) = Snapshot.advance_live_positive_write prior at live data in
      (| at, next, step, Snapshot.after_positive_write live (S.length data) |)
  | Reactor.TransferError | Reactor.TransferRetry ->
      let write_result = if Reactor.TransferRetry? report.transfer then Hs.Retry else Hs.IoFailed in
      let registered_ok = report.completion = Some (Reactor.InterestChanged Events.WatchWrite) in
      let (| next, step, outcome |) = Snapshot.stop_live_write prior at live write_result registered_ok in
      assert (report.completion == Some outcome);
      let view = if parked next then Snapshot.after_write_retry live else live in
      (| at, next, step, view |)
  | Reactor.TransferSkipped -> assert False; FStar.Pervasives.false_elim ()

noextract let apply_observed_write (write:observe_queued_write)
    (#now:nat) (before:Reactor.state{Reactor.driving before}) (prior:Reactor.observations now before)
    (live:Snapshot.iteration{Snapshot.agrees prior live /\
      Driver.next_action (Snapshot.capture live) true (Some? live.reply) == Driver.WriteTls})
  : GTot (witness:observed_action prior{
      let (| _, _, step, _ |) = witness in frames_native_action step}) =
  let (| at, report |) = write before prior live in
  apply_observed_write_report before prior live at report

type receive_result =
  | HandshakeReceive of (option Hs.handshake_result)
  | ApplicationReceive of (option App.input_result)

type received_record = {
  result: receive_result;
  phase_before: nat;
  phase_after: nat;
  suite_before: option U8.t;
  suite_after: option U8.t;
  gate_open_before: bool;
  gate_open_after: bool;
  pending_wire: S.seq U8.t;
  pending_request: S.seq U8.t;
  application: S.seq U8.t;
  output: S.seq U8.t;
  closing: bool;
  completion: option Reactor.dispatch_outcome;
}

let receive_has_empty_input (result:receive_result) : Tot bool =
  match result with | HandshakeReceive None | ApplicationReceive None -> true | _ -> false

private let receive_yields (result:receive_result) : Tot bool =
  match result with
  | HandshakeReceive None | HandshakeReceive (Some Hs.NeedMore)
  | ApplicationReceive None | ApplicationReceive (Some App.NeedMore) -> true
  | _ -> false

private let receive_fails (result:receive_result) : Tot bool =
  match result with
  | HandshakeReceive (Some Hs.InputFailed) | HandshakeReceive (Some (Hs.ShutdownOutputFailed _))
  | ApplicationReceive (Some App.InputFailed) | ApplicationReceive (Some (App.ShutdownOutputFailed _)) -> true
  | _ -> false

noextract let receive_stops_gate (result:receive_result) : bool =
  match result with
  | HandshakeReceive (Some (Hs.TerminalInput _ _))
  | ApplicationReceive (Some (App.Terminal _ _)) -> true
  | _ -> receive_fails result

private let read_registration_accepted (report:received_record) : Tot bool =
  report.completion = Some (Reactor.InterestChanged Events.WatchRead)

private let receive_completion_matches (registered:Events.socket_interest) (report:received_record) : Tot bool =
  if receive_yields report.result then
    if registered = Events.WatchRead then report.completion = Some Reactor.InterestUnchanged
    else report.completion = Some (Reactor.InterestChanged Events.WatchRead) ||
      report.completion = Some (Reactor.RegistrationFailed Events.WatchRead)
  else if receive_fails report.result then report.completion = Some Reactor.DriveFailed
  else None? report.completion

private noextract let receive_spans_match (report:received_record) (updated:Snapshot.iteration) : prop =
  report.phase_after == updated.native_phase /\ report.pending_wire == updated.wire /\
  report.suite_after == updated.suite /\
  report.gate_open_after == updated.gate_open /\
  report.pending_request == updated.request /\ report.output == updated.queued /\ report.closing == updated.closing

private let application_observation (report:received_record) (result:option App.input_result) : Tot (S.seq U8.t) =
  match result with
  | Some (App.Delivered _ _) -> report.application
  | Some (App.Terminal _ _) -> report.output
  | _ -> S.empty

noextract let received_record_matches (before:Reactor.state) (live:Snapshot.iteration)
    (report:received_record) : prop =
  let registered_ok = read_registration_accepted report in
  report.phase_before == live.native_phase /\ report.suite_before == live.suite /\
  report.gate_open_before == live.gate_open /\
  report.gate_open_after == (report.gate_open_before && not (receive_stops_gate report.result)) /\
  receive_completion_matches live.registered report /\
  (match before, report.result with
   | Reactor.Handshaking _, HandshakeReceive result ->
       Snapshot.valid_handshake_report live result /\ report.application == S.empty /\
       S.length report.output == Snapshot.handshake_emitted result /\
       receive_spans_match report (Snapshot.after_handshake_receive live result report.output registered_ok)
   | Reactor.Established _, ApplicationReceive result ->
       let data = application_observation report result in
       Snapshot.valid_receive_report live result /\
       (match result with | Some (App.Delivered _ _) -> True | _ -> report.application == S.empty) /\
       S.length data == Snapshot.receive_observed_length result /\
       receive_spans_match report (Snapshot.after_application_receive live result data registered_ok)
   | _ -> False)

private let same_bytes (left right:S.seq U8.t) : Tot (matched:bool{matched ==> left == right}) =
  if S.eq left right then (S.lemma_eq_elim left right; true) else false

private noextract let check_receive_spans (report:received_record) (updated:Snapshot.iteration)
  : Tot (matched:bool{matched ==> receive_spans_match report updated}) =
  report.phase_after = updated.native_phase &&
  report.suite_after = updated.suite &&
  report.gate_open_after = updated.gate_open &&
  report.closing = updated.closing &&
  same_bytes report.pending_wire updated.wire &&
  same_bytes report.pending_request updated.request &&
  same_bytes report.output updated.queued

noextract let check_received_record (before:Reactor.state) (live:Snapshot.iteration) (report:received_record)
  : GTot (matched:bool{matched ==> received_record_matches before live report}) =
  if report.phase_before = live.native_phase && report.suite_before = live.suite &&
     report.gate_open_before = live.gate_open &&
     report.gate_open_after = (report.gate_open_before && not (receive_stops_gate report.result)) &&
     receive_completion_matches live.registered report then
    let registered_ok = read_registration_accepted report in
    match before, report.result with
    | Reactor.Handshaking _, HandshakeReceive result ->
        if Snapshot.valid_handshake_report live result && same_bytes report.application S.empty &&
           S.length report.output = Snapshot.handshake_emitted result then
          check_receive_spans report (Snapshot.after_handshake_receive live result report.output registered_ok)
        else false
    | Reactor.Established _, ApplicationReceive result ->
        let data = application_observation report result in
        let delivered = match result with | Some (App.Delivered _ _) -> true | _ -> false in
        if Snapshot.valid_receive_report live result &&
           (delivered || same_bytes report.application S.empty) &&
           S.length data = Snapshot.receive_observed_length result then
          check_receive_spans report (Snapshot.after_application_receive live result data registered_ok)
        else false
    | _, _ -> false
  else false

noextract type observe_receive =
  #now:nat -> before:Reactor.state{Reactor.driving before} -> prior:Reactor.observations now before ->
  live:Snapshot.iteration{Snapshot.agrees prior live /\ live.gate_open /\
    Driver.next_action (Snapshot.capture live) true (Some? live.reply) == Driver.ReceiveTls} ->
  GTot (at:nat{now <= at} & report:received_record{received_record_matches before live report})

noextract let step_matches_receive (#at:nat) (#before #after:Reactor.state)
    (step:Reactor.transition at before after) (report:received_record) : prop =
  let registered_ok = read_registration_accepted report in
  match step with
  | Reactor.HandshakeStep event _ data ->
      (match report.result with
       | HandshakeReceive result -> event == Snapshot.handshake_receive_event result registered_ok /\ data == report.output
       | _ -> False)
  | Reactor.ApplicationStep event _ data ->
      (match report.result with
       | ApplicationReceive result -> event == Snapshot.application_receive_event result registered_ok /\
           data == application_observation report result
       | _ -> False)

noextract let apply_observed_receive
    (#now:nat) (before:Reactor.state{Reactor.driving before}) (prior:Reactor.observations now before)
    (live:Snapshot.iteration{Snapshot.agrees prior live /\
      Driver.next_action (Snapshot.capture live) true (Some? live.reply) == Driver.ReceiveTls})
    (at:nat{now <= at}) (report:received_record{received_record_matches before live report})
  : GTot (witness:observed_action prior{
      let (| observed_at, next, step, view |) = witness in
      observed_at == at /\ receive_spans_match report view /\ step_matches_receive step report /\
      frames_native_action step == receive_has_empty_input report.result /\
      ((report.completion == None) <==> Reactor.driving next) /\
      (S.length report.output > 0 ==> Reactor.driving next /\ Reactor.action next == Driver.WriteTls) /\
      Reactor.receive_gate_open (Reactor.advance prior observed_at step) ==
        (Reactor.receive_gate_open prior && not (receive_stops_gate report.result)) /\
      Reactor.written_wire (Reactor.advance prior observed_at step) == Reactor.written_wire prior}) =
  Snapshot.receive_snapshot_has_abi_counts prior live;
  let registered_ok = read_registration_accepted report in
  match before, report.result with
  | Reactor.Handshaking connection, HandshakeReceive result ->
      let (| next, step |) = Snapshot.advance_live_handshake_receive #now #connection prior at live result report.output registered_ok in
      let view = Snapshot.after_handshake_receive live result report.output registered_ok in
      let destination = Reactor.handshake_destination next in
      Snapshot.capture_agrees (Reactor.advance prior at step) view;
      Reactor.advance_updates_receive_gate prior at step;
      (match result with
       | None | Some Hs.NeedMore | Some Hs.InputFailed | Some (Hs.ShutdownOutputFailed _)
       | Some (Hs.ServerFlight _ _ _) | Some Hs.CompatibilityCcs | Some (Hs.ClientFinished _)
       | Some (Hs.TerminalInput _ _) -> ());
      (| at, destination, step, view |)
  | Reactor.Established connection, ApplicationReceive result ->
      let data = application_observation report result in
      let (| next, step |) = Snapshot.advance_live_application_receive #now #connection prior at live result data registered_ok in
      let view = Snapshot.after_application_receive live result data registered_ok in
      Snapshot.capture_agrees (Reactor.advance prior at step) view;
      Reactor.advance_updates_receive_gate prior at step;
      (match result with
       | None | Some App.NeedMore | Some App.InputFailed | Some (App.ShutdownOutputFailed _)
       | Some (App.Delivered _ _) | Some (App.Terminal _ _) -> ());
      (| at, Reactor.Established next, step, view |)
  | _ -> assert False; FStar.Pervasives.false_elim ()

let application_failure_event (action:Driver.drive_action) : Tot App.event =
  if Driver.ParseRequest? action then App.ParseFailed else App.SealFailed

(* A rejected parser or seal result commits no request or output bytes.
   The failure is final, so the dispatcher makes no interest request. *)
noextract let finish_application_failure
    (#earlier:nat) (#before:App.connection{Reactor.driving (Reactor.Established before)})
    (prior:Reactor.observations earlier (Reactor.Established before)) (at:nat{earlier <= at})
    (live:Snapshot.iteration{Snapshot.agrees prior live})
    (action:Driver.drive_action{
      action == Driver.next_action (Snapshot.capture live) true (Some? live.reply) /\
      (Driver.ParseRequest? action \/ (Driver.Respond? action /\ 0 < Snapshot.response_remaining live))})
  : GTot (after:App.connection{App.next before at (application_failure_event action) == Some after /\
        after.socket.position == Hs.Removed /\ after.active_reply == before.active_reply} &
      step:Reactor.transition at (Reactor.Established before) (Reactor.Established after){
        step == Reactor.ApplicationStep (application_failure_event action) after S.empty /\
        (let seen = Reactor.advance prior at step in
         Reactor.pending_wire seen == live.wire /\ Reactor.pending_request seen == live.request /\
         Reactor.queued_wire seen == live.queued /\ Reactor.written_wire seen == Reactor.written_wire prior /\
         (Driver.Respond? action ==> Snapshot.agrees seen live))} &
      outcome:Reactor.dispatch_outcome{outcome == Reactor.DriveFailed}) =
  Snapshot.capture_agrees prior live;
  let Reactor.ApplicationHistory trace _ = prior in
  App.reachable_application_driver trace;
  let event = application_failure_event action in
  let after =
    match App.next before at event with
    | Some next -> next
    | None -> assert False; FStar.Pervasives.false_elim () in
  let step = Reactor.ApplicationStep event after S.empty in
  Reactor.advance_updates_receive_gate prior at step;
  Reactor.driving_uses_selected_action step;
  let wake : Reactor.wake_steps prior at (Reactor.Established after) (Reactor.advance prior at step) =
    Reactor.Continue at (Reactor.Established after) step (Reactor.Parked ()) in
  let outcome = Reactor.completed_drive_outcome #earlier #(Reactor.Established before) #prior wake in
  (| after, step, outcome |)

type http_parse_result =
  | HttpIncomplete
  | HttpIncompleteAtCapacity
  | HttpRejected
  | HttpReply of Snapshot.reply_view

type parsed_request = {
  offered_request: S.seq U8.t;
  parse_result: http_parse_result;
}

let parsed_selection (result:http_parse_result) : Tot (option Snapshot.reply_view) =
  match result with | HttpReply reply -> Some reply | _ -> None

private let parser_report (result:http_parse_result) : Tot Reactor.observed_parse =
  match Snapshot.reply_metadata (parsed_selection result) with
  | Some metadata -> Reactor.ParseReply metadata
  | None -> if HttpRejected? result then Reactor.ParseError else Reactor.ParseIncomplete

noextract let parsed_request_matches (live:Snapshot.iteration) (report:parsed_request) : prop =
  report.offered_request == live.request /\
  (match report.parse_result with
   | HttpIncomplete -> S.length live.request < 8192
   | HttpIncompleteAtCapacity -> S.length live.request == 8192
   | HttpRejected -> True
   | HttpReply reply -> reply.consumed <= S.length live.request)

noextract type observe_http_parse =
  #now:nat -> before:Reactor.state{Reactor.driving before} -> prior:Reactor.observations now before ->
  live:Snapshot.iteration{Snapshot.agrees prior live /\
    Driver.next_action (Snapshot.capture live) true (Some? live.reply) == Driver.ParseRequest} ->
  GTot (at:nat{now <= at} & report:parsed_request{parsed_request_matches live report})

private let response_action_requires_application (#now:nat) (before:Reactor.state{Reactor.driving before})
    (prior:Reactor.observations now before) (live:Snapshot.iteration{Snapshot.agrees prior live})
  : Lemma (ensures (let action = Driver.next_action (Snapshot.capture live) true (Some? live.reply) in
      (action == Driver.ParseRequest \/ action == Driver.Respond) ==> Reactor.Established? before)) =
  Snapshot.capture_agrees prior live;
  match prior with
  | Reactor.HandshakeHistory trace _ -> Hs.reachable_handshake_has_no_http_work trace
  | Reactor.ApplicationHistory _ _ -> ()

noextract let apply_observed_http_parse
    (#now:nat) (before:Reactor.state{Reactor.driving before}) (prior:Reactor.observations now before)
    (live:Snapshot.iteration{Snapshot.agrees prior live /\
      Driver.next_action (Snapshot.capture live) true (Some? live.reply) == Driver.ParseRequest})
    (at:nat{now <= at}) (report:parsed_request{parsed_request_matches live report})
  : GTot (witness:observed_action prior{
      let (| observed_at, next, step, view |) = witness in
      observed_at == at /\ view == Snapshot.after_http_parse live (parsed_selection report.parse_result) /\
      frames_native_action step /\
      Reactor.written_wire (Reactor.advance prior observed_at step) == Reactor.written_wire prior /\
      (match report.parse_result with
       | HttpRejected | HttpIncompleteAtCapacity -> (Reactor.socket next).position == Hs.Removed
       | HttpReply _ -> Reactor.driving next /\ Reactor.action next == Driver.Respond
       | HttpIncomplete -> Reactor.driving next /\ Reactor.action next == Driver.ReceiveTls)}) =
  response_action_requires_application before prior live;
  Snapshot.capture_agrees prior live;
  let Reactor.Established connection = before in
  let Reactor.ApplicationHistory trace _ = prior in
  App.reachable_application_driver trace;
  let result = parser_report report.parse_result in
  let selection = parsed_selection report.parse_result in
  let (| next, step |) = Reactor.observe_live_parse #now #connection prior at report.offered_request result in
  let view = Snapshot.after_http_parse live selection in
  (match report.parse_result with
   | HttpRejected -> ()
   | HttpIncomplete | HttpIncompleteAtCapacity | HttpReply _ ->
       Snapshot.parsed_snapshot_agrees prior at live selection step);
  (| at, Reactor.Established next, step, view |)

type staged_response = {
  plaintext: option (S.seq U8.t);
  seal_word: option U32.t;
  seal_ok: bool;
  sent_before: nat;
  sent_after: nat;
  output: S.seq U8.t;
}

private let seal_word_matches (count:nat) (report:staged_response) : Tot bool =
  match report.seal_word with
  | None -> false
  | Some written ->
      report.seal_ok = (U32.v written = count + 22)

noextract let staged_response_matches (live:Snapshot.iteration) (report:staged_response) : prop =
  match live.reply with
  | None -> False
  | Some reply ->
      let remaining = Snapshot.response_remaining live in
      let count = if remaining <= 16384 then remaining else 16384 in
      let expected = S.slice (S.append reply.header reply.body) live.sent (live.sent + count) in
      seal_word_matches count report /\ report.plaintext == Some expected /\ report.sent_before == live.sent /\
      (if report.seal_ok then
         report.sent_after == live.sent + count /\ S.length report.output == count + 22
       else report.sent_after == live.sent /\ report.output == live.queued)

noextract let check_staged_response (live:Snapshot.iteration) (report:staged_response)
  : Tot (matched:bool{matched ==> staged_response_matches live report}) =
  match live.reply, report.plaintext with
  | Some reply, Some plaintext ->
      let remaining = Snapshot.response_remaining live in
      let count = if remaining <= 16384 then remaining else 16384 in
      let expected = S.slice (S.append reply.Snapshot.header reply.Snapshot.body) live.sent (live.sent + count) in
      seal_word_matches count report && same_bytes plaintext expected && report.sent_before = live.sent &&
      (if report.seal_ok then
         report.sent_after = live.sent + count && S.length report.output = count + 22
       else report.sent_after = live.sent && same_bytes report.output live.queued)
  | _, _ -> false

noextract type observe_response_seal =
  #now:nat -> before:Reactor.state{Reactor.driving before} -> prior:Reactor.observations now before ->
  live:Snapshot.iteration{Snapshot.agrees prior live /\
    Driver.next_action (Snapshot.capture live) true (Some? live.reply) == Driver.Respond /\
    0 < Snapshot.response_remaining live} ->
  GTot (at:nat{now <= at} & report:staged_response{staged_response_matches live report})

noextract let step_matches_seal (#at:nat) (#before #after:Reactor.state)
    (step:Reactor.transition at before after) (report:staged_response) : prop =
  match step with | Reactor.ApplicationStep App.Seal _ data -> data == report.output | _ -> False

noextract let apply_observed_response_seal_report
    (#now:nat) (before:Reactor.state{Reactor.driving before}) (prior:Reactor.observations now before)
    (live:Snapshot.iteration{Snapshot.agrees prior live /\
      Driver.next_action (Snapshot.capture live) true (Some? live.reply) == Driver.Respond /\
      0 < Snapshot.response_remaining live})
    (at:nat{now <= at}) (report:staged_response{staged_response_matches live report})
  : GTot (witness:observed_action prior{
      let (| time, next, step, view |) = witness in
      time == at /\ (Reactor.driving next <==> report.seal_ok) /\
      (if report.seal_ok then
        Reactor.action next == Driver.WriteTls /\ view.reply == live.reply /\
        step_matches_seal step report /\
        (let remaining = Snapshot.response_remaining live in
         let count = if remaining <= 16384 then remaining else 16384 in
         view.sent == live.sent + count /\ S.length view.queued == count + 22)
      else drops_native_action step /\ (Reactor.socket next).position == Hs.Removed /\ view == live)}) =
  response_action_requires_application before prior live;
  Snapshot.capture_agrees prior live;
  let Reactor.Established connection = before in
  let Some selected = live.reply in
  let plaintext = Snapshot.response_chunk_for_snapshot #now #connection prior live selected in
  assert (report.plaintext == Some plaintext);
  if report.seal_ok then (
    let (| next, step |) = Reactor.observe_live_seal #now #connection prior at plaintext report.output in
    Snapshot.sealed_snapshot_agrees prior at live (S.length plaintext) report.output step;
    let view = Snapshot.after_successful_seal live (S.length plaintext) report.output in
    assert (view.sent == report.sent_after /\ view.queued == report.output);
    Snapshot.capture_agrees (Reactor.advance prior at step) view;
    (| at, Reactor.Established next, step, view |)
  ) else (
    let (| next, step, _ |) = finish_application_failure #now #connection prior at live Driver.Respond in
    (| at, Reactor.Established next, step, live |)
  )

noextract let apply_observed_response_seal (seal:observe_response_seal)
    (#now:nat) (before:Reactor.state{Reactor.driving before}) (prior:Reactor.observations now before)
    (live:Snapshot.iteration{Snapshot.agrees prior live /\
      Driver.next_action (Snapshot.capture live) true (Some? live.reply) == Driver.Respond /\
      0 < Snapshot.response_remaining live})
  : GTot (witness:observed_action prior{
      let (| _, next, _, view |) = witness in
      if Reactor.driving next then
        Reactor.action next == Driver.WriteTls /\ view.reply == live.reply /\
        (let remaining = Snapshot.response_remaining live in
         let count = if remaining <= 16384 then remaining else 16384 in
         view.sent == live.sent + count /\ S.length view.queued == count + 22)
      else (Reactor.socket next).position == Hs.Removed /\ view == live}) =
  let (| at, report |) = seal before prior live in
  apply_observed_response_seal_report before prior live at report

let half_close_outcome (registered:Events.socket_interest) (shutdown_ok registered_ok:bool)
  : Tot Reactor.dispatch_outcome =
  if not shutdown_ok then Reactor.DriveFailed
  else if registered = Events.WatchRead then Reactor.InterestUnchanged
  else if registered_ok then Reactor.InterestChanged Events.WatchRead
  else Reactor.RegistrationFailed Events.WatchRead

let after_half_close (live:Snapshot.iteration) (shutdown_ok registered_ok:bool) : Tot Snapshot.iteration =
  if shutdown_ok && registered_ok then {live with registered = Events.WatchRead} else live

private let half_close_preserves_view
    (#earlier:nat) (#before:Reactor.state{Reactor.driving before}) (#after:Reactor.state)
    (prior:Reactor.observations earlier before) (at:nat{earlier <= at})
    (live:Snapshot.iteration{Snapshot.agrees prior live}) (shutdown_ok registered_ok:bool)
    (step:Reactor.transition at before after{
      Reactor.transport_event step == Some (Hs.HalfClose shutdown_ok registered_ok) /\
      Reactor.pending_wire (Reactor.advance prior at step) == live.wire})
  : Lemma (ensures
      Snapshot.agrees (Reactor.advance prior at step) (after_half_close live shutdown_ok registered_ok) /\
      (Reactor.socket after).last_activity == (if shutdown_ok then at else (Reactor.socket before).last_activity) /\
      Reactor.discarded_wire (Reactor.advance prior at step) == Reactor.discarded_wire prior) =
  Reactor.advance_updates_receive_gate prior at step;
  let seen = Reactor.advance prior at step in
  match step with
  | Reactor.HandshakeStep _ next _ ->
      let Reactor.Handshaking initial = before in
      let Reactor.HandshakeHistory trace _ = prior in
      Hs.reachable_handshake_has_no_http_work trace;
      Hs.half_close_outcome initial next at shutdown_ok registered_ok;
      S.lemma_empty live.queued;
      S.lemma_empty (Reactor.queued_wire seen);
      assert (Snapshot.agrees seen (after_half_close live shutdown_ok registered_ok))
  | Reactor.ApplicationStep _ next _ ->
      let Reactor.Established initial = before in
      let Reactor.ApplicationHistory trace _ = prior in
      App.reachable_application_driver trace;
      Hs.half_close_outcome initial.socket next.socket at shutdown_ok registered_ok;
      S.lemma_empty live.queued;
      S.lemma_empty (Reactor.queued_wire seen);
      assert (Snapshot.agrees seen (after_half_close live shutdown_ok registered_ok))

(* A successful shutdown fixes the linger deadline. A later failure to
   register read interest still keeps the shutdown in the byte history. *)
noextract let finish_half_close
    (#earlier:nat) (#before:Reactor.state{Reactor.driving before})
    (prior:Reactor.observations earlier before) (at:nat{earlier <= at})
    (live:Snapshot.iteration{Snapshot.agrees prior live /\
      Driver.next_action (Snapshot.capture live) true (Some? live.reply) == Driver.Linger})
    (shutdown_ok registered_ok:bool)
  : GTot (after:Reactor.state{(Reactor.socket after).position ==
        (if shutdown_ok && (live.registered = Events.WatchRead || registered_ok) then Hs.Lingering else Hs.Removed) /\
        (Reactor.socket after).last_activity == (if shutdown_ok then at else (Reactor.socket before).last_activity)} &
      step:Reactor.transition at before after{
        Reactor.transport_event step == Some (Hs.HalfClose shutdown_ok registered_ok) /\
        (let seen = Reactor.advance prior at step in
         Snapshot.agrees seen (after_half_close live shutdown_ok registered_ok) /\
         Reactor.written_wire seen == Reactor.written_wire prior /\
         Reactor.discarded_wire seen == Reactor.discarded_wire prior)} &
      outcome:Reactor.dispatch_outcome{outcome == half_close_outcome live.registered shutdown_ok registered_ok /\
        Reactor.retained_interest live.registered outcome ==
          (if Hs.Lingering? (Reactor.socket after).position then Some Events.WatchRead else None)}) =
  Snapshot.capture_agrees prior live;
  let (| after, step |) = Reactor.observe_live_half_close prior at shutdown_ok registered_ok in
  half_close_preserves_view prior at live shutdown_ok registered_ok step;
  Reactor.driving_uses_selected_action step;
  let wake : Reactor.wake_steps prior at after (Reactor.advance prior at step) =
    Reactor.Continue at after step (Reactor.Parked ()) in
  let outcome = Reactor.completed_drive_outcome #earlier #before #prior wake in
  (| after, step, outcome |)

type retirement_result =
  | RetiredKeepAlive
  | RetiredClose of (option Snapshot.local_close_bytes)

let retirement_uses_a_complete_drained_reply
    (#now:nat) (before:Reactor.state{Reactor.driving before}) (prior:Reactor.observations now before)
    (live:Snapshot.iteration{Snapshot.agrees prior live /\ Snapshot.response_remaining live == 0 /\
      Driver.next_action (Snapshot.capture live) true (Some? live.reply) == Driver.Respond})
  : Lemma (ensures live.queued == S.empty /\ not live.closing /\
      (match live.reply with
       | Some reply -> live.sent == Snapshot.response_length reply /\ reply.consumed <= S.length live.request
       | None -> False)) =
  response_action_requires_application before prior live;
  Snapshot.capture_agrees prior live;
  let Reactor.ApplicationHistory trace _ = prior in
  App.reachable_application_driver trace;
  S.lemma_empty live.queued

type retired_reply = {
  consumed: nat;
  pending_request: S.seq U8.t;
  sent_after: nat;
  reply_active: bool;
  retirement: retirement_result;
  completion: option Reactor.dispatch_outcome;
}

noextract let retired_reply_matches (live:Snapshot.iteration) (report:retired_reply) : prop =
  match live.reply with
  | None -> False
  | Some reply ->
      reply.consumed <= S.length live.request /\ report.consumed == reply.consumed /\
      report.sent_after == 0 /\ not report.reply_active /\
      (match report.retirement with
       | RetiredKeepAlive -> not reply.close /\ report.completion == None /\
           report.pending_request == S.slice live.request reply.consumed (S.length live.request)
       | RetiredClose output -> reply.close /\ report.pending_request == live.request /\
           report.completion == (if Some? output then None else Some Reactor.DriveFailed))

noextract let check_retired_reply (live:Snapshot.iteration) (report:retired_reply)
  : Tot (matched:bool{matched ==> retired_reply_matches live report}) =
  match live.reply with
  | None -> false
  | Some reply ->
      let length = S.length live.request in
      if reply.consumed <= length && report.consumed = reply.consumed &&
         report.sent_after = 0 && not report.reply_active then
        match report.retirement with
        | RetiredKeepAlive ->
            not reply.close && None? report.completion &&
            same_bytes report.pending_request (S.slice live.request reply.consumed length)
        | RetiredClose output ->
            reply.close && same_bytes report.pending_request live.request &&
            report.completion = (if Some? output then None else Some Reactor.DriveFailed)
      else false

type retirement_status =
  | RetirementPending
  | RetirementFailed
  | KeptAlive
  | ClosingResponse

type close_observation = {
  close_word: option U32.t;
  returned_length: option nat;
  close_output: S.seq U8.t;
}

let valid_close_word (plaintext:bool) (written:U32.t) : Tot bool =
  if plaintext then written = 7ul else written = 0ul || written = 24ul

(* A close observation is present on a TLS retirement even when the native
   call failed or succeeded with zero output. *)
type retirement_callback = {
  retired_consumed: nat;
  pending_after: S.seq U8.t;
  cursor_after: nat;
  active_after: bool;
  status: retirement_status;
  close_report: option close_observation;
}

private let reported_retirement (sample:retirement_callback) (retirement:retirement_result) : prop =
  match sample.status, sample.close_report, retirement with
  | KeptAlive, None, RetiredKeepAlive -> True
  | ClosingResponse, Some close, RetiredClose output ->
      (match close.close_word, close.returned_length, output with
       | Some word, None, None -> not (valid_close_word false word) /\ S.length close.close_output == 0
       | Some word, Some length, Some bytes ->
           valid_close_word false word /\ U32.v word == length /\
           length == S.length close.close_output /\ bytes == close.close_output
       | _, _, _ -> False)
  | _, _, _ -> False

noextract let retirement_from_callback (sample:retirement_callback)
  : Tot (result:option retired_reply{
      match result with
      | None -> True
      | Some report ->
          report.consumed == sample.retired_consumed /\ report.pending_request == sample.pending_after /\
          report.sent_after == sample.cursor_after /\ report.reply_active == sample.active_after /\
          reported_retirement sample report.retirement}) =
  let disposition : parsed:option retirement_result{
    match parsed with | None -> True | Some retirement -> reported_retirement sample retirement} =
    match sample.status, sample.close_report with
    | KeptAlive, None -> Some RetiredKeepAlive
    | ClosingResponse, Some {close_word = Some word; returned_length; close_output} ->
        let size = S.length close_output in
        (match returned_length with
         | None -> if size = 0 && not (valid_close_word false word) then Some (RetiredClose None) else None
         | Some length ->
             if U32.v word = length && length = size && valid_close_word false word then
               Some (RetiredClose (Some close_output))
             else None)
    | _, _ -> None in
  match disposition with
  | None -> None
  | Some retirement ->
      let completion =
        match retirement with | RetiredClose None -> Some Reactor.DriveFailed | _ -> None in
      Some {consumed = sample.retired_consumed; pending_request = sample.pending_after;
        sent_after = sample.cursor_after; reply_active = sample.active_after; retirement; completion}

noextract let retirement_callback_agrees (live:Snapshot.iteration) (sample:retirement_callback) : prop =
  match retirement_from_callback sample with
  | None -> False
  | Some decoded -> retired_reply_matches live decoded

noextract type observe_retirement =
  #now:nat -> before:Reactor.state{Reactor.driving before} -> prior:Reactor.observations now before ->
  live:Snapshot.iteration{Snapshot.agrees prior live /\ Snapshot.response_remaining live == 0 /\
    Driver.next_action (Snapshot.capture live) true (Some? live.reply) == Driver.Respond} ->
  GTot (at:nat{now <= at} & report:retired_reply{retired_reply_matches live report})

noextract let step_matches_close (#at:nat) (#before #after:Reactor.state)
    (step:Reactor.transition at before after) (report:retired_reply) : prop =
  match step with
  | Reactor.ApplicationStep event _ data ->
      (match report.retirement with
       | RetiredClose (Some output) -> event == Snapshot.local_close_event (Some output) /\ data == output
       | _ -> False)
  | _ -> False

noextract let apply_observed_retirement
    (#now:nat) (before:Reactor.state{Reactor.driving before}) (prior:Reactor.observations now before)
    (live:Snapshot.iteration{Snapshot.agrees prior live /\ Snapshot.response_remaining live == 0 /\
      Driver.next_action (Snapshot.capture live) true (Some? live.reply) == Driver.Respond})
    (at:nat{now <= at}) (report:retired_reply{retired_reply_matches live report})
  : GTot (witness:observed_action prior{
      let (| observed_at, next, step, view |) = witness in
      observed_at == at /\ view.request == report.pending_request /\ view.reply == None /\ view.sent == 0 /\
      Reactor.written_wire (Reactor.advance prior observed_at step) == Reactor.written_wire prior /\
      (match report.retirement with
       | RetiredKeepAlive -> frames_native_action step /\ Reactor.driving next /\ not view.closing /\
           Reactor.action next == (if S.length view.request = 0 then Driver.ReceiveTls else Driver.ParseRequest)
       | RetiredClose None -> drops_native_action step /\ (Reactor.socket next).position == Hs.Removed /\ view.queued == S.empty
       | RetiredClose (Some output) -> Reactor.driving next /\ view.closing /\ view.queued == output /\
           step_matches_close step report /\
           Reactor.action next == (if S.length output = 0 then Driver.Linger else Driver.WriteTls))}) =
  response_action_requires_application before prior live;
  Snapshot.capture_agrees prior live;
  let Reactor.Established connection = before in
  let Some reply = live.reply in
  match report.retirement with
  | RetiredKeepAlive ->
      let (| next, step |) = Snapshot.advance_live_keep_alive_retirement #now #connection prior at live reply in
      let view = Snapshot.after_keep_alive_retirement live reply.consumed in
      Snapshot.capture_agrees (Reactor.advance prior at step) view;
      (| at, Reactor.Established next, step, view |)
  | RetiredClose output ->
      let (| next, step |) = Snapshot.advance_live_local_close #now #connection prior at live reply output in
      (| at, Reactor.Established next, step, Snapshot.after_local_close live output |)

type observed_half_close = {
  shutdown_ok: bool;
  lingering: bool;
  last_activity: nat;
  completion: Reactor.dispatch_outcome;
}

private let shutdown_registration_accepted (report:observed_half_close) : Tot bool =
  report.completion = Reactor.InterestChanged Events.WatchRead

noextract let observed_half_close_matches (before:Reactor.state) (at:nat) (live:Snapshot.iteration)
    (report:observed_half_close) : prop =
  report.lingering == report.shutdown_ok /\
  report.last_activity == (if report.shutdown_ok then at else (Reactor.socket before).last_activity) /\
  report.completion == half_close_outcome live.registered report.shutdown_ok (shutdown_registration_accepted report)

noextract type observe_half_close =
  #now:nat -> before:Reactor.state{Reactor.driving before} -> prior:Reactor.observations now before ->
  live:Snapshot.iteration{Snapshot.agrees prior live /\
    Driver.next_action (Snapshot.capture live) true (Some? live.reply) == Driver.Linger} ->
  GTot (at:nat{now <= at} & report:observed_half_close{observed_half_close_matches before at live report})

let half_close_uses_a_drained_terminal_queue
    (#now:nat) (before:Reactor.state{Reactor.driving before}) (prior:Reactor.observations now before)
    (live:Snapshot.iteration{Snapshot.agrees prior live /\
      Driver.next_action (Snapshot.capture live) true (Some? live.reply) == Driver.Linger})
  : Lemma (ensures live.queued == S.empty /\ live.closing /\ live.reply == None) =
  Snapshot.capture_agrees prior live;
  (match prior with
   | Reactor.HandshakeHistory trace _ -> Hs.reachable_handshake_has_no_http_work trace
   | Reactor.ApplicationHistory trace _ -> App.reachable_application_driver trace);
  S.lemma_empty live.queued

noextract let apply_observed_half_close
    (#now:nat) (before:Reactor.state{Reactor.driving before}) (prior:Reactor.observations now before)
    (live:Snapshot.iteration{Snapshot.agrees prior live /\
      Driver.next_action (Snapshot.capture live) true (Some? live.reply) == Driver.Linger})
    (at:nat{now <= at}) (report:observed_half_close{observed_half_close_matches before at live report})
  : GTot (witness:observed_action prior{
      let (| observed_at, next, step, view |) = witness in
      observed_at == at /\ (Reactor.socket next).last_activity == report.last_activity /\
      frames_native_action step /\
      Reactor.written_wire (Reactor.advance prior observed_at step) == Reactor.written_wire prior /\
      (match Reactor.retained_interest live.registered report.completion with
       | None -> (Reactor.socket next).position == Hs.Removed
       | Some interest -> (Reactor.socket next).position == Hs.Lingering /\
          interest == Events.WatchRead /\ view.registered == interest)}) =
  let registered_ok = shutdown_registration_accepted report in
  let (| next, step, outcome |) = finish_half_close prior at live report.shutdown_ok registered_ok in
  assert (outcome == report.completion);
  let view = after_half_close live report.shutdown_ok registered_ok in
  (| at, next, step, view |)

(* Every operation contributes one guarded step. In particular, ciphertext
   staged by a receive is offered by the very next write step. *)
noextract let rec run_observed_actions (write:observe_queued_write) (receive:observe_receive)
    (parse:observe_http_parse) (seal:observe_response_seal)
    (retire:observe_retirement) (close:observe_half_close)
    (#now:nat) (before:Reactor.state{Reactor.driving before}) (prior:Reactor.observations now before)
    (live:Snapshot.iteration{Snapshot.agrees prior live})
  : GTot (observed_wake prior)
      (decreases %[(Snapshot.capture live).wire_pending; (Snapshot.capture live).request_pending;
        Driver.phase_rank (Snapshot.capture live).mode; (Snapshot.capture live).response_remaining;
        (Snapshot.capture live).output_pending]) =
  let (| at, next, step, next_view |) =
    match Driver.next_action (Snapshot.capture live) true (Some? live.reply) with
    | Driver.WriteTls -> apply_observed_write write before prior live
    | Driver.ReceiveTls ->
        Snapshot.receive_snapshot_has_abi_counts prior live;
        let (| receive_at, report |) = receive before prior live in
        apply_observed_receive before prior live receive_at report
    | Driver.ParseRequest ->
        let (| parse_at, report |) = parse before prior live in
        apply_observed_http_parse before prior live parse_at report
    | Driver.Respond ->
        if Snapshot.response_remaining live > 0 then apply_observed_response_seal seal before prior live
        else (
          retirement_uses_a_complete_drained_reply before prior live;
          let (| retired_at, report |) = retire before prior live in
          apply_observed_retirement before prior live retired_at report)
    | Driver.Linger ->
        half_close_uses_a_drained_terminal_queue before prior live;
        let (| closed_at, report |) = close before prior live in
        apply_observed_half_close before prior live closed_at report
    | Driver.WaitRead -> assert False; FStar.Pervasives.false_elim () in
  let seen = Reactor.advance prior at step in
  Reactor.driving_uses_selected_action step;
  if Reactor.driving next then (
    Snapshot.continuing_capture_decreases prior at step live next_view;
    let (| later, after, final_seen, remaining, (| reports, final_view |) |) =
      run_observed_actions write receive parse seal retire close next seen next_view in
    (| later, after, final_seen, Reactor.Continue at next step remaining, (| live :: reports, final_view |) |)
  ) else (| at, next, seen, Reactor.Continue at next step (Reactor.Parked ()), (| [live], next_view |) |)

(* All guarded actions use the old registration. The retained connection
   supplies its next observation after the final registration result. *)
noextract let complete_live_dispatch
    (write:observe_queued_write) (receive:observe_receive)
    (parse:observe_http_parse) (seal:observe_response_seal)
    (retire:observe_retirement) (close:observe_half_close)
    (#earlier:nat) (#before:Reactor.state{parked before})
    (#prior:Reactor.observations earlier before) (history:Reactor.poll_history prior)
    (at:nat{earlier <= at}) (initial:boundary_view{boundary_agrees prior initial})
    (ready:Events.socket_readiness)
    (report:option wake_read{wake_read_matches prior initial at ready report})
  : GTot (later:nat{at <= later} & after:Reactor.state{not (Reactor.driving after)} & seen:Reactor.observations later after &
      outcome:Reactor.dispatch_outcome{Reactor.matches_readiness initial.connection.registered ready outcome} &
      (retained:option boundary_view{
         (match retained with
          | None -> (Reactor.socket after).position == Hs.Removed /\
              Reactor.retained_interest initial.connection.registered outcome == None
          | Some view -> boundary_agrees seen view /\
              view.connection.aes_enabled == initial.connection.aes_enabled /\
              (Some? initial.connection.suite ==> view.connection.suite == initial.connection.suite) /\
              Reactor.retained_interest initial.connection.registered outcome == Some view.connection.registered)} &
       Reactor.poll_history seen)) =
  let transfer = bind_wake_read prior initial at ready report in
  let (| resumed, first, _ |) = begin_readiness prior at initial.connection ready transfer in
  let starting = Reactor.advance prior at first in
  let view = after_readiness before initial.connection ready transfer in
  let observed : observed_wake starting =
    if Reactor.driving resumed then run_observed_actions write receive parse seal retire close resumed starting view
    else (| at, resumed, starting, Reactor.Parked (), (| [], view |) |) in
  let (| later, after, seen, wake, (| reports, final_view |) |) = observed in
  Reactor.step_keeps_cipher_selection prior at first;
  Reactor.wake_keeps_cipher_selection wake;
  let (| outcome, next_history |) = finish_readiness history at ready transfer first wake reports in
  let retained =
    if parked after then Some (capture_boundary seen final_view)
    else (
      (match seen with
       | Reactor.HandshakeHistory _ _ -> ()
       | Reactor.ApplicationHistory trace _ -> App.reachable_application_driver trace);
      None
    ) in
  (| later, after, seen, outcome, (| retained, next_history |) |)

(* The closing request remains buffered for teardown after retirement.
   A failed close call produces no queued alert and ends the wake. *)
noextract let finish_failed_local_close
    (#earlier:nat) (#before:App.connection{Reactor.driving (Reactor.Established before)})
    (prior:Reactor.observations earlier (Reactor.Established before)) (at:nat{earlier <= at})
    (live:Snapshot.iteration{Snapshot.agrees prior live /\ Snapshot.response_remaining live == 0 /\
      Driver.next_action (Snapshot.capture live) true (Some? live.reply) == Driver.Respond})
    (reply:Snapshot.reply_view{live.reply == Some reply /\ reply.close})
  : GTot (after:App.connection{after.socket.position == Hs.Removed /\ after.active_reply == None} &
      step:Reactor.transition at (Reactor.Established before) (Reactor.Established after){
        step == Reactor.ApplicationStep (App.RetireAndClose App.CloseFailed) after S.empty /\
        (let seen = Reactor.advance prior at step in
         Snapshot.agrees seen (Snapshot.after_local_close live None) /\
         Reactor.written_wire seen == Reactor.written_wire prior)} &
      outcome:Reactor.dispatch_outcome{outcome == Reactor.DriveFailed}) =
  let (| after, step |) = Snapshot.advance_live_local_close prior at live reply None in
  Reactor.driving_uses_selected_action step;
  let wake : Reactor.wake_steps prior at (Reactor.Established after) (Reactor.advance prior at step) =
    Reactor.Continue at (Reactor.Established after) step (Reactor.Parked ()) in
  let outcome = Reactor.completed_drive_outcome #earlier #(Reactor.Established before) #prior wake in
  (| after, step, outcome |)

let lifetime_position (before:Reactor.state) (at:nat) (stop:bool) : Tot Hs.driver_position =
  let socket = Reactor.socket before in
  let phase = if Hs.Lingering? socket.position then Events.Lingering else Events.Active in
  if stop || at > socket.last_activity + Events.idle_timeout phase then Hs.Removed else socket.position

let lifetime_event (stop:bool) : Tot Hs.event = if stop then Hs.StopServer else Hs.Sweep

noextract let apply_lifetime_event
    (#earlier:nat) (#before:Reactor.state{parked before})
    (#prior:Reactor.observations earlier before) (history:Reactor.poll_history prior) (at:nat{earlier <= at})
    (live:Snapshot.iteration{Snapshot.agrees prior live}) (stop:bool)
  : GTot (after:Reactor.state{not (Reactor.driving after) /\
        (Reactor.socket after).position == lifetime_position before at stop} &
      step:Reactor.transition at before after{
        Reactor.transport_event step == Some (lifetime_event stop) /\
        Reactor.observation_bytes step == S.empty /\
        (Reactor.socket after).last_activity == (Reactor.socket before).last_activity /\
        (let seen = Reactor.advance prior at step in
         Snapshot.agrees seen live /\ Reactor.written_wire seen == Reactor.written_wire prior /\
         Reactor.discarded_wire seen == Reactor.discarded_wire prior)} &
      extended:Reactor.poll_history (Reactor.advance prior at step){
        extended == Reactor.Poll history at step (Reactor.Parked ())}) =
  let event = lifetime_event stop in
  match prior with
  | Reactor.HandshakeHistory trace _ ->
      let Reactor.Handshaking initial = before in
      Hs.reachable_handshake_has_no_http_work trace;
      (match Hs.next initial at event with
       | Some after ->
           let step = Reactor.HandshakeStep #at #initial event after S.empty in
           Reactor.advance_updates_receive_gate prior at step;
           (| Reactor.handshake_destination after, step, Reactor.Poll history at step (Reactor.Parked ()) |)
       | None -> assert False; FStar.Pervasives.false_elim ())
  | Reactor.ApplicationHistory trace _ ->
      let Reactor.Established initial = before in
      App.reachable_application_driver trace;
      (match App.next initial at (App.Transport event) with
       | Some after ->
           let step = Reactor.ApplicationStep #at #initial (App.Transport event) after S.empty in
           Reactor.advance_updates_receive_gate prior at step;
           (| Reactor.Established after, step, Reactor.Poll history at step (Reactor.Parked ()) |)
       | None -> assert False; FStar.Pervasives.false_elim ())

(* Successful read registration precedes construction. Use the activity
   sample taken by that constructor as the origin of the socket history. *)
noextract let accept_registered_tls
    (#live:nat{live < 4096}) (#next:nat{next < 18446744073709551615}) (#ids:list nat)
    (slots:Events.connection_slots live) (reserved:Events.connection_ids next ids)
    (at:nat) (aes_enabled:bool)
    (native:State.state_bytes{native == State.initial_state (if aes_enabled then 1uy else 0uy)})
    (observed:boundary_view{
       observed.connection == {initial_view aes_enabled with native_phase = U8.v (S.index native (U32.v State.o_phase))} /\
       observed.last_activity == at /\ not observed.lingering})
  : GTot (id:nat{id == next /\ id > 0 /\ ~(L.memP id ids)} &
      Events.connection_slots (live + 1) & Events.connection_ids (next + 1) (next :: ids) &
      (initial:boundary_view{initial == observed /\ boundary_agrees (Reactor.accepted at aes_enabled) initial /\
        State.stored_trlen native == 0 /\
        S.index native (U32.v State.o_aesok) == (if aes_enabled then 1uy else 0uy)} &
       accepted:Reactor.poll_history (Reactor.accepted at aes_enabled){
         accepted == Reactor.Accept at aes_enabled})) =
  Events.connection_ids_are_fresh reserved;
  initial_view_agrees at aes_enabled;
  let zeroes = S.create 512 0uy in
  let aes_flag = if aes_enabled then 1uy else 0uy in
  let capability = U32.v State.o_aesok in
  S.lemma_index_upd1 zeroes capability aes_flag;
  S.lemma_index_upd2 zeroes capability aes_flag (U32.v State.o_phase);
  S.lemma_index_upd2 zeroes capability aes_flag 240;
  S.lemma_index_upd2 zeroes capability aes_flag 241;
  (| next, Events.AcceptConnection slots, Events.ReserveId reserved (next + 1),
     (| observed, Reactor.Accept at aes_enabled |) |)
