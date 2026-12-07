module Tls.ActionEpoch

module Accept = Tls.AcceptWake
module App = Tls.ApplicationDriver
module AppReceive = Tls.ApplicationReceiveEpoch
module Abi = Tls.ReceiveAbi
module B = LowStar.Buffer
module Driver = Tls.DriverProgress
module Epoch = Tls.ConnectionEpoch
module Events = Tls.ConnectionLifetime
module Gate = Tls.ReceiveGateEpoch
module Hs = Tls.HandshakeDriver
module HsReceive = Tls.HandshakeReceiveEpoch
module Http = Tls.HttpTrace
module Native = Tls.NativeReceive
module Poll = Tls.ReactorPoll
module PollEpoch = Tls.PollEpoch
module Prefix = Tls.RecordPrefix
module Reactor = Tls.Reactor
module Seq = FStar.Seq
module Snapshot = Tls.ReactorSnapshot
module State = Tls.State
module Trace = Tls.Trace
module U8 = FStar.UInt8
module U32 = FStar.UInt32
module U128 = FStar.UInt128
module Wake = Tls.WakeEpoch

#set-options "--fuel 2 --ifuel 1 --split_queries always --z3rlimit 350"

(* A socket operation, empty receive, or HTTP-only action frames the native TLS bytes.
   A failed output operation can retire the epoch when the driver removes the socket. *)
noextract let certify_framed_action
    (aes:bool) (#now:nat) (#before:Reactor.state{Reactor.driving before})
    (prior:Reactor.observations now before) (at:nat{now <= at}) (#after:Reactor.state)
    (step:Reactor.transition at before after{Poll.frames_native_action step})
    (stage:Epoch.epoch) (current:Epoch.invariant aes prior stage)
  : GTot (Epoch.step_report aes prior at step stage stage) =
  Reactor.driving_uses_selected_action step;
  match stage with
  | Epoch.Initial native ->
      let Epoch.BeforeFlight history = current in
      (match step with
       | Reactor.HandshakeStep (Hs.AwaitInput _) _ _ -> Epoch.InitialFrame native ()
       | _ ->
           Accept.initial_history_keeps_state aes history;
           let Reactor.HandshakeHistory trace _ = prior in
           Hs.reachable_handshake_has_no_http_work trace;
           (match step with
            | Reactor.HandshakeStep _ _ _ -> assert False
            | _ -> assert False);
           FStar.Pervasives.false_elim ())
  | Epoch.Waiting model native ->
      let Epoch.AfterFlight _ _ = current in
      let Reactor.HandshakeHistory _ _ = prior in
      (match step with
       | Reactor.HandshakeStep event _ _ ->
           (match event with
            | Hs.SocketWrite write _ -> (match write with | Hs.Retry | Hs.Transferred _ | Hs.IoFailed -> ())
            | Hs.HalfClose ok _ -> if ok then () else ()
            | Hs.AwaitInput _ -> ()
            | _ -> assert False);
           Epoch.WaitingFrame model native ()
       | _ -> assert False; FStar.Pervasives.false_elim ())
  | Epoch.HandshakeStopped model ->
      let Epoch.StoppedHandshake _ _ = current in
      (match step with
       | Reactor.HandshakeStep event _ _ ->
           (match event with
            | Hs.SocketWrite write _ -> (match write with | Hs.Retry | Hs.Transferred _ | Hs.IoFailed -> ())
            | Hs.HalfClose ok _ -> if ok then () else ()
            | Hs.AwaitInput _ -> ()
            | _ -> assert False);
           Epoch.StoppedTransport model ()
       | _ -> assert False; FStar.Pervasives.false_elim ())
  | Epoch.Application model snapshot ->
      let Epoch.Established _ _ _ = current in
      match step with
      | Reactor.ApplicationStep #_ #connection event next data ->
          (match snapshot with
           | Some native ->
               let report:Wake.application_report model prior at native step (Some native) =
                 Wake.RecordedApplication #model #now #before #prior #at #native #connection
                   event next data (Wake.Framed native) in
               Epoch.ApplicationStep model native (Some native) report (Gate.Unchanged ())
           | None -> assert False; FStar.Pervasives.false_elim ())
      | _ -> assert False; FStar.Pervasives.false_elim ()

(* The native result and its certificate use the same receive observation
   that supplies the next driver snapshot. *)
private noextract let receive_called_native (report:Poll.received_record) : Tot bool =
  match report.result with
  | Poll.HandshakeReceive (Some Hs.InputFailed) | Poll.ApplicationReceive (Some App.InputFailed) -> false
  | _ -> not (Poll.receive_has_empty_input report.result)

noextract type observe_certified_receive (aes:bool) =
  #now:nat -> before:Reactor.state{Reactor.driving before} -> prior:Reactor.observations now before ->
  live:Snapshot.iteration{Snapshot.agrees prior live /\ live.gate_open /\
    Driver.next_action (Snapshot.capture live) true (Some? live.reply) == Driver.ReceiveTls} ->
  stage:Epoch.epoch -> Epoch.invariant aes prior stage ->
  GTot (at:nat{now <= at} & report:Poll.received_record{Poll.received_record_matches before live report} &
    calls:Native.receive_call_reports{Some? calls.input_call <==> receive_called_native report} &
    final:Epoch.epoch &
    (let (| time, _, step, _ |) = Poll.apply_observed_receive before prior live at report in
     Epoch.step_report aes prior time step stage final))

noextract type seal_certificate (aes:bool) (#now:nat) (#before:Reactor.state)
    (prior:Reactor.observations now before) (report:Poll.staged_response)
    (observed:Poll.observed_action prior) (stage:Epoch.epoch) =
  (written:U32.t{U32.v written == Seq.length report.output} & final:Epoch.epoch &
    (let (| time, _, step, _ |) = observed in Epoch.step_report aes prior time step stage final))

noextract type certify_response_seal (aes:bool) =
  #now:nat -> before:Reactor.state{Reactor.driving before} -> prior:Reactor.observations now before ->
  live:Snapshot.iteration{Snapshot.agrees prior live /\ 0 < Snapshot.response_remaining live /\
    Driver.next_action (Snapshot.capture live) true (Some? live.reply) == Driver.Respond} ->
  at:nat{now <= at} -> report:Poll.staged_response{Poll.staged_response_matches live report /\ report.seal_ok} ->
  observed:Poll.observed_action prior{observed == Poll.apply_observed_response_seal_report before prior live at report} ->
  stage:Epoch.epoch -> Epoch.invariant aes prior stage ->
  GTot (seal_certificate aes prior report observed stage)

noextract type observe_seal_call =
  State.state_bytes -> Seq.seq U8.t -> Seq.seq U8.t -> GTot (option Abi.seal_call)

private noextract let certify_captured_seal (aes:bool) (measure:observe_seal_call)
    (#now:nat) (before:Reactor.state{Reactor.driving before}) (prior:Reactor.observations now before)
    (live:Snapshot.iteration{Snapshot.agrees prior live /\ 0 < Snapshot.response_remaining live /\
      Driver.next_action (Snapshot.capture live) true (Some? live.reply) == Driver.Respond})
    (at:nat{now <= at}) (report:Poll.staged_response{Poll.staged_response_matches live report /\ report.seal_ok})
    (observed:Poll.observed_action prior{observed == Poll.apply_observed_response_seal_report before prior live at report})
    (stage:Epoch.epoch) (current:Epoch.invariant aes prior stage)
  : GTot (option (seal_certificate aes prior report observed stage)) =
  match current with
  | Epoch.Established model (Some state) witness ->
      let Wake.Live _ _ _ history = witness in
      let Some plain = report.plaintext in
      (match measure state plain report.output with
       | None -> None
       | Some call ->
           let actual_state = B.as_seq call.seal_before call.seal_state in
           let actual_plain = B.as_seq call.seal_before call.seal_plain in
           let actual_output = Abi.seal_call_bytes call in
           if call.seal_word <> 0ul && report.seal_word = Some call.seal_word && Seq.eq state actual_state &&
              Seq.eq plain actual_plain && Seq.eq report.output actual_output then (
             Seq.lemma_eq_elim state actual_state;
             Seq.lemma_eq_elim plain actual_plain;
             Seq.lemma_eq_elim report.output actual_output;
             Trace.application_history_counts model history;
             let change = Wake.report_seal model (Reactor.pending_wire prior)
               call.seal_before call.seal_after call.seal_state call.seal_plain call.seal_out (U32.v call.seal_word) in
             let next_state = B.as_seq call.seal_after call.seal_state in
             let (| time, destination, step, _ |) = observed in
             let Reactor.ApplicationStep #_ #connection event next data = step in
             let recorded = Wake.RecordedApplication #model #now #before #prior #time #state #connection
               event next data change in
             let cert : seal_certificate aes prior report observed stage =
               (| call.seal_word, Epoch.Application model (Some next_state),
                 Epoch.ApplicationStep #aes #now #before #prior #time #destination #step
                   model state (Some next_state) recorded (Gate.Unchanged ()) |) in
             Some cert
           ) else None)
  | _ -> None

noextract type close_certificate (aes:bool) (#now:nat) (#before:Reactor.state)
    (prior:Reactor.observations now before) (report:Poll.retired_reply)
    (observed:Poll.observed_action prior) (stage:Epoch.epoch) =
  (written:U32.t{match report.retirement with
    | Poll.RetiredClose (Some output) -> U32.v written == Seq.length output
    | _ -> False} & final:Epoch.epoch &
    (let (| time, _, step, _ |) = observed in Epoch.step_report aes prior time step stage final))

noextract type certify_local_close (aes:bool) =
  #now:nat -> before:Reactor.state{Reactor.driving before} -> prior:Reactor.observations now before ->
  live:Snapshot.iteration{Snapshot.agrees prior live /\ Snapshot.response_remaining live == 0 /\
    Driver.next_action (Snapshot.capture live) true (Some? live.reply) == Driver.Respond} ->
  at:nat{now <= at} ->
  report:Poll.retired_reply{Poll.retired_reply_matches live report /\
    (match report.retirement with | Poll.RetiredClose (Some _) -> True | _ -> False)} ->
  observed:Poll.observed_action prior{observed == Poll.apply_observed_retirement before prior live at report} ->
  stage:Epoch.epoch -> Epoch.invariant aes prior stage ->
  GTot (close_certificate aes prior report observed stage)

noextract type observe_close_call =
  State.state_bytes -> Seq.seq U8.t -> GTot (option Abi.close_call)

(* A replay lookup can fail. Only the captured native state and emitted
   bytes of a matching call can extend the application epoch. *)
private noextract let certify_captured_close (aes:bool) (measure:observe_close_call)
    (#now:nat) (before:Reactor.state{Reactor.driving before}) (prior:Reactor.observations now before)
    (live:Snapshot.iteration{Snapshot.agrees prior live /\ Snapshot.response_remaining live == 0 /\
      Driver.next_action (Snapshot.capture live) true (Some? live.reply) == Driver.Respond})
    (at:nat{now <= at}) (report:Poll.retired_reply{Poll.retired_reply_matches live report /\
      (match report.retirement with | Poll.RetiredClose (Some _) -> True | _ -> False)})
    (observed:Poll.observed_action prior{observed == Poll.apply_observed_retirement before prior live at report})
    (stage:Epoch.epoch) (current:Epoch.invariant aes prior stage)
  : GTot (option (close_certificate aes prior report observed stage)) =
  match current with
  | Epoch.Established model (Some state) witness ->
      let Wake.Live _ _ _ history = witness in
      let Poll.RetiredClose (Some output) = report.retirement in
      (match measure state output with
       | None -> None
       | Some call ->
           let actual_state = B.as_seq call.close_before call.close_state in
           let actual_output = Abi.close_call_bytes call in
           if Seq.eq state actual_state && Seq.eq output actual_output then (
             Seq.lemma_eq_elim state actual_state;
             Seq.lemma_eq_elim output actual_output;
             Trace.application_history_counts model history;
             let written = U32.v call.close_word in
             let change = Wake.report_local_close model (Reactor.pending_wire prior)
               call.close_before call.close_after call.close_state call.close_output written in
             let next_state = B.as_seq call.close_after call.close_state in
             let (| time, destination, step, _ |) = observed in
             let Reactor.ApplicationStep #_ #connection event next data = step in
             let recorded = Wake.RecordedApplication #model #now #before #prior #time #state #connection
               event next data change in
             let cert : close_certificate aes prior report observed stage =
               (| call.close_word, Epoch.Application model (Some next_state),
                 Epoch.ApplicationStep #aes #now #before #prior #time #destination #step
                   model state (Some next_state) recorded (Gate.Unchanged ()) |) in
             Some cert
           ) else None)
  | _ -> None

noextract let framed_observation
    (aes:bool) (#now:nat) (#before:Reactor.state{Reactor.driving before})
    (prior:Reactor.observations now before) (stage:Epoch.epoch) (current:Epoch.invariant aes prior stage)
    (observed:Poll.observed_action prior{let (| _, _, step, _ |) = observed in Poll.frames_native_action step})
  : GTot (let (| at, _, step, _ |) = observed in Epoch.step_report aes prior at step stage stage) =
  let (| at, _, step, _ |) = observed in
  certify_framed_action aes prior at step stage current

noextract let dropped_observation
    (aes:bool) (#now:nat) (#before:Reactor.state{Reactor.driving before})
    (prior:Reactor.observations now before) (stage:Epoch.epoch) (current:Epoch.invariant aes prior stage)
    (observed:Poll.observed_action prior{let (| _, _, step, _ |) = observed in Poll.drops_native_action step})
  : GTot (final:Epoch.epoch & (let (| at, _, step, _ |) = observed in Epoch.step_report aes prior at step stage final)) =
  let (| at, destination, step, _ |) = observed in
  match current with
  | Epoch.BeforeFlight history ->
      Accept.initial_history_keeps_state aes history;
      assert False; FStar.Pervasives.false_elim ()
  | Epoch.AfterFlight _ _ ->
      let Reactor.HandshakeHistory _ _ = prior in
      assert False; FStar.Pervasives.false_elim ()
  | Epoch.StoppedHandshake _ _ -> assert False; FStar.Pervasives.false_elim ()
  | Epoch.Established model snapshot _ ->
      match step with
      | Reactor.ApplicationStep #_ #connection event next data ->
          (match snapshot with
           | Some native ->
               let report:Wake.application_report model prior at native step None =
                 Wake.RecordedApplication #model #now #before #prior #at #native #connection event next data
                   (Wake.Removed ()) in
               (| Epoch.Application model None,
                  Epoch.ApplicationStep #aes #now #before #prior #at #destination #step
                    model native None report (Gate.Unchanged ()) |)
           | None -> assert False; FStar.Pervasives.false_elim ())
      | _ -> assert False; FStar.Pervasives.false_elim ()

noextract type reported_transition (at:nat) (before:Reactor.state) =
  (after:Reactor.state & Reactor.transition at before after)

(* Each transition is determined by its event and exact byte contribution.
   These are the common fields in the native call proof and the poll decoder. *)
noextract let same_action_report (#at:nat) (#before:Reactor.state)
    (native decoded:reported_transition at before) : prop =
  let (| _, first |) = native in
  let (| _, second |) = decoded in
  match first with
  | Reactor.HandshakeStep event _ data ->
      (match second with
       | Reactor.HandshakeStep observed _ bytes -> event == observed /\ data == bytes
       | _ -> False)
  | Reactor.ApplicationStep event _ data ->
      (match second with
       | Reactor.ApplicationStep observed _ bytes -> event == observed /\ data == bytes
       | _ -> False)

private let equal_report_selects_same_transition (#at:nat) (#before:Reactor.state)
    (native decoded:reported_transition at before)
  : Lemma (requires same_action_report native decoded) (ensures native == decoded) =
  let (| _, first |) = native in
  let (| _, second |) = decoded in
  match first with
  | Reactor.HandshakeStep _ _ _ ->
      (match second with | Reactor.HandshakeStep _ _ _ -> () | _ -> assert False)
  | Reactor.ApplicationStep _ _ _ ->
      (match second with | Reactor.ApplicationStep _ _ _ -> () | _ -> assert False)

noextract let bind_native_certificate
    (aes:bool) (#now:nat) (#before:Reactor.state) (prior:Reactor.observations now before)
    (at:nat{now <= at})
    (observed:Poll.observed_action prior{let (| time, _, _, _ |) = observed in time == at})
    (native:reported_transition at before{
      let (| _, after, step, _ |) = observed in same_action_report native (| after, step |)})
    (#stage #final:Epoch.epoch)
    (certificate:(let (| _, step |) = native in Epoch.step_report aes prior at step stage final))
  : GTot (let (| at, _, step, _ |) = observed in Epoch.step_report aes prior at step stage final) =
  let (| _, after, step, _ |) = observed in
  equal_report_selects_same_transition native (| after, step |);
  certificate

noextract let bind_receive_certificate
    (aes:bool) (#now:nat) (before:Reactor.state{Reactor.driving before})
    (prior:Reactor.observations now before)
    (live:Snapshot.iteration{Snapshot.agrees prior live /\
      Driver.next_action (Snapshot.capture live) true (Some? live.reply) == Driver.ReceiveTls})
    (at:nat{now <= at}) (report:Poll.received_record{Poll.received_record_matches before live report})
    (native:reported_transition at before{let (| _, step |) = native in Poll.step_matches_receive step report})
    (#stage #final:Epoch.epoch)
    (certificate:(let (| _, step |) = native in Epoch.step_report aes prior at step stage final))
  : GTot (let (| time, _, step, _ |) = Poll.apply_observed_receive before prior live at report in
      Epoch.step_report aes prior time step stage final) =
  let observed = Poll.apply_observed_receive before prior live at report in
  let (| _, after, decoded, _ |) = observed in
  let (| _, step |) = native in
  (match step with
   | Reactor.HandshakeStep _ _ _ ->
       (match decoded with | Reactor.HandshakeStep _ _ _ -> () | _ -> assert False)
   | Reactor.ApplicationStep _ _ _ ->
       (match decoded with | Reactor.ApplicationStep _ _ _ -> () | _ -> assert False));
  assert (same_action_report native (| after, decoded |));
  bind_native_certificate aes prior at observed native certificate

noextract let bind_seal_certificate
    (aes:bool) (#now:nat) (before:Reactor.state{Reactor.driving before})
    (prior:Reactor.observations now before)
    (live:Snapshot.iteration{Snapshot.agrees prior live /\ 0 < Snapshot.response_remaining live /\
      Driver.next_action (Snapshot.capture live) true (Some? live.reply) == Driver.Respond})
    (at:nat{now <= at}) (report:Poll.staged_response{Poll.staged_response_matches live report /\ report.seal_ok})
    (native:reported_transition at before{let (| _, step |) = native in Poll.step_matches_seal step report})
    (#stage #final:Epoch.epoch)
    (certificate:(let (| _, step |) = native in Epoch.step_report aes prior at step stage final))
  : GTot (let (| time, _, step, _ |) = Poll.apply_observed_response_seal_report before prior live at report in
      Epoch.step_report aes prior time step stage final) =
  let observed = Poll.apply_observed_response_seal_report before prior live at report in
  let (| _, after, decoded, _ |) = observed in
  let (| _, step |) = native in
  let Reactor.ApplicationStep _ _ _ = step in
  let Reactor.ApplicationStep _ _ _ = decoded in
  assert (same_action_report native (| after, decoded |));
  bind_native_certificate aes prior at observed native certificate

noextract let bind_close_certificate
    (aes:bool) (#now:nat) (before:Reactor.state{Reactor.driving before})
    (prior:Reactor.observations now before)
    (live:Snapshot.iteration{Snapshot.agrees prior live /\ Snapshot.response_remaining live == 0 /\
      Driver.next_action (Snapshot.capture live) true (Some? live.reply) == Driver.Respond})
    (at:nat{now <= at})
    (report:Poll.retired_reply{Poll.retired_reply_matches live report /\
      (match report.retirement with | Poll.RetiredClose (Some _) -> True | _ -> False)})
    (native:reported_transition at before{let (| _, step |) = native in Poll.step_matches_close step report})
    (#stage #final:Epoch.epoch)
    (certificate:(let (| _, step |) = native in Epoch.step_report aes prior at step stage final))
  : GTot (let (| time, _, step, _ |) = Poll.apply_observed_retirement before prior live at report in
      Epoch.step_report aes prior time step stage final) =
  let observed = Poll.apply_observed_retirement before prior live at report in
  let (| _, after, decoded, _ |) = observed in
  let (| _, step |) = native in
  let Reactor.ApplicationStep _ _ _ = step in
  let Reactor.ApplicationStep _ _ _ = decoded in
  assert (same_action_report native (| after, decoded |));
  bind_native_certificate aes prior at observed native certificate

private let selected (live:Snapshot.iteration) : Tot Driver.drive_action =
  Driver.next_action (Snapshot.capture live) true (Some? live.reply)

type write_callback = {
  offered: Seq.seq U8.t;
  remaining: Seq.seq U8.t;
  transfer: Reactor.observed_transfer;
  write_activity: U128.t;
}

type half_close_callback = {
  requested: option Events.socket_interest;
  lingering: bool;
  shutdown_activity: U128.t;
}

let write_time (previous:nat) (sample:write_callback) : Tot nat =
  if Reactor.TransferBytes? sample.transfer then U128.v sample.write_activity else previous

let half_close_time (previous:nat) (sample:half_close_callback) : Tot nat =
  if Some? sample.requested then U128.v sample.shutdown_activity else previous

(* The operation callbacks precede registration. A positive write continues
   the driver; a yielding or failing write and a shutdown use the outcome
   from the wake's completion callback. *)
let write_from_callbacks (sample:write_callback) (completed:Reactor.dispatch_outcome)
  : Tot (report:Poll.queued_write{
      report.offered == sample.offered /\ report.remaining == sample.remaining /\
      report.transfer == sample.transfer /\ report.last_activity == U128.v sample.write_activity /\
      report.completion == (if Reactor.TransferBytes? sample.transfer then None else Some completed)}) =
  {Poll.offered = sample.offered; Poll.remaining = sample.remaining; Poll.transfer = sample.transfer;
   Poll.last_activity = U128.v sample.write_activity;
   Poll.completion = if Reactor.TransferBytes? sample.transfer then None else Some completed}

let half_close_from_callbacks (sample:half_close_callback) (completed:Reactor.dispatch_outcome)
  : Tot (report:Poll.observed_half_close{
      report.shutdown_ok == Some? sample.requested /\ report.lingering == sample.lingering /\
      report.last_activity == U128.v sample.shutdown_activity /\ report.completion == completed}) =
  {Poll.shutdown_ok = Some? sample.requested; Poll.lingering = sample.lingering;
   Poll.last_activity = U128.v sample.shutdown_activity; Poll.completion = completed}

type reply_selection = {
  consumed_head: nat;
  serialized_header_len: nat;
  body_start: nat;
  body_end: nat;
  closes_socket: bool;
}

let selected_reply_matches (returned:reply_selection) (header body:Seq.seq U8.t) (view:Snapshot.reply_view) : prop =
  view.consumed == returned.consumed_head /\ view.close == returned.closes_socket /\
  view.header == header /\ view.body == body /\ Seq.length header == returned.serialized_header_len /\
  returned.body_end == returned.body_start + Seq.length body

let reply_from_slices (returned:reply_selection) (header body:Seq.seq U8.t)
  : Tot (reply:option (view:Snapshot.reply_view{selected_reply_matches returned header body view})) =
  if 0 < returned.consumed_head && Seq.length header <= 4096 &&
     Seq.length header = returned.serialized_header_len &&
     returned.body_end = returned.body_start + Seq.length body then
    Some {Snapshot.consumed = returned.consumed_head; Snapshot.header = header;
      Snapshot.body = body; Snapshot.close = returned.closes_socket}
  else None

type parse_status =
  | IncompleteHead
  | FullIncompleteHead
  | InvalidInputSpan
  | ParserError
  | SelectedReply of reply_selection

type parse_callback = {
  input_span: option (Seq.seq U8.t);
  native_http: option Http.http_call_report;
  parse_status: parse_status;
  selected_spans: option (Seq.seq U8.t & Seq.seq U8.t);
}

private let matches_http_result_words (sample:parse_callback) (offered:Seq.seq U8.t)
    (call:Http.http_call_report) : Tot bool =
  let words = call.result_words in
  let status = Seq.index words 0 in
  let consumed = U32.v (Seq.index words 1) in
  let header_length = U32.v (Seq.index words 2) in
  let first = U32.v (Seq.index words 3) in
  let length = U32.v (Seq.index words 4) in
  let closes = Seq.index words 5 <> 0ul in
  let received = Seq.length offered in
  let valid = status = 1ul && 0 < consumed && consumed <= received &&
    header_length <= 4096 && first + length <= U32.v call.blob_length in
  U32.v call.request_length = received && received <= 8192 &&
  (match sample.parse_status with
   | IncompleteHead -> status = 0ul && received < 8192
   | FullIncompleteHead -> status = 0ul && received = 8192
   | InvalidInputSpan -> false
   | ParserError -> status <> 0ul && not valid
   | SelectedReply reply ->
       valid && reply.consumed_head = consumed && reply.serialized_header_len = header_length &&
       reply.body_start = first && reply.body_end = first + length && reply.closes_socket = closes)

noextract noeq type observe_http_call = {
  site: Http.http_site;
  measure: input:Seq.seq U8.t ->
    GTot (option (call:Http.measured_http_call{
      Http.http_call_site call == site /\ Http.http_offered_request call == input}));
}

noextract let matches_http_call (sample:parse_callback) (call:Http.measured_http_call) : prop =
  sample.input_span == Some (Http.http_offered_request call) /\
  sample.native_http == Some (Http.http_result_report call) /\
  sample.selected_spans == Http.http_selected_spans call

noextract let check_http_receipt (sample:parse_callback) (call:Http.measured_http_call)
  : GTot (matched:bool{matched ==> matches_http_call sample call}) =
  match sample.input_span with
  | None -> false
  | Some input ->
      let offered = Http.http_offered_request call in
      if Seq.eq input offered && sample.native_http = Some (Http.http_result_report call) &&
         sample.selected_spans = Http.http_selected_spans call then (
        Seq.lemma_eq_elim input offered;
        true
      ) else false

noextract noeq type http_parse_evidence (sample:parse_callback) =
  | MeasuredHttp : call:Http.measured_http_call{matches_http_call sample call} -> http_parse_evidence sample
  | RejectedHttp : checked:unit{ParserError? sample.parse_status \/ FullIncompleteHead? sample.parse_status} ->
      http_parse_evidence sample

private noextract let http_evidence_uses_site (#sample:parse_callback) (site:Http.http_site)
    (evidence:http_parse_evidence sample) : prop =
  match evidence with
  | MeasuredHttp call -> Http.http_call_site call == site
  | RejectedHttp _ -> True

private noextract let check_http_call (observe:observe_http_call) (sample:parse_callback)
  : GTot (option (evidence:http_parse_evidence sample{http_evidence_uses_site observe.site evidence})) =
  match sample.parse_status with
  | ParserError | FullIncompleteHead -> Some (RejectedHttp ())
  | InvalidInputSpan -> None
  | IncompleteHead | SelectedReply _ ->
      (match sample.input_span with
       | None -> None
       | Some input ->
           (match observe.measure input with
            | None -> None
            | Some call -> if check_http_receipt sample call then Some (MeasuredHttp call) else None))

private let parsed_selection_matches (sample:parse_callback) (result:Poll.http_parse_result) : prop =
  match sample.parse_status, sample.selected_spans, result with
  | IncompleteHead, None, Poll.HttpIncomplete
  | FullIncompleteHead, None, Poll.HttpIncompleteAtCapacity
  | ParserError, None, Poll.HttpRejected -> True
  | SelectedReply returned, Some (header, body), Poll.HttpReply view ->
      selected_reply_matches returned header body view
  | _, _, _ -> False

(* Keep the exact borrowed input and selected slices. Reject a missing or
   inconsistent slice before treating the result as a live HTTP step. *)
noextract let parse_from_callback (sample:parse_callback)
  : Tot (decoded:option Poll.parsed_request{
      match decoded with
      | None -> True
      | Some report -> sample.input_span == Some report.offered_request /\
          (match sample.native_http with
           | None -> False
           | Some call -> matches_http_result_words sample report.offered_request call) /\
          parsed_selection_matches sample report.parse_result}) =
  match sample.input_span, sample.native_http with
  | Some offered, Some call ->
    if matches_http_result_words sample offered call then
      let disposition : parsed:option Poll.http_parse_result{
        match parsed with | None -> True | Some result -> parsed_selection_matches sample result} =
        match sample.parse_status, sample.selected_spans with
        | IncompleteHead, None -> Some Poll.HttpIncomplete
        | FullIncompleteHead, None -> Some Poll.HttpIncompleteAtCapacity
        | ParserError, None -> Some Poll.HttpRejected
        | SelectedReply returned, Some (header, body) ->
            (match reply_from_slices returned header body with
             | Some reply -> Some (Poll.HttpReply reply)
             | None -> None)
        | _, _ -> None in
      match disposition with
      | None -> None
      | Some result -> Some {Poll.offered_request = offered; Poll.parse_result = result}
    else None
  | _, _ -> None

noextract let parse_callback_agrees (live:Snapshot.iteration) (sample:parse_callback) : prop =
  match parse_from_callback sample with
  | None -> False
  | Some parsed -> Poll.parsed_request_matches live parsed

type record_disposition =
  | ContinueRecord
  | FatalRecord
  | ShutdownRecord

type record_counts = {
  consumed_wire: nat;
  native_output: nat;
  delivered_bytes: nat;
  disposition: record_disposition;
}

type receive_outcome =
  | EmptyReceive
  | IncompleteReceive
  | Received : record_counts -> queued:nat -> receive_outcome
  | ReceiveFailed of (option record_counts)

type receive_callback = {
  input_phase: nat;
  next_phase: nat;
  input_suite: option U8.t;
  next_suite: option U8.t;
  initial_gate: bool;
  next_gate: bool;
  native_input: option Native.input_call_report;
  fallback_close_word: option U32.t;
  received: receive_outcome;
  wire_after: Seq.seq U8.t;
  request_after: Seq.seq U8.t;
  appended: Seq.seq U8.t;
  queued_output: Seq.seq U8.t;
  close_queued: bool;
}

private let decode_native_counts (call:Native.input_call_report) : Tot (option record_counts) =
  let consumed = U32.v call.consumed_word in
  let emitted = U32.v call.emitted_word in
  let delivered = U32.v call.delivered_word in
  let status = U32.v call.status_word in
  if call.wire_length > 16700 || call.application_capacity > 8192 ||
     consumed > call.wire_length || emitted > 20480 || delivered > call.application_capacity ||
     (call.kind = Native.HybridHello && delivered <> 0) ||
     status > 2 || (consumed = 0 && (emitted <> 0 || delivered <> 0 || status <> 0)) ||
     (status <> 0 && delivered <> 0) then None
  else Some {
    consumed_wire = consumed; native_output = emitted; delivered_bytes = delivered;
    disposition = if status = 0 then ContinueRecord else if status = 1 then FatalRecord else ShutdownRecord;
  }

let native_input_agrees (live:Snapshot.iteration) (sample:receive_callback) : Tot bool =
  let wire_length = Seq.length live.wire in
  match sample.native_input with
  | None ->
      (match sample.received with
       | EmptyReceive -> wire_length = 0
       | ReceiveFailed None -> live.native_phase = 0 && 0 < wire_length
       | _ -> false)
  | Some call ->
      0 < wire_length && call.wire_length = wire_length &&
      (call.kind = Native.Records || live.native_phase = 0) &&
      call.application_capacity + Seq.length live.request = 8192 &&
      (match decode_native_counts call with
       | None -> false
       | Some counts ->
           match sample.received with
           | IncompleteReceive -> counts.consumed_wire = 0
           | Received reported _ | ReceiveFailed (Some reported) ->
               0 < counts.consumed_wire && reported = counts
           | EmptyReceive | ReceiveFailed None -> false)

private let needs_fallback_close (counts:record_counts) : Tot bool =
  counts.disposition = ShutdownRecord && counts.native_output = 0

let fallback_close_agrees (sample:receive_callback) : Tot bool =
  let plaintext = sample.next_phase = 0 in
  match sample.received, sample.fallback_close_word with
  | Received counts queued, Some word ->
      needs_fallback_close counts && Poll.valid_close_word plaintext word && U32.v word = queued
  | Received counts _, None -> not (needs_fallback_close counts)
  | ReceiveFailed (Some counts), Some word ->
      needs_fallback_close counts && not (Poll.valid_close_word plaintext word)
  | ReceiveFailed (Some _), None -> false
  | _, word -> None? word

private let checked_receive_counts (counts:record_counts) (queued:nat) (result:Poll.receive_result) : prop =
  not (Poll.receive_has_empty_input result) /\
  (match result with
  | Poll.HandshakeReceive report ->
      counts.delivered_bytes == 0 /\ counts.consumed_wire == Snapshot.handshake_consumed report /\
      queued == Snapshot.handshake_emitted report
  | Poll.ApplicationReceive (Some (App.Delivered consumed appended)) ->
      counts.consumed_wire == consumed /\ counts.delivered_bytes == appended /\ queued == 0
  | Poll.ApplicationReceive (Some (App.Terminal consumed emitted)) ->
      counts.consumed_wire == consumed /\ counts.delivered_bytes == 0 /\ queued == emitted
  | _ -> False)

private let continuing_receive (sample:receive_callback)
    (counts:record_counts{0 < counts.consumed_wire}) (queued:nat{queued == counts.native_output})
  : Tot (decoded:option Poll.receive_result{
      match decoded with | None -> True | Some result -> checked_receive_counts counts queued result}) =
  if sample.input_phase = 2 then
    if queued = 0 then Some (Poll.ApplicationReceive (Some (App.Delivered counts.consumed_wire counts.delivered_bytes)))
    else None
  else if counts.delivered_bytes <> 0 then None
  else if sample.input_phase = 0 && sample.next_phase = 1 && 0 < queued then
    (match sample.next_suite with
     | Some suite ->
         if suite = 1uy || suite = 3uy then
           Some (Poll.HandshakeReceive (Some (Hs.ServerFlight counts.consumed_wire queued suite)))
         else None
     | None -> None)
  else if sample.input_phase = 1 && queued = 0 then
    if sample.next_phase = 1 && counts.consumed_wire = 6 then
      Some (Poll.HandshakeReceive (Some Hs.CompatibilityCcs))
    else if sample.next_phase = 2 then
      Some (Poll.HandshakeReceive (Some (Hs.ClientFinished counts.consumed_wire)))
    else None
  else None

private let receive_progress (sample:receive_callback) (counts:record_counts) (queued:nat)
  : Tot (decoded:option Poll.receive_result{
      match decoded with | None -> True | Some result -> checked_receive_counts counts queued result}) =
  if counts.consumed_wire = 0 || counts.native_output > 20480 || queued > 20480 ||
     Seq.length sample.appended <> counts.delivered_bytes || Seq.length sample.queued_output <> queued then None
  else
    let fallback = needs_fallback_close counts in
    let output_agrees =
      if fallback then
        if sample.next_phase = 0 then queued = 7 else queued = 0 || queued = 24
      else queued = counts.native_output in
    if not output_agrees then None
    else
      match counts.disposition with
      | ContinueRecord -> continuing_receive sample counts queued
      | FatalRecord | ShutdownRecord ->
          if counts.delivered_bytes <> 0 then None
          else if sample.input_phase = 2 then Some (Poll.ApplicationReceive (Some (App.Terminal counts.consumed_wire queued)))
          else Some (Poll.HandshakeReceive (Some (Hs.TerminalInput counts.consumed_wire queued)))

private let receive_result_matches (raw:receive_outcome) (result:Poll.receive_result) : prop =
  Poll.receive_has_empty_input result == EmptyReceive? raw /\
  (match raw, result with
  | EmptyReceive, Poll.ApplicationReceive None | EmptyReceive, Poll.HandshakeReceive None
  | IncompleteReceive, Poll.ApplicationReceive (Some App.NeedMore) | IncompleteReceive, Poll.HandshakeReceive (Some Hs.NeedMore)
  | ReceiveFailed None, Poll.ApplicationReceive (Some App.InputFailed) | ReceiveFailed None, Poll.HandshakeReceive (Some Hs.InputFailed) -> True
  | ReceiveFailed (Some record), Poll.ApplicationReceive (Some (App.ShutdownOutputFailed consumed))
  | ReceiveFailed (Some record), Poll.HandshakeReceive (Some (Hs.ShutdownOutputFailed consumed)) ->
      record.consumed_wire == consumed /\ record.native_output == 0 /\
      record.delivered_bytes == 0 /\ record.disposition == ShutdownRecord
  | Received counts queued, _ -> checked_receive_counts counts queued result
  | _, _ -> False)

private let receive_result_from_callback (sample:receive_callback)
  : Tot (decoded:option Poll.receive_result{
      match decoded with | None -> True | Some result -> receive_result_matches sample.received result}) =
  if sample.input_phase > 2 || sample.next_phase > 2 then None
  else
    let application = sample.input_phase = 2 in
    match sample.received with
    | EmptyReceive -> Some (if application then Poll.ApplicationReceive None else Poll.HandshakeReceive None)
    | IncompleteReceive ->
        Some (if application then Poll.ApplicationReceive (Some App.NeedMore) else Poll.HandshakeReceive (Some Hs.NeedMore))
    | ReceiveFailed None ->
        Some (if application then Poll.ApplicationReceive (Some App.InputFailed) else Poll.HandshakeReceive (Some Hs.InputFailed))
    | ReceiveFailed (Some counts) ->
        if 0 < counts.consumed_wire && counts.native_output = 0 && counts.delivered_bytes = 0 &&
           counts.disposition = ShutdownRecord then
          Some (if application then Poll.ApplicationReceive (Some (App.ShutdownOutputFailed counts.consumed_wire))
            else Poll.HandshakeReceive (Some (Hs.ShutdownOutputFailed counts.consumed_wire)))
        else None
    | Received counts queued -> receive_progress sample counts queued

(* A receive that needs another read or fails takes its outcome from the
   dispatch completion. A receive that progresses stays inside this wake. *)
noextract let receive_from_callback (sample:receive_callback) (completed:Reactor.dispatch_outcome)
  : Tot (decoded:option Poll.received_record{
      match decoded with
      | None -> True
      | Some report ->
          receive_result_matches sample.received report.result /\
          report.phase_before == sample.input_phase /\ report.phase_after == sample.next_phase /\
          report.suite_before == sample.input_suite /\ report.suite_after == sample.next_suite /\
          report.gate_open_before == sample.initial_gate /\ report.gate_open_after == sample.next_gate /\
          report.pending_wire == sample.wire_after /\ report.pending_request == sample.request_after /\
          report.application == sample.appended /\ report.output == sample.queued_output /\
          report.closing == sample.close_queued /\
          report.completion == (if Received? sample.received then None else Some completed)}) =
  match receive_result_from_callback sample with
  | None -> None
  | Some result -> Some {
      Poll.result = result;
      Poll.phase_before = sample.input_phase; Poll.phase_after = sample.next_phase;
      Poll.suite_before = sample.input_suite; Poll.suite_after = sample.next_suite;
      Poll.gate_open_before = sample.initial_gate; Poll.gate_open_after = sample.next_gate;
      Poll.pending_wire = sample.wire_after; Poll.pending_request = sample.request_after;
      Poll.application = sample.appended; Poll.output = sample.queued_output; Poll.closing = sample.close_queued;
      Poll.completion = if Received? sample.received then None else Some completed;
    }

noextract let receive_callback_agrees (before:Reactor.state) (live:Snapshot.iteration)
    (completed:Reactor.dispatch_outcome) (sample:receive_callback) : prop =
  native_input_agrees live sample /\ fallback_close_agrees sample /\
  (match receive_from_callback sample completed with
   | None -> False
   | Some report -> Poll.received_record_matches before live report)

type callback_report =
  | QueueReport of write_callback
  | ReceiveReport of receive_callback
  | ParseReport of parse_callback
  | SealReport of Poll.staged_response
  | RetirementReport of Poll.retirement_callback
  | ShutdownReport of half_close_callback

(* A transfer or shutdown that updates activity supplies the action's clock.
   If it leaves activity unchanged, the action reuses the preceding time. *)
noextract noeq type operation_sample (#now:nat)
    (before:Reactor.state{Reactor.driving before}) (live:Snapshot.iteration)
    (completed:Reactor.dispatch_outcome) =
  | WroteQueue :
      sample:write_callback{selected live == Driver.WriteTls /\ now <= write_time now sample /\
        Poll.queued_write_matches before (write_time now sample) live (write_from_callbacks sample completed)} ->
      operation_sample #now before live completed
  | ReceivedRecord :
      report:receive_callback{selected live == Driver.ReceiveTls /\ receive_callback_agrees before live completed report} ->
      operation_sample #now before live completed
  | ParsedRequest :
      report:parse_callback{selected live == Driver.ParseRequest /\ parse_callback_agrees live report} ->
      http_parse_evidence report ->
      operation_sample #now before live completed
  | StagedResponse :
      report:Poll.staged_response{selected live == Driver.Respond /\ 0 < Snapshot.response_remaining live /\
        Poll.staged_response_matches live report} ->
      operation_sample #now before live completed
  | RetiredResponse :
      report:Poll.retirement_callback{selected live == Driver.Respond /\ Snapshot.response_remaining live == 0 /\
        Poll.retirement_callback_agrees live report} ->
      operation_sample #now before live completed
  | HalfClosed :
      sample:half_close_callback{selected live == Driver.Linger /\ now <= half_close_time now sample /\
        (sample.requested == None \/ sample.requested == Some Events.WatchRead) /\
        Poll.observed_half_close_matches before (half_close_time now sample) live
          (half_close_from_callbacks sample completed)} ->
      operation_sample #now before live completed

noextract let operation_uses_http_site (#now:nat) (#before:Reactor.state{Reactor.driving before})
    (#live:Snapshot.iteration) (#completed:Reactor.dispatch_outcome) (site:Http.http_site)
    (sample:operation_sample #now before live completed) : prop =
  match sample with
  | ParsedRequest _ evidence -> http_evidence_uses_site site evidence
  | _ -> True

noextract let operation_time (#now:nat) (#before:Reactor.state{Reactor.driving before})
    (#live:Snapshot.iteration) (#completed:Reactor.dispatch_outcome)
    (sample:operation_sample #now before live completed) : Tot (at:nat{now <= at}) =
  match sample with
  | WroteQueue write -> write_time now write
  | HalfClosed shutdown -> half_close_time now shutdown
  | ReceivedRecord _ | ParsedRequest _ _ | StagedResponse _ | RetiredResponse _ -> now

(* The receive callback occurs before watch registration. Its completion
   is supplied once, at the end of the wake, just as for writes and shutdown. *)
noextract let callback_of_sample (#now:nat) (#before:Reactor.state{Reactor.driving before})
    (#live:Snapshot.iteration) (#completed:Reactor.dispatch_outcome)
    (sample:operation_sample #now before live completed) : Tot callback_report =
  match sample with
  | WroteQueue write -> QueueReport write
  | ReceivedRecord report -> ReceiveReport report
  | ParsedRequest report _ -> ParseReport report
  | StagedResponse report -> SealReport report
  | RetiredResponse report -> RetirementReport report
  | HalfClosed shutdown -> ShutdownReport shutdown

private noextract let check_queued_write (before:Reactor.state) (at:nat) (live:Snapshot.iteration)
    (report:Poll.queued_write)
  : Tot (valid:bool{valid ==> Poll.queued_write_matches before at live report}) =
  if Seq.eq report.offered live.queued then (
    Seq.lemma_eq_elim report.offered live.queued;
    match report.transfer with
    | Reactor.TransferSkipped -> false
    | Reactor.TransferBytes data ->
        let count = Seq.length data in
        if count <= Seq.length live.queued then
          let written = Seq.slice live.queued 0 count in
          let remaining = (Snapshot.after_positive_write live count).queued in
          if Seq.eq data written && Seq.eq report.remaining remaining then (
            Seq.lemma_eq_elim data written;
            Seq.lemma_eq_elim report.remaining remaining;
            report.last_activity = at && None? report.completion
          ) else false
        else false
    | Reactor.TransferRetry | Reactor.TransferError ->
        if Seq.eq report.remaining live.queued then (
          Seq.lemma_eq_elim report.remaining live.queued;
          report.last_activity = (Reactor.socket before).last_activity &&
          (if Reactor.TransferError? report.transfer then report.completion = Some Reactor.DriveFailed
           else if live.registered = Events.WatchWrite then report.completion = Some Reactor.InterestUnchanged
           else report.completion = Some (Reactor.InterestChanged Events.WatchWrite) ||
             report.completion = Some (Reactor.RegistrationFailed Events.WatchWrite))
        ) else false
  ) else false

noextract let check_parsed_request (live:Snapshot.iteration) (sample:parse_callback)
  : Tot (valid:bool{valid ==> parse_callback_agrees live sample}) =
  match parse_from_callback sample with
  | None -> false
  | Some parsed ->
      if Seq.eq parsed.offered_request live.request then (
        Seq.lemma_eq_elim parsed.offered_request live.request;
        match parsed.parse_result with
        | Poll.HttpIncomplete -> Seq.length live.request < 8192
        | Poll.HttpIncompleteAtCapacity -> Seq.length live.request = 8192
        | Poll.HttpRejected -> true
        | Poll.HttpReply reply -> reply.consumed <= Seq.length live.request
      ) else false

private noextract let check_half_close (before:Reactor.state) (at:nat) (live:Snapshot.iteration)
    (report:Poll.observed_half_close)
  : Tot (valid:bool{valid ==> Poll.observed_half_close_matches before at live report}) =
  let registered_ok = report.completion = Reactor.InterestChanged Events.WatchRead in
  report.lingering = report.shutdown_ok &&
  report.last_activity = (if report.shutdown_ok then at else (Reactor.socket before).last_activity) &&
  report.completion = Poll.half_close_outcome live.registered report.shutdown_ok registered_ok

noextract let check_operation_callback (#now:nat) (before:Reactor.state{Reactor.driving before})
    (live:Snapshot.iteration) (completed:Reactor.dispatch_outcome) (raw:callback_report)
    (http:observe_http_call)
  : GTot (option (sample:operation_sample #now before live completed{
      callback_of_sample sample == raw /\ operation_uses_http_site http.site sample})) =
  match raw with
  | QueueReport write ->
      let at = write_time now write in
      if selected live = Driver.WriteTls && now <= at &&
         check_queued_write before at live (write_from_callbacks write completed) then
        Some (WroteQueue write)
      else None
  | ReceiveReport received ->
      if selected live = Driver.ReceiveTls && native_input_agrees live received && fallback_close_agrees received then
        (match receive_from_callback received completed with
         | Some report ->
             if Poll.check_received_record before live report then Some (ReceivedRecord received) else None
         | None -> None)
      else None
  | ParseReport parsed ->
      if selected live = Driver.ParseRequest && check_parsed_request live parsed then
        (match check_http_call http parsed with
         | Some checked -> Some (ParsedRequest parsed checked)
         | None -> None)
      else None
  | SealReport report ->
      if selected live = Driver.Respond && 0 < Snapshot.response_remaining live &&
         Poll.check_staged_response live report then
        Some (StagedResponse report)
      else None
  | RetirementReport retired ->
      if selected live = Driver.Respond && Snapshot.response_remaining live = 0 then
        (match Poll.retirement_from_callback retired with
         | Some report -> if Poll.check_retired_reply live report then Some (RetiredResponse retired) else None
         | None -> None)
      else None
  | ShutdownReport shutdown ->
      let at = half_close_time now shutdown in
      if selected live = Driver.Linger && now <= at &&
         (None? shutdown.requested || shutdown.requested = Some Events.WatchRead) &&
         check_half_close before at live (half_close_from_callbacks shutdown completed) then
        Some (HalfClosed shutdown)
      else None

noextract noeq type operation_step (#now:nat) (#before:Reactor.state)
    (prior:Reactor.observations now before) = {
  observed_at: at:nat{now <= at};
  destination: Reactor.state;
  transition: Reactor.transition observed_at before destination;
  following: view:Snapshot.iteration{(Reactor.driving destination || Poll.parked destination) ==>
    Snapshot.agrees (Reactor.advance prior observed_at transition) view};
}

private noextract let decoded_frame_matches (#now:nat) (#before:Reactor.state{Reactor.driving before})
    (#live:Snapshot.iteration) (#completed:Reactor.dispatch_outcome)
    (sample:operation_sample #now before live completed) (preserved:bool) : prop =
  match sample with
  | WroteQueue _ | ParsedRequest _ _ | HalfClosed _ -> preserved
  | ReceivedRecord callback -> preserved == EmptyReceive? callback.received
  | _ -> True

noextract let decode_operation
    (#now:nat) (before:Reactor.state{Reactor.driving before}) (prior:Reactor.observations now before)
    (live:Snapshot.iteration{Snapshot.agrees prior live})
    (#completed:Reactor.dispatch_outcome) (sample:operation_sample #now before live completed)
  : GTot (decoded:operation_step prior{decoded.observed_at == operation_time sample /\
      decoded_frame_matches sample (Poll.frames_native_action decoded.transition)}) =
  let observed : result:Poll.observed_action prior{
      let (| at, _, step, _ |) = result in at == operation_time sample /\
        decoded_frame_matches sample (Poll.frames_native_action step)} =
    match sample with
    | WroteQueue write ->
        Poll.apply_observed_write_report before prior live (write_time now write) (write_from_callbacks write completed)
    | ReceivedRecord callback ->
        let Some report = receive_from_callback callback completed in
        Poll.apply_observed_receive before prior live now report
    | ParsedRequest callback _ ->
        let Some report = parse_from_callback callback in
        Poll.apply_observed_http_parse before prior live now report
    | StagedResponse report -> Poll.apply_observed_response_seal_report before prior live now report
    | RetiredResponse report ->
        let Some retirement = Poll.retirement_from_callback report in
        Poll.apply_observed_retirement before prior live now retirement
    | HalfClosed shutdown ->
        Poll.apply_observed_half_close before prior live (half_close_time now shutdown)
          (half_close_from_callbacks shutdown completed) in
  let (| observed_at, destination, transition, following |) = observed in
  {observed_at; destination; transition; following}

noextract let needs_native_report (#now:nat) (#before:Reactor.state)
    (#prior:Reactor.observations now before) (decoded:operation_step prior)
  : Tot (required:bool{not required ==>
      Poll.frames_native_action decoded.transition || Poll.drops_native_action decoded.transition}) =
  match decoded.transition with
  | Reactor.ApplicationStep App.SealFailed _ _ -> true
  | step -> not (Poll.frames_native_action step || Poll.drops_native_action step)

noextract type native_step_report (aes:bool) (#now:nat) (#before:Reactor.state)
    (prior:Reactor.observations now before) (stage:Epoch.epoch) (decoded:operation_step prior) =
  (measured:reported_transition decoded.observed_at before{
      same_action_report measured (| decoded.destination, decoded.transition |)} &
    final:Epoch.epoch &
    (let (| _, step |) = measured in Epoch.step_report aes prior decoded.observed_at step stage final))

noextract type operation_native_report (aes:bool) (#now:nat) (#before:Reactor.state)
    (prior:Reactor.observations now before) (stage:Epoch.epoch) (decoded:operation_step prior) =
  report:option (native_step_report aes prior stage decoded){Some? report <==> needs_native_report decoded}

(* Supply the receive epoch proof only after the decoded callback and the
   native observer agree on the entire receive report. *)
noextract let native_receive_for_callback (aes:bool) (#now:nat)
    (before:Reactor.state{Reactor.driving before}) (prior:Reactor.observations now before)
    (live:Snapshot.iteration{Snapshot.agrees prior live /\ selected live == Driver.ReceiveTls})
    (completed:Reactor.dispatch_outcome)
    (sample:receive_callback{receive_callback_agrees before live completed sample})
    (report:Poll.received_record{
      receive_from_callback sample completed == Some report /\ Poll.received_record_matches before live report})
    (native:reported_transition now before{let (| _, step |) = native in Poll.step_matches_receive step report})
    (#stage #final:Epoch.epoch)
    (certificate:(let (| _, step |) = native in Epoch.step_report aes prior now step stage final))
  : GTot (operation_native_report aes prior stage
      (decode_operation before prior live #completed (ReceivedRecord sample))) =
  let decoded = decode_operation before prior live #completed (ReceivedRecord sample) in
  if needs_native_report decoded then (
    let (| _, _, step, _ |) = Poll.apply_observed_receive before prior live now report in
    assert (decoded.observed_at == now /\ decoded.transition == step);
    let transferred = bind_receive_certificate aes before prior live now report native certificate in
    Some (| (| decoded.destination, decoded.transition |), final, transferred |)
  ) else None

(* Bind the Rust report to the input call and, when needed, its fallback
   close. Application bytes come from the native input call's output span. *)
noextract let receive_callback_matches (wire request:Seq.seq U8.t)
    (sample:receive_callback) (captured:Abi.receive_call)
  : GTot (matches:bool{matches ==>
      (match sample.native_input with
       | None -> False
       | Some call -> call.kind == Native.input_kind_of_mode captured.input.mode)}) =
  match sample.native_input with
  | None -> false
  | Some words ->
      let input = captured.input in
      let actual_wire = B.as_seq input.before input.wire in
      let closed = Abi.receive_after captured in
      let phase = U8.v (State.phase_at input.before input.state) in
      let next_phase = U8.v (State.phase_at closed input.state) in
      let consumed = U32.v (B.get input.after input.result 0) in
      let delivered = U32.v (B.get input.after input.result 2) in
      let (emitted, close_failed) =
        match Abi.close_word captured with
        | None -> (U32.v (B.get input.after input.result 1), false)
        | Some word ->
            if Poll.valid_close_word (next_phase = 0) word then (U32.v word, false) else (0, true) in
      let application =
        match input.mode with
        | Abi.Records app ->
            if words.application_capacity = B.length app && delivered <= B.length app
            then Some (Seq.slice (B.as_seq input.after app) 0 delivered) else None
        | Abi.HybridHello -> if phase = 0 && delivered = 0 then Some Seq.empty else None in
      if Seq.length actual_wire = 0 || consumed > Seq.length actual_wire || emitted > B.length input.output then false
      else
        match decode_native_counts words, application with
        | Some counts, Some appended ->
            let terminal = counts.disposition <> ContinueRecord in
            let outcome = if consumed = 0 then IncompleteReceive
              else if close_failed then ReceiveFailed (Some counts) else Received counts emitted in
            phase <= 2 && sample.input_phase = phase && sample.next_phase = next_phase &&
            sample.input_suite = Prefix.native_cipher_suite input.before input.state &&
            sample.next_suite = Prefix.native_cipher_suite closed input.state &&
            sample.initial_gate && sample.next_gate = not terminal && sample.close_queued = (terminal && not close_failed) &&
            words.application_capacity + Seq.length request = 8192 &&
            words = Native.input_call_report_at (Native.input_kind_of_mode input.mode) input.after input.result
                      (B.length input.wire) words.application_capacity &&
            (phase = 2 || delivered = 0) && sample.received = outcome &&
            sample.fallback_close_word = Abi.close_word captured && fallback_close_agrees sample &&
            Seq.eq wire actual_wire && Seq.eq sample.wire_after (Seq.slice actual_wire consumed (Seq.length actual_wire)) &&
            Seq.eq sample.appended appended && Seq.eq sample.request_after (Seq.append request appended) &&
            Seq.eq sample.queued_output (Seq.slice (B.as_seq closed input.output) 0 emitted)
        | _, _ -> false

noextract let phase0_callback_matches (wire request:Seq.seq U8.t)
    (sample:receive_callback) (captured:Abi.receive_call)
  : GTot (matches:bool{matches ==>
      (match sample.native_input with
       | None -> False
       | Some call -> call.kind == Native.input_kind_of_mode captured.input.mode)}) =
  sample.input_phase = 0 && receive_callback_matches wire request sample captured

noextract type observe_receive_call =
  State.state_bytes -> Snapshot.iteration -> receive_callback -> GTot (option Abi.receive_call)

#push-options "--z3rlimit 600"
private noextract let certify_captured_receive (aes:bool) (measure:observe_receive_call) (#now:nat)
    (before:Reactor.state{Reactor.driving before}) (prior:Reactor.observations now before)
    (live:Snapshot.iteration{Snapshot.agrees prior live /\ selected live == Driver.ReceiveTls})
    (completed:Reactor.dispatch_outcome)
    (sample:receive_callback{receive_callback_agrees before live completed sample})
    (stage:Epoch.epoch) (current:Epoch.invariant aes prior stage)
  : GTot (option (native_step_report aes prior stage
      (decode_operation before prior live #completed (ReceivedRecord sample)))) =
  Snapshot.receive_snapshot_has_abi_counts prior live;
  Snapshot.capture_agrees prior live;
  let Some report = receive_from_callback sample completed in
  let register_ok = completed = Reactor.InterestChanged Events.WatchRead in
  match sample.native_input with
  | None ->
      (match before with
       | Reactor.Handshaking _ ->
           (match current with
            | Epoch.BeforeFlight _ ->
                if live.native_phase = 0 && 0 < Seq.length live.wire then (
                  let Reactor.HandshakeHistory trace seen = prior in
                  let (| actual, next, step, certificate |) =
                    HsReceive.observe_handshake_without_input_call aes seen now live true stage register_ok in
                  if actual = report then
                    native_receive_for_callback aes before prior live completed sample report
                      (| Reactor.handshake_destination next, step |) #stage #(Epoch.HandshakeStopped None) certificate
                  else None
                ) else None
            | _ -> None)
       | Reactor.Established _ -> None)
  | Some words ->
      (match Epoch.native_snapshot stage with
       | None -> None
       | Some expected_state ->
           (match measure expected_state live sample with
            | None -> None
            | Some receipt ->
              (match Native.classical_receive receipt with
               | None ->
                   (match stage with
                    | Epoch.Initial expected ->
                        let input = receipt.Abi.input in
                        let wire = B.as_seq input.Abi.before input.Abi.wire in
                        if Abi.HybridHello? input.Abi.mode && Seq.eq wire live.wire &&
                           receive_callback_matches live.wire live.request sample receipt then (
                          Seq.lemma_eq_elim wire live.wire;
                          Reactor.selected_receive_has_open_gate prior;
                          let (| _, next, step, _ |) = Poll.apply_observed_receive before prior live now report in
                          (match HsReceive.certify_hybrid_input aes prior step input expected with
                           | Some (| final, certificate |) ->
                               native_receive_for_callback aes before prior live completed sample report
                                 (| next, step |) #stage #final certificate
                           | None -> None)
                        ) else None
                    | _ -> None)
               | Some captured ->
                let input = captured.input in
                let _ = input.input_checked in
                let old = input.input_before in
                let st = input.input_state in
                let wire = input.input_wire in
                let actual_state = B.as_seq old st in
                let actual_wire = B.as_seq old wire in
                if Native.measured_input_report input <> words || captured.close_word <> sample.fallback_close_word ||
                   not (Seq.eq expected_state actual_state && Seq.eq live.wire actual_wire) then None
                else (
                  Seq.lemma_eq_elim expected_state actual_state;
                  Seq.lemma_eq_elim live.wire actual_wire;
                  let suite = Prefix.native_cipher_suite old st in
                  let phase = State.phase_at old st in
                  match before with
                  | Reactor.Handshaking c ->
                      let Reactor.HandshakeHistory trace seen = prior in
                      let expected_phase = if Hs.WaitingForHello? c.handshake then 0uy else 1uy in
                      let aes_ok = B.get old st (U32.v State.o_aesok) = 1uy in
                      if phase <> expected_phase || suite <> c.suite || (phase = 0uy && aes_ok <> c.aes_enabled) ||
                         not (Epoch.Initial? stage || Epoch.Waiting? stage) then None
                      else (
                        assert (HsReceive.handshake_snapshot stage actual_state);
                        let plaintext = State.phase_at captured.input.input_after captured.input.input_state = 0uy in
                        match Native.check_captured_fallback captured plaintext with
                        | None -> None
                        | Some (| fallback, word_matches |) ->
                            let _ = word_matches in
                            let (| _, actual, next, step, (| _, final, certificate |) |) =
                              HsReceive.observe_handshake_receive aes seen now live old
                                captured.input.input_after captured.closed captured.input.input_state
                                input.input_transcript input.input_chain input.input_key input.input_entropy wire
                                captured.input.input_output captured.input.input_result
                                fallback captured.close_word register_ok stage current in
                            if actual = report then
                              native_receive_for_callback aes before prior live completed sample report
                                (| Reactor.handshake_destination next, step |) #stage #final certificate
                            else None)
                  | Reactor.Established c ->
                      (match current with
                       | Epoch.Established model (Some state) witness ->
                           if phase <> 2uy || suite <> live.suite then None
                           else (
                             let Reactor.ApplicationHistory trace seen = prior in
                             let Wake.Live _ _ _ history = witness in
                             match Native.check_captured_fallback captured false with
                             | None -> None
                             | Some (| fallback, word_matches |) ->
                                 let _ = word_matches in
                                 let (| _, actual, next, step, (| _, native, certificate |) |) =
                                   AppReceive.observe_application_receive aes seen now live model old
                                     captured.input.input_after captured.closed captured.input.input_state
                                     history wire captured.input.input_output input.input_application captured.input.input_result
                                     fallback captured.close_word register_ok in
                                 if actual = report then
                                   native_receive_for_callback aes before prior live completed sample report
                                     (| Reactor.Established next, step |) #stage #(Epoch.Application model native) certificate
                                 else None)
                       | _ -> None)))))
#pop-options

noextract noeq type certified_operation (aes:bool) (#now:nat) (#before:Reactor.state)
    (prior:Reactor.observations now before) (stage:Epoch.epoch) (decoded:operation_step prior) = {
  result_epoch: Epoch.epoch;
  step_certificate: Epoch.step_report aes prior decoded.observed_at decoded.transition stage result_epoch;
}

noextract let sealed_plaintext (#aes:bool) (#now:nat) (#before:Reactor.state)
    (#prior:Reactor.observations now before) (#at:nat{now <= at})
    (#after:Reactor.state) (#step:Reactor.transition at before after) (#stage #final:Epoch.epoch)
    (proof:Epoch.step_report aes prior at step stage final) : GTot (option (Seq.seq U8.t)) =
  match proof with
  | Epoch.ApplicationStep _ _ _ report _ ->
      let Wake.RecordedApplication _ _ _ change = report in
      (match change with | Wake.Sealed plain _ -> Some plain | _ -> None)
  | _ -> None

noextract let certificate_matches_callback (aes:bool) (#now:nat) (#before:Reactor.state)
    (#prior:Reactor.observations now before) (#stage:Epoch.epoch) (#decoded:operation_step prior)
    (raw:callback_report) (checked:certified_operation aes prior stage decoded) : prop =
  match raw with
  | SealReport report -> report.seal_ok ==> sealed_plaintext checked.step_certificate == report.plaintext
  | _ -> True

noextract let check_callback_certificate (aes:bool) (#now:nat) (#before:Reactor.state)
    (#prior:Reactor.observations now before) (#stage:Epoch.epoch) (#decoded:operation_step prior)
    (raw:callback_report) (checked:certified_operation aes prior stage decoded)
  : GTot (matched:bool{matched ==> certificate_matches_callback aes raw checked}) =
  match raw with
  | SealReport report ->
      if report.seal_ok then
        (match sealed_plaintext checked.step_certificate, report.plaintext with
         | Some sealed, Some staged ->
             if Seq.eq sealed staged then (Seq.lemma_eq_elim sealed staged; true) else false
         | _, _ -> false)
      else true
  | _ -> true

(* Framed and removing steps derive their certificates from the old
   invariant. A native state change supplies a proof of the exact decoded step. *)
noextract let certify_operation
    (aes:bool) (#now:nat) (#before:Reactor.state{Reactor.driving before})
    (prior:Reactor.observations now before) (stage:Epoch.epoch) (current:Epoch.invariant aes prior stage)
    (decoded:operation_step prior) (native:operation_native_report aes prior stage decoded)
  : GTot (certified_operation aes prior stage decoded) =
  let observed : Poll.observed_action prior =
    (| decoded.observed_at, decoded.destination, decoded.transition, decoded.following |) in
  let (| result_epoch, step_certificate |) =
    match native with
    | Some (| measured, final, proof |) ->
        (| final, bind_native_certificate aes prior decoded.observed_at observed measured proof |)
    | None ->
        if Poll.frames_native_action decoded.transition then
          (| stage, framed_observation aes prior stage current observed |)
        else dropped_observation aes prior stage current observed in
  {result_epoch; step_certificate}

noextract type observe_native_action (aes:bool) =
  #now:nat -> #before:Reactor.state{Reactor.driving before} ->
  prior:Reactor.observations now before ->
  live:Snapshot.iteration{Snapshot.agrees prior live} ->
  completed:Reactor.dispatch_outcome ->
  sample:operation_sample #now before live completed ->
  decoded:operation_step prior{decoded == decode_operation before prior live sample /\ needs_native_report decoded} ->
  stage:Epoch.epoch -> current:Epoch.invariant aes prior stage ->
  GTot (option (native_step_report aes prior stage decoded))

private noextract let measured_native_step (aes:bool) (#now:nat) (#before:Reactor.state)
    (prior:Reactor.observations now before) (stage:Epoch.epoch) (decoded:operation_step prior)
    (final:Epoch.epoch) (witness:Epoch.step_report aes prior decoded.observed_at decoded.transition stage final)
  : GTot (native_step_report aes prior stage decoded) =
  let measured : reported_transition decoded.observed_at before = (| decoded.destination, decoded.transition |) in
  (match decoded.transition with | Reactor.HandshakeStep _ _ _ | Reactor.ApplicationStep _ _ _ -> ());
  (| measured, final, witness |)

private noextract let check_failed_seal (state:State.state_bytes) (plain:Seq.seq U8.t)
    (report:Poll.staged_response) (call:Abi.seal_call)
  : GTot (matched:bool{matched ==>
      call.seal_word == 0ul /\ report.seal_word == Some 0ul /\
      B.as_seq call.seal_before call.seal_state == state /\
      B.as_seq call.seal_after call.seal_state == state /\
      B.as_seq call.seal_before call.seal_plain == plain /\
      ~(State.write_record_ready state)}) =
  let actual_state = B.as_seq call.seal_before call.seal_state in
  let actual_plain = B.as_seq call.seal_before call.seal_plain in
  if call.seal_word = 0ul && report.seal_word = Some 0ul &&
     Seq.eq state actual_state && Seq.eq plain actual_plain then (
    Seq.lemma_eq_elim state actual_state;
    Seq.lemma_eq_elim plain actual_plain;
    true
  ) else false

(* Each witness must agree with the callback and the current native epoch. *)
noextract let observe_action_from_native (aes:bool) (receive:observe_receive_call)
    (seal:observe_seal_call) (close:observe_close_call)
  : observe_native_action aes =
  fun #now #before prior live completed sample decoded stage current ->
    match sample with
    | ReceivedRecord received ->
        certify_captured_receive aes receive before prior live completed received stage current
    | StagedResponse report ->
        let observed = Poll.apply_observed_response_seal_report before prior live now report in
        if report.seal_ok then
          (match certify_captured_seal aes seal before prior live now report observed stage current with
           | Some (| _, final, witness |) -> Some (measured_native_step aes prior stage decoded final witness)
           | None -> None)
        else
          (match Epoch.native_snapshot stage, report.plaintext with
           | Some state, Some plain ->
               (match seal state plain report.output with
                | Some call ->
                    if check_failed_seal state plain report call then
                      let (| final, witness |) = dropped_observation aes prior stage current observed in
                      Some (measured_native_step aes prior stage decoded final witness)
                    else None
                | None -> None)
           | _, _ -> None)
    | RetiredResponse retired ->
        let Some report = Poll.retirement_from_callback retired in
        (match report.retirement with
         | Poll.RetiredClose (Some _) ->
             let observed = Poll.apply_observed_retirement before prior live now report in
             (match certify_captured_close aes close before prior live now report observed stage current,
                    retired.close_report with
              | Some (| written, final, witness |), Some seen ->
                  if seen.Poll.close_word = Some written then
                    Some (measured_native_step aes prior stage decoded final witness)
                  else None
              | _, _ -> None)
         | _ -> None)
    | WroteQueue _ | ParsedRequest _ _ | HalfClosed _ -> None

noextract let observe_driver_action (aes:bool)
    (write:Poll.observe_queued_write)
    (receive:observe_certified_receive aes)
    (parse:Poll.observe_http_parse)
    (seal:Poll.observe_response_seal) (seal_epoch:certify_response_seal aes)
    (retire:Poll.observe_retirement) (close:certify_local_close aes)
    (half_close:Poll.observe_half_close)
    (#now:nat) (before:Reactor.state{Reactor.driving before}) (prior:Reactor.observations now before)
    (live:Snapshot.iteration{Snapshot.agrees prior live})
    (stage:Epoch.epoch) (current:Epoch.invariant aes prior stage)
  : GTot (PollEpoch.certified_action aes prior stage) =
  match Driver.next_action (Snapshot.capture live) true (Some? live.reply) with
  | Driver.WriteTls ->
      let observed = Poll.apply_observed_write write before prior live in
      (| observed, stage, framed_observation aes prior stage current observed |)
  | Driver.ReceiveTls ->
      Snapshot.receive_snapshot_has_abi_counts prior live;
      let (| at, report, _, final, certificate |) = receive before prior live stage current in
      let observed = Poll.apply_observed_receive before prior live at report in
      (| observed, final, certificate |)
  | Driver.ParseRequest ->
      let (| at, report |) = parse before prior live in
      let observed = Poll.apply_observed_http_parse before prior live at report in
      (| observed, stage, framed_observation aes prior stage current observed |)
  | Driver.Respond ->
      if Snapshot.response_remaining live > 0 then (
        let (| at, report |) = seal before prior live in
        let observed = Poll.apply_observed_response_seal_report before prior live at report in
        let (| final, certificate |) =
          if report.seal_ok then
            let (| _, final, witness |) = seal_epoch before prior live at report observed stage current in
            (| final, witness |)
          else dropped_observation aes prior stage current observed in
        (| observed, final, certificate |)
      )
      else (
        Poll.retirement_uses_a_complete_drained_reply before prior live;
        let (| at, report |) = retire before prior live in
        let observed = Poll.apply_observed_retirement before prior live at report in
        match report.retirement with
        | Poll.RetiredKeepAlive -> (| observed, stage, framed_observation aes prior stage current observed |)
        | Poll.RetiredClose None ->
            let (| final, certificate |) = dropped_observation aes prior stage current observed in
            (| observed, final, certificate |)
        | Poll.RetiredClose (Some _) ->
            let (| _, final, certificate |) = close before prior live at report observed stage current in
            (| observed, final, certificate |)
      )
  | Driver.Linger ->
      Poll.half_close_uses_a_drained_terminal_queue before prior live;
      let (| at, report |) = half_close before prior live in
      let observed = Poll.apply_observed_half_close before prior live at report in
      (| observed, stage, framed_observation aes prior stage current observed |)
  | Driver.WaitRead -> assert False; FStar.Pervasives.false_elim ()

noextract let complete_driver_poll (aes:bool)
    (write:Poll.observe_queued_write) (receive:observe_certified_receive aes)
    (parse:Poll.observe_http_parse)
    (seal:Poll.observe_response_seal) (seal_epoch:certify_response_seal aes)
    (retire:Poll.observe_retirement) (close:certify_local_close aes)
    (half_close:Poll.observe_half_close)
    (#now:nat) (#before:Reactor.state{Poll.parked before})
    (#prior:Reactor.observations now before) (history:Reactor.poll_history prior)
    (#stage:Epoch.epoch) (epochs:Epoch.poll_reports aes history stage)
    (at:nat{now <= at}) (initial:Poll.boundary_view{Poll.boundary_agrees prior initial})
    (raw_events:U32.t)
    (report:option Poll.wake_read{
      Poll.wake_read_matches prior initial at (Events.epoll_readiness raw_events) report}) =
  let perform : PollEpoch.observe_certified_action aes =
    observe_driver_action aes write receive parse seal seal_epoch retire close half_close in
  let drive : PollEpoch.run_certified_wake aes = PollEpoch.run_certified_actions aes perform in
  PollEpoch.complete_observed_poll aes drive history epochs at initial (Events.epoll_readiness raw_events) report
