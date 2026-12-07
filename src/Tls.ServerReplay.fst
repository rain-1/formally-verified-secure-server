module Tls.ServerReplay

module Abi = Tls.ReceiveAbi
module B = LowStar.Buffer
module Batch = Tls.ServerBatch
module Directory = Site.DirectoryReplay
module Driver = Tls.DriverProgress
module Events = Tls.ConnectionLifetime
module HS = FStar.HyperStack
module Http = Tls.HttpTrace
module List = FStar.List.Tot
module Loop = Tls.ServerLoop
module Native = Tls.NativeReceive
module Operation = Tls.ActionEpoch
module Poll = Tls.ReactorPoll
module Prefix = Tls.RecordPrefix
module Seq = FStar.Seq
module Snap = Site.Snapshot
module Snapshot = Tls.ReactorSnapshot
module State = Tls.State
module Transcript = Tls.PollTranscript
module UInt = FStar.UInt
module U32 = FStar.UInt32
module U64 = FStar.UInt64
module U128 = FStar.UInt128

#set-options "--fuel 2 --ifuel 1 --split_queries always --z3rlimit 250"

(* This is the ordered TLS projection of the Rust server observer. A
   failed wait needs its error tag for replay. The Rust error is also
   available to the caller that captured it. *)
noeq type server_callback =
  | Started : site:Http.http_site -> aes:option bool -> time:U128.t -> server_callback
  | Wait of Batch.wait_observation
  | Admission of Batch.admission_callback
  | Socket of Batch.dispatch_callback
  | Timer of U128.t
  | Idle of Loop.idle_callback
  | Shutdown : success:bool -> time:U128.t -> server_callback
  | Dropped of Loop.shutdown_callback

noeq type positioned_callback = {
  reported_position: option U128.t;
  observation: server_callback;
}

(* Rust reports a position for every representable index and None after
   the checked counter overflows. Replay still counts those rows. *)
let position_matches (index:nat) (reported:option U128.t) : Tot bool =
  match reported with
  | Some position -> U128.v position = index
  | None -> UInt.max_int 128 < index

let next_position (reported:option U128.t) : Tot (option U128.t) =
  match reported with
  | Some position ->
      if U128.v position < UInt.max_int 128 then Some (U128.add position (U128.uint_to_t 1)) else None
  | None -> None

let next_position_matches (index:nat) (reported:option U128.t{position_matches index reported})
  : Lemma (position_matches (index + 1) (next_position reported)) = ()

let rec positions_match (input:list positioned_callback) (start:nat)
  : Tot bool (decreases input) =
  match input with
  | [] -> true
  | event :: rest -> position_matches start event.reported_position && positions_match rest (start + 1)

let flat_callbacks (input:list positioned_callback) : Tot (list server_callback) =
  List.map (fun event -> event.observation) input

let rec checked_callback_position (start:nat) (input:list positioned_callback{positions_match input start})
    (offset:nat)
  : Lemma (ensures (match List.nth input offset with
      | None -> List.nth (flat_callbacks input) offset == None
      | Some event -> position_matches (start + offset) event.reported_position /\
          List.nth (flat_callbacks input) offset == Some event.observation))
    (decreases input) =
  match input with
  | [] -> ()
  | _ :: rest -> if 0 < offset then checked_callback_position (start + 1) rest (offset - 1)

type native_result =
  | InputResult of Native.input_call_report & option U32.t
  | HttpResult of Http.http_call_report
  | SealResult of U32.t
  | CloseResult of U32.t

type native_observation = {
  callback_position: option U128.t;
  socket_token: U64.t;
  readiness_mask: U32.t;
  result: native_result;
}

private let native_result_of (event:Batch.wake_report) : Tot (option native_result) =
  match event with
  | Batch.OperationReport (Operation.ReceiveReport sample) ->
      (match sample.native_input with
       | Some words -> Some (InputResult (words, sample.fallback_close_word))
       | None -> None)
  | Batch.OperationReport (Operation.ParseReport sample) ->
      (match sample.native_http with | Some words -> Some (HttpResult words) | None -> None)
  | Batch.OperationReport (Operation.SealReport sample) ->
      (match sample.seal_word with | Some word -> Some (SealResult word) | None -> None)
  | Batch.OperationReport (Operation.RetirementReport sample) ->
      (match sample.close_report with
       | Some close -> (match close.close_word with | Some word -> Some (CloseResult word) | None -> None)
       | None -> None)
  | _ -> None

private let decode_guarded_operation (preceding current:Batch.wake_callback Batch.wake_report)
  : Tot (option (sample:(Transcript.guard_sample & Operation.callback_report){
      current.observation == Batch.OperationReport (snd sample) /\
      Batch.GuardReport? preceding.observation /\ preceding.token == current.token /\
      preceding.raw_mask == current.raw_mask})) =
  if preceding.token = current.token && preceding.raw_mask = current.raw_mask then
    match preceding.observation, current.observation with
    | Batch.GuardReport raw, Batch.OperationReport report ->
        (match Transcript.guard_from_callback raw with
         | Some guard -> Some (guard, report)
         | None -> None)
    | _, _ -> None
  else None

private noextract let receive_guard_matches (phase:nat) (guard:Transcript.guard_sample)
    (sample:Operation.receive_callback) (call:Abi.receive_call)
  : GTot (matched:bool{matched ==> Operation.receive_callback_matches guard.snapshot.wire guard.snapshot.request sample call}) =
  let live = guard.snapshot in
  let input = call.Abi.input in
  guard.action = Driver.ReceiveTls && live.native_phase = phase && sample.input_phase = phase &&
  live.gate_open && live.suite = sample.input_suite &&
  live.aes_enabled = (B.get input.before input.state (U32.v State.o_aesok) = 1uy) &&
  Seq.length live.queued = 0 && not live.closing &&
  Operation.receive_callback_matches live.wire live.request sample call

private noextract let receive_capture_matches (phase:nat) (preceding current:Batch.wake_callback Batch.wake_report)
    (entry:Batch.positioned_capture) : GTot bool =
  match decode_guarded_operation preceding current with
  | Some (guard, Operation.ReceiveReport sample) ->
      (match entry.call with
       | Batch.CapturedReceive call -> receive_guard_matches phase guard sample call
       | _ -> false)
  | _ -> false

noextract noeq type matched_receive (phase:nat) (input:list server_callback) (captures:Batch.captured_calls) (position:pos) = {
  preceding: row:Batch.wake_callback Batch.wake_report{
    List.nth input (position - 1) == Some (Socket (Batch.WakeCallback row))};
  operation: row:Batch.wake_callback Batch.wake_report{
    List.nth input position == Some (Socket (Batch.WakeCallback row))};
  receipt: entry:(capture:Batch.positioned_capture{capture.callback_position == position}){
    captures.capture_at position == Some entry /\ receive_capture_matches phase preceding operation entry};
}

(* The matched operation and its guard belong to the same socket wake. *)
noextract let check_receive_at (phase:nat) (input:list server_callback) (captures:Batch.captured_calls)
    (position:pos) : GTot (option (matched_receive phase input captures position)) =
  match List.nth input (position - 1), List.nth input position, captures.capture_at position with
  | Some (Socket (Batch.WakeCallback preceding)), Some (Socket (Batch.WakeCallback operation)), Some receipt ->
      if receive_capture_matches phase preceding operation receipt
      then Some {preceding; operation; receipt}
      else None
  | _, _, _ -> None

noextract type matched_phase0_receive (input:list server_callback) (captures:Batch.captured_calls) (position:pos) =
  matched_receive 0 input captures position

noextract let check_phase0_receive_at (input:list server_callback) (captures:Batch.captured_calls)
    (position:pos) : GTot (option (matched_phase0_receive input captures position)) =
  check_receive_at 0 input captures position

private noextract let output_state_matches (live:Snapshot.iteration) (before:HS.mem)
    (st:State.stb{B.live before st}) : GTot bool =
  live.native_phase = 2 && State.phase_at before st = 2uy &&
  live.suite = Prefix.native_cipher_suite before st &&
  live.aes_enabled = (B.get before st (U32.v State.o_aesok) = 1uy) &&
  Seq.length live.queued = 0 && not live.closing

private noextract let seal_capture_matches (live:Snapshot.iteration) (report:Poll.staged_response)
    (call:Abi.seal_call) : GTot (matched:bool{matched ==> report.seal_word == Some call.seal_word}) =
  match report.plaintext with
  | None -> false
  | Some plain ->
      0 < Snapshot.response_remaining live && Poll.check_staged_response live report &&
      output_state_matches live call.seal_before call.seal_state && report.seal_word = Some call.seal_word &&
      report.seal_ok = (call.seal_word <> 0ul) && Seq.eq plain (B.as_seq call.seal_before call.seal_plain) &&
      Seq.eq report.output (Abi.seal_call_bytes call)

private noextract let close_capture_matches (live:Snapshot.iteration) (report:Poll.retirement_callback)
    (call:Abi.close_call)
  : GTot (matched:bool{matched ==> (match report.close_report with
      | Some seen -> seen.close_word == Some call.close_word | None -> False)}) =
  match Poll.retirement_from_callback report, report.close_report with
  | Some retired, Some seen ->
      (match retired.Poll.retirement with
       | Poll.RetiredClose (Some output) ->
           Snapshot.response_remaining live = 0 && Poll.check_retired_reply live retired &&
           output_state_matches live call.close_before call.close_state && seen.Poll.close_word = Some call.close_word &&
           Seq.eq output (Abi.close_call_bytes call)
       | _ -> false)
  | _, _ -> false

private let guarded_operation_at (input:list server_callback) (position:nat)
  : Tot (option (sample:(Transcript.guard_sample & Operation.callback_report){
      match List.nth input position with
      | Some (Socket (Batch.WakeCallback row)) -> row.observation == Batch.OperationReport (snd sample)
      | _ -> False})) =
  if position = 0 then None
  else
    match List.nth input (position - 1), List.nth input position with
    | Some (Socket (Batch.WakeCallback preceding)), Some (Socket (Batch.WakeCallback operation)) ->
        (match decode_guarded_operation preceding operation with
         | Some sample -> Some sample
         | None -> None)
    | _, _ -> None

noextract let native_result_matches_capture (result:native_result) (call:Batch.captured_call) : prop =
  match result, call with
  | InputResult (words, fallback), Batch.CapturedReceive captured ->
      words == Operation.receive_call_words captured words.application_capacity /\ fallback == Abi.close_word captured
  | HttpResult words, Batch.CapturedHttp captured -> words == Http.http_result_report captured
  | SealResult word, Batch.CapturedSeal captured -> word == captured.seal_word
  | CloseResult word, Batch.CapturedClose captured -> word == captured.close_word
  | _, _ -> False

private noextract let capture_result_at (input:list server_callback) (entry:Batch.positioned_capture) : prop =
  match List.nth input entry.callback_position with
  | Some (Socket (Batch.WakeCallback row)) ->
      (match native_result_of row.observation with
       | Some result -> native_result_matches_capture result entry.call
       | None -> False)
  | _ -> False

private noextract let output_capture_matches (input:list server_callback) (entry:Batch.positioned_capture)
  : GTot (matched:bool{matched ==> capture_result_at input entry}) =
  match guarded_operation_at input entry.callback_position with
  | Some (guard, report) ->
      guard.Transcript.action = Driver.Respond &&
      (match report, entry.call with
       | Operation.SealReport seal, Batch.CapturedSeal call -> seal_capture_matches guard.Transcript.snapshot seal call
       | Operation.RetirementReport close, Batch.CapturedClose call -> close_capture_matches guard.Transcript.snapshot close call
       | _, _ -> false)
  | None -> false

noextract type matched_output (input:list server_callback) (captures:Batch.captured_calls) (position:nat) =
  entry:(capture:Batch.positioned_capture{capture.callback_position == position}){
    captures.capture_at position == Some entry /\ output_capture_matches input entry}

(* A seal or close uses the receipt at its own operation row. *)
noextract let check_output_at (input:list server_callback) (captures:Batch.captured_calls) (position:nat)
  : GTot (option (matched_output input captures position)) =
  match captures.capture_at position with
  | Some entry -> if output_capture_matches input entry then Some entry else None
  | None -> None

private noextract let http_capture_matches (input:list server_callback) (site:Http.http_site)
    (entry:Batch.positioned_capture) : GTot (matched:bool{matched ==> capture_result_at input entry}) =
  match guarded_operation_at input entry.callback_position with
  | Some (guard, Operation.ParseReport sample) ->
      (match entry.call with
       | Batch.CapturedHttp call ->
           let live = guard.Transcript.snapshot in
           guard.Transcript.action = Driver.ParseRequest && live.native_phase = 2 &&
           Http.http_call_site call = site && Operation.check_parsed_request live sample &&
           Operation.check_http_receipt sample call
       | _ -> false)
  | _ -> false

noextract type matched_http (input:list server_callback) (captures:Batch.captured_calls) (position:nat) =
  entry:(capture:Batch.positioned_capture{capture.callback_position == position}){
    captures.capture_at position == Some entry /\ http_capture_matches input captures.captured_site entry}

noextract let check_http_at (input:list server_callback) (captures:Batch.captured_calls) (position:nat)
  : GTot (option (matched_http input captures position)) =
  match captures.capture_at position with
  | Some entry -> if http_capture_matches input captures.captured_site entry then Some entry else None
  | None -> None

private noextract let capture_matches (input:list server_callback) (site:Http.http_site)
    (entry:Batch.positioned_capture) : GTot (matched:bool{matched ==> capture_result_at input entry}) =
  match entry.call with
  | Batch.CapturedSeal _ | Batch.CapturedClose _ -> output_capture_matches input entry
  | Batch.CapturedHttp _ -> http_capture_matches input site entry
  | Batch.CapturedReceive call ->
      (match guarded_operation_at input entry.callback_position with
       | Some (guard, Operation.ReceiveReport sample) ->
           receive_guard_matches sample.Operation.input_phase guard sample call
       | _ -> false)

private noextract let observers_for_stream (aes:bool) (input:list server_callback) (captures:Batch.captured_calls)
  : GTot (native:Batch.positioned_native_observers aes{native.site == captures.captured_site}) =
  let checked : Batch.captured_calls = {
    Batch.captured_site = captures.captured_site;
    capture_at = (fun position ->
      match captures.capture_at position with
      | Some entry -> if capture_matches input captures.captured_site entry then Some entry else None
      | None -> None);
  } in
  Batch.observers_from_captures aes checked

noextract noeq type capture_trace = {
  trace_site: Http.http_site;
  receipts: list Batch.positioned_capture;
}

private let native_observation_at (position:option U128.t) (row:server_callback)
  : Tot (option native_observation) =
  match row with
  | Socket (Batch.WakeCallback wake) ->
      (match native_result_of wake.observation with
       | Some result -> Some {callback_position = position; socket_token = wake.token;
           readiness_mask = wake.raw_mask; result}
       | None -> None)
  | _ -> None

let reports_native_call (row:server_callback) : Tot bool = Some? (native_observation_at None row)

let rec native_observations (input:list positioned_callback) : Tot (list native_observation)
    (decreases input) =
  match input with
  | [] -> []
  | row :: rest ->
      let later = native_observations rest in
      match native_observation_at row.reported_position row.observation with
      | Some callback -> callback :: later
      | None -> later

let check_native_observations (input:list positioned_callback) (native:list native_observation)
  : Tot (matched:bool{matched <==> native == native_observations input}) =
  native = native_observations input

let rec receipt_positions (input:list server_callback) (start:nat) : Tot (list nat) (decreases input) =
  match input with
  | [] -> []
  | row :: rest ->
      let later = receipt_positions rest (start + 1) in
      if reports_native_call row then start :: later else later

private noextract let rec all_receipts_match (input:list server_callback) (site:Http.http_site)
    (receipts:list Batch.positioned_capture)
  : GTot (matched:bool{matched ==> (forall (entry:Batch.positioned_capture).
      List.memP entry receipts ==> capture_matches input site entry)}) (decreases receipts) =
  match receipts with
  | [] -> true
  | entry :: rest -> capture_matches input site entry && all_receipts_match input site rest

(* Check the whole finite ledger before replay. A fallback close belongs
   to its receive receipt at the same operation row. *)
noextract let check_capture_trace (input:list server_callback) (trace:capture_trace)
  : GTot (matched:bool{matched ==>
      List.map (fun (entry:Batch.positioned_capture) -> entry.callback_position) trace.receipts == receipt_positions input 0 /\
      (forall (entry:Batch.positioned_capture). List.memP entry trace.receipts ==>
        capture_matches input trace.trace_site entry)}) =
  List.map (fun (entry:Batch.positioned_capture) -> entry.callback_position) trace.receipts = receipt_positions input 0 &&
  all_receipts_match input trace.trace_site trace.receipts

let rec native_positions_match (observed:list native_observation) (positions:list nat)
  : Tot bool (decreases observed) =
  match observed, positions with
  | [], [] -> true
  | report :: later, position :: rest ->
      position_matches position report.callback_position && native_positions_match later rest
  | _, _ -> false

private let report_position_is_preserved (position:option U128.t) (row:server_callback)
  : Lemma (match native_observation_at position row with
      | Some report -> reports_native_call row /\ report.callback_position == position
      | None -> not (reports_native_call row)) = ()

private let rec projected_positions_match (start:nat)
    (input:list positioned_callback{positions_match input start})
  : Lemma (ensures (native_positions_match (native_observations input)
      (receipt_positions (flat_callbacks input) start))) (decreases input) =
  match input with
  | [] -> ()
  | row :: rest ->
      report_position_is_preserved row.reported_position row.observation;
      projected_positions_match (start + 1) rest

(* The two checked lists agree at every corresponding ordinal. The Rust
   counter may saturate, so only the ghost receipt always has a natural index. *)
noextract let native_observations_match_receipt_positions
    (input:list positioned_callback{positions_match input 0})
    (native:list native_observation{check_native_observations input native})
    (trace:capture_trace{check_capture_trace (flat_callbacks input) trace})
  : Lemma (native_positions_match native
      (List.map (fun (entry:Batch.positioned_capture) -> entry.callback_position) trace.receipts)) =
  projected_positions_match 0 input

private let rec observation_is_projected (input:list positioned_callback) (rank:nat)
    (report:native_observation{
      match List.nth input rank with
      | Some row -> native_observation_at row.reported_position row.observation == Some report
      | None -> False})
  : Lemma (ensures (List.memP report (native_observations input))) (decreases input) =
  match input with
  | [] -> ()
  | _ :: rest ->
      if 0 < rank then (
        assert (List.nth input rank == List.nth rest (rank - 1));
        observation_is_projected rest (rank - 1) report
      )

(* A checked receipt certifies the ABI result at its actual callback row,
   and that result occurs in the separately reported Rust list. *)
noextract let receipt_justifies_native_observation
    (input:list positioned_callback{positions_match input 0})
    (native:list native_observation{check_native_observations input native})
    (trace:capture_trace{check_capture_trace (flat_callbacks input) trace})
    (entry:Batch.positioned_capture{List.memP entry trace.receipts})
  : Lemma (match List.nth input entry.callback_position with
      | Some row ->
          (match native_observation_at row.reported_position row.observation with
           | Some report ->
               position_matches entry.callback_position report.callback_position /\
               List.memP report native /\ native_result_matches_capture report.result entry.call
           | None -> False)
      | None -> False) =
  let rank = entry.callback_position in
  assert (capture_matches (flat_callbacks input) trace.trace_site entry);
  checked_callback_position 0 input rank;
  match List.nth input rank with
  | Some row ->
      report_position_is_preserved row.reported_position row.observation;
      (match native_observation_at row.reported_position row.observation with
       | Some report -> observation_is_projected input rank report
       | None -> ())
  | None -> ()

private noextract let rec lookup_receipt (receipts:list Batch.positioned_capture) (position:nat)
  : GTot (found:option (entry:Batch.positioned_capture{entry.callback_position == position}){
      match found with
      | Some entry -> List.memP entry receipts
      | None -> forall (entry:Batch.positioned_capture).
          List.memP entry receipts ==> entry.callback_position <> position}) (decreases receipts) =
  match receipts with
  | [] -> None
  | entry :: rest ->
      if entry.callback_position = position then Some entry else lookup_receipt rest position

noextract let index_captures (trace:capture_trace)
  : GTot (indexed:Batch.captured_calls{indexed.captured_site == trace.trace_site}) =
  {Batch.captured_site = trace.trace_site; capture_at = (fun position -> lookup_receipt trace.receipts position)}

noeq type callback_prefix (#a:Type0) (wrap:a -> server_callback) (input:list server_callback) = {
  rows: list a;
  suffix: (remaining:list server_callback{
    input == List.append (List.map wrap rows) remaining /\ List.length remaining <= List.length input});
}

private let rec take_rows (#a:Type0) (wrap:a -> server_callback)
    (read:(row:server_callback -> Tot (option (decoded:a{wrap decoded == row}))))
    (input:list server_callback)
  : Tot (rows:list a & remaining:list server_callback{
      input == List.append (List.map wrap rows) remaining /\ List.length remaining <= List.length input})
    (decreases input) =
  match input with
  | [] -> (| [], [] |)
  | first :: rest ->
      match read first with
      | None -> (| [], input |)
      | Some row ->
          let (| rows, remaining |) = take_rows wrap read rest in
          (| row :: rows, remaining |)

private let idle_row (row:server_callback)
  : Tot (option (decoded:Loop.idle_callback{Idle decoded == row})) =
  match row with | Idle report -> Some report | _ -> None

private let dropped_row (row:server_callback)
  : Tot (option (decoded:Loop.shutdown_callback{Dropped decoded == row})) =
  match row with | Dropped report -> Some report | _ -> None

(* Every notification's socket stream ends at its table report, also for
   a stale token. The dispatch checker validates all tags and wake rows. *)
private let rec take_socket (input:list server_callback)
  : Tot (option (callback_prefix Socket input)) (decreases input) =
  match input with
  | Socket (Batch.TableCallback table) :: rest ->
      Some {rows = [Batch.TableCallback table]; suffix = rest}
  | Socket (Batch.WakeCallback wake) :: rest ->
      (match take_socket rest with
       | None -> None
       | Some taken -> Some {rows = Batch.WakeCallback wake :: taken.rows; suffix = taken.suffix})
  | _ -> None

private noextract noeq type listener_pass (aes:bool) (input:list server_callback) = {
  admitted: callback_prefix Admission input;
  failed: bool;
  after: Loop.loop_state aes;
}

private noextract let rec check_listener_rows (aes:bool) (attempts:nat)
    (before:Loop.loop_state aes) (input:list server_callback)
  : GTot (option (listener_pass aes input)) (decreases attempts) =
  if attempts = 0 then
    Some {admitted = {rows = []; suffix = input}; failed = false; after = before}
  else
    let remaining : (count:nat{count < attempts}) = attempts - 1 in
    match input with
    | Admission raw :: rest ->
        (match Batch.check_admission_callback aes before raw with
         | None -> None
         | Some report ->
             let (| control, after |) = Batch.apply_admission_report aes before report in
             match control with
             | Batch.StopAccept | Batch.AbortListener ->
                 Some {admitted = {rows = [raw]; suffix = rest};
                   failed = Batch.AbortListener? control; after}
             | Batch.ContinueAccept ->
                 (match check_listener_rows aes remaining after rest with
                  | None -> None
                  | Some tail ->
                      Some {admitted = {rows = raw :: tail.admitted.rows; suffix = tail.admitted.suffix};
                        failed = tail.failed; after = tail.after}))
    | _ -> None

noextract noeq type batch_progress (aes:bool) (ready:list Batch.raw_event) (input:list server_callback) = {
  visited: list Batch.raw_event;
  unvisited: (rest:list Batch.raw_event{ready == List.append visited rest});
  consumed: list server_callback;
  pending: (remaining:list server_callback{
    input == List.append consumed remaining /\ List.length remaining <= List.length input});
  failed: (failure:bool{not failure ==> unvisited == []});
  after: Loop.loop_state aes;
}

private let rec remaining_at (source:list server_callback) (position:nat)
  : Tot (option (list server_callback)) (decreases source) =
  if position = 0 then Some source
  else match source with | [] -> None | _ :: rest -> remaining_at rest (position - 1)

private let rec advance_callback_position (source:list server_callback) (position:nat)
    (used pending:list server_callback)
  : Lemma (requires remaining_at source position == Some (List.append used pending))
          (ensures remaining_at source (position + List.length used) == Some pending)
          (decreases source) =
  match source with
  | [] -> if Cons? used then ()
  | _ :: rest ->
      if position = 0 then
        (match used with
         | [] -> ()
         | _ :: tail -> advance_callback_position rest 0 tail pending)
      else advance_callback_position rest (position - 1) used pending

(* A malformed row rejects the capture. A verified listener error ends
   the batch and leaves the kernel suffix unvisited. *)
noextract let rec check_ready_rows (aes:bool) (before:Loop.loop_state aes)
    (ready:list Batch.raw_event) (#source:list server_callback) (input:list server_callback)
    (position:nat{remaining_at source position == Some input})
    (native:Batch.positioned_native_observers aes)
  : GTot (checked:option (batch_progress aes ready input){
      Nil? ready ==>
        (match checked with
         | Some batch -> batch.consumed == [] /\ batch.pending == input /\
                         not batch.failed /\ batch.after == before
         | None -> False)}) (decreases ready) =
  match ready with
  | [] ->
      Some {visited = []; unvisited = []; consumed = []; pending = input; failed = false; after = before}
  | first :: rest ->
      let checked : option
          (used:list server_callback & pending:list server_callback{
             input == List.append used pending /\ List.length pending <= List.length input} &
           bool & Loop.loop_state aes) =
        match Batch.target first with
        | Batch.Listener ->
            (match check_listener_rows aes 128 before input with
             | None -> None
             | Some pass ->
                 Some (| List.map Admission pass.admitted.rows, pass.admitted.suffix, pass.failed, pass.after |))
        | Batch.Connection id mask ->
            (match take_socket input with
             | None -> None
             | Some taken ->
                 let (| accepted, after |) =
                   Batch.apply_socket_callback_stream_at aes before id mask taken.rows position native in
                 if accepted then Some (| List.map Socket taken.rows, taken.suffix, false, after |)
                 else None) in
      match checked with
      | None -> None
      | Some (| used, pending, failed, after |) ->
          if failed then
            Some {visited = [first]; unvisited = rest; consumed = used; pending; failed; after}
          else (
            advance_callback_position source position used pending;
            match check_ready_rows aes after rest #source pending (position + List.length used) native with
             | None -> None
             | Some tail ->
                 List.append_assoc used tail.consumed tail.pending;
                 Some {visited = first :: tail.visited; unvisited = tail.unvisited;
                   consumed = List.append used tail.consumed; pending = tail.pending;
                   failed = tail.failed; after = tail.after})

noextract noeq type completed_run (aes:bool) (site:Http.http_site) (input:list server_callback) = {
  success: bool;
  shutdown_at: U128.t;
  final: (state:Loop.loop_state aes{state.present == []});
  before_shutdown: list server_callback;
  dropped: (rows:list Loop.shutdown_callback{
    input == List.append before_shutdown (Shutdown success shutdown_at :: List.map Dropped rows)});
}

private noextract let prepend_callbacks (#aes:bool) (#site:Http.http_site) (#suffix:list server_callback)
    (prefix:list server_callback) (checked:option (completed_run aes site suffix))
  : GTot (result:option (completed_run aes site (List.append prefix suffix)){
      Some? result <==> Some? checked}) =
  match checked with
  | None -> None
  | Some run ->
      List.append_assoc prefix run.before_shutdown (Shutdown run.success run.shutdown_at :: List.map Dropped run.dropped);
      Some {success = run.success; shutdown_at = run.shutdown_at; final = run.final;
        before_shutdown = List.append prefix run.before_shutdown; dropped = run.dropped}

private noextract let check_shutdown (aes:bool) (#site:Http.http_site) (expected:bool)
    (before:Loop.loop_state aes) (earliest:nat) (input:list server_callback)
  : GTot (checked:option (completed_run aes site input){
      match input with
      | [Shutdown success raw] ->
          Some? checked <==> success == expected /\
            (match Batch.check_clock_sample aes before earliest raw with
             | Some at -> Some? (Loop.apply_shutdown_callbacks aes before at [])
             | None -> False)
      | _ -> True}) =
  match input with
  | Shutdown success raw :: drops ->
      if success <> expected then None
      else
        let (| rows, pending |) = take_rows Dropped dropped_row drops in
        if not (Nil? pending) then None
        else
          (match Batch.check_clock_sample aes before earliest raw with
           | None -> None
           | Some at ->
               (match Loop.apply_shutdown_callbacks aes before at rows with
                | None -> None
                | Some final ->
                    List.append_l_nil (List.map Dropped rows);
                    Some {success; shutdown_at = raw; final; before_shutdown = []; dropped = rows}))
  | _ -> None

private noextract let check_timer (aes:bool) (#site:Http.http_site)
    (before:Batch.iteration_state aes site) (current:Loop.loop_state aes) (input:list server_callback)
  : GTot (checked:option (after:Batch.iteration_state aes site & consumed:list server_callback &
      pending:list server_callback{input == List.append consumed pending /\
        List.length pending <= List.length input}){
      match input with
      | Timer raw :: rest ->
          (match Batch.check_clock_sample aes current before.checked_at raw with
           | Some at ->
               not (Batch.timer_due before at) ==>
                 (match checked with
                  | Some (| after, consumed, pending |) ->
                      after == Batch.advance_timer before current at /\
                      consumed == [Timer raw] /\ pending == rest
                  | None -> False)
           | None -> True)
      | _ -> True}) =
  match input with
  | Timer raw :: rest ->
      (match Batch.check_clock_sample aes current before.checked_at raw with
       | None -> None
       | Some at ->
           if Batch.timer_due before at then
             let (| rows, pending |) = take_rows Idle idle_row rest in
             (match Loop.apply_idle_callbacks aes current at rows with
              | None -> None
              | Some after ->
                  assert (List.length pending <= List.length rest);
                  Some (| Batch.advance_timer before after at, Timer raw :: List.map Idle rows, pending |))
           else Some (| Batch.advance_timer before current at, [Timer raw], rest |))
  | _ -> None

private noextract let rec check_started (aes:bool) (#site:Http.http_site) (#source:list server_callback)
    (before:Batch.iteration_state aes site) (input:list server_callback)
    (position:nat{remaining_at source position == Some input})
    (native:Batch.positioned_native_observers aes{native.site == site})
  : GTot (option (completed_run aes site input)) (decreases (List.length input)) =
  match input with
  | Wait Batch.StopRequested :: rest ->
      prepend_callbacks [Wait Batch.StopRequested] (check_shutdown aes true before.current before.checked_at rest)
  | Wait Batch.WaitFailed :: rest ->
      prepend_callbacks [Wait Batch.WaitFailed] (check_shutdown aes false before.current before.checked_at rest)
  | Wait (Batch.WaitReady storage count) :: rest ->
      let notice = Wait (Batch.WaitReady storage count) in
      (match Events.checked_epoll_batch storage count with
       | None -> prepend_callbacks [notice] (check_shutdown aes false before.current before.checked_at rest)
       | Some ready ->
           advance_callback_position source position [notice] rest;
           (match check_ready_rows aes before.current (Seq.seq_to_list ready) #source rest (position + 1) native with
            | None -> None
            | Some batch ->
                if batch.failed then
                  prepend_callbacks (notice :: batch.consumed)
                    (check_shutdown aes false batch.after before.checked_at batch.pending)
                else
                  (match check_timer aes before batch.after batch.pending with
                   | None -> None
                   | Some (| after, timer_rows, pending |) ->
                       assert (List.length pending <= List.length rest);
                       List.append_assoc batch.consumed timer_rows pending;
                       let used = notice :: List.append batch.consumed timer_rows in
                       advance_callback_position source position used pending;
                       prepend_callbacks used
                         (check_started aes #site #source after pending (position + List.length used) native))))
  | _ -> None

noextract let starts_with_site (aes:bool) (site:Http.http_site) (input:list server_callback) : prop =
  match input with
  | Started observed capability _ :: _ -> observed == site /\ capability == Some aes
  | _ -> False

(* Only a complete TLS run is accepted. The startup observation supplies
   the same site and cipher capability used by replay through shutdown. *)
noextract let check_run (aes:bool) (input:list server_callback) (captures:Batch.captured_calls)
  : GTot (checked:option (run:completed_run aes captures.captured_site input{
      starts_with_site aes captures.captured_site input}){
      match input with
      | Started site tls_aes at :: rest ->
          if tls_aes = Some aes && site = captures.captured_site then
            Some? checked <==>
              Some? (check_started aes #site #input (Batch.start_iterations aes site at) rest 1
                       (observers_for_stream aes input captures))
          else None? checked
      | _ -> None? checked}) =
  match input with
  | Started site tls_aes at :: rest ->
      if tls_aes = Some aes && site = captures.captured_site then
        let native = observers_for_stream aes input captures in
        (match prepend_callbacks [Started site tls_aes at]
            (check_started aes #site #input (Batch.start_iterations aes site at) rest 1 native) with
         | None -> None
         | Some checked -> Some checked)
      else None
  | _ -> None

(* Only the checked enumeration is erased before flat replay. Its row
   offsets are then the indices used to select native receipts. *)
noextract let check_positioned_run (aes:bool) (input:list positioned_callback)
    (native:list native_observation) (trace:capture_trace)
  : GTot (checked:option (run:completed_run aes trace.trace_site (flat_callbacks input){
      positions_match input 0 /\ native == native_observations input /\ check_capture_trace (flat_callbacks input) trace /\
      starts_with_site aes trace.trace_site (flat_callbacks input)}){
      Some? checked <==> positions_match input 0 /\ native == native_observations input /\
        check_capture_trace (flat_callbacks input) trace /\
        Some? (check_run aes (flat_callbacks input) (index_captures trace))}) =
  let flat = flat_callbacks input in
  if positions_match input 0 && check_native_observations input native && check_capture_trace flat trace then
    match check_run aes flat (index_captures trace) with
    | None -> None
    | Some run -> Some run
  else None

private let snapshot_of (site:Http.http_site) : Snap.snapshot = {table = site.entries; blob = site.blob}

noextract noeq type run_from_directory (aes:bool) (site:Http.http_site)
    (startup:list Directory.observation) (input:list server_callback) = {
  loaded: Directory.checked_startup startup (snapshot_of site);
  server: run:completed_run aes site input{starts_with_site aes site input};
}

(* Bind both certificates to the site of the measured native calls and the
   first server callback. The directory tree is derived from the load trace. *)
noextract let check_run_from_directory (aes:bool) (startup:list Directory.observation)
    (input:list server_callback) (captures:Batch.captured_calls)
  : GTot (checked:option (run_from_directory aes captures.captured_site startup input){
      Some? checked <==>
        Some? (Directory.check_started_site startup (snapshot_of captures.captured_site)) /\
        Some? (check_run aes input captures)}) =
  match Directory.check_started_site startup (snapshot_of captures.captured_site) with
  | None -> None
  | Some loaded ->
      (match check_run aes input captures with
       | None -> None
       | Some server -> Some {loaded; server})

noextract let check_positioned_run_from_directory (aes:bool) (startup:list Directory.observation)
    (input:list positioned_callback) (native:list native_observation) (trace:capture_trace)
  : GTot (checked:option (run:run_from_directory aes trace.trace_site startup (flat_callbacks input){
      positions_match input 0 /\ native == native_observations input /\ check_capture_trace (flat_callbacks input) trace}){
      Some? checked <==> positions_match input 0 /\ native == native_observations input /\
        check_capture_trace (flat_callbacks input) trace /\
        Some? (check_run_from_directory aes startup (flat_callbacks input) (index_captures trace))}) =
  let flat = flat_callbacks input in
  if positions_match input 0 && check_native_observations input native && check_capture_trace flat trace then
    match check_run_from_directory aes startup flat (index_captures trace) with
    | None -> None
    | Some run -> Some run
  else None
