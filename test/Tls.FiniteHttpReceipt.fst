module Tls.FiniteHttpReceipt
module Action = Tls.ActionEpoch
module Batch = Tls.ServerBatch
module Driver = Tls.DriverProgress
module Events = Tls.ConnectionLifetime
module Http = Tls.HttpTrace
module List = FStar.List.Tot
module Poll = Tls.PollTranscript
module Seq = FStar.Seq
module Server = Tls.ServerReplay
module U128 = FStar.UInt128

#set-options "--fuel 6 --ifuel 4 --split_queries always --z3rlimit 450"

noextract type incomplete_call = call:Http.measured_http_call{
  Seq.index (Http.http_result_report call).result_words 0 == 0ul}

noextract let http_rows (call:incomplete_call) (guard_token: FStar.UInt64.t)
  : GTot (list Server.server_callback) =
  let input = Http.http_offered_request call in
  let view : Poll.tls_view_callback = {
    phase = 2; aes_capable = true; negotiated_suite = Some 3uy; receiving = true;
    watch = Events.WatchRead; activity = U128.uint_to_t 0; in_linger = false; wire_span = Some Seq.empty;
    request_span = Some input; transmit = Seq.empty; close_queued = false; parsing = true;
    cursor = 0; selected_reply = None; response_spans = None
  } in
  let counters : Driver.drive_state = {
    wire_pending = 0; request_pending = Seq.length input; mode = Driver.NeedsParse;
    response_remaining = 0; output_pending = 0
  } in
  let guard : Poll.guard_callback = {
    tls = view; measured_counters = counters; has_tls = true; has_reply = false;
    selected_action = Driver.ParseRequest
  } in
  let observed : Action.parse_callback = {
    input_span = Some input; native_http = Some (Http.http_result_report call);
    parse_status = Action.IncompleteHead; selected_spans = None
  } in
  [Server.Socket (Batch.WakeCallback {token = guard_token; raw_mask = 1ul; observation = Batch.GuardReport guard});
   Server.Socket (Batch.WakeCallback {token = 1uL; raw_mask = 1ul;
       observation = Batch.OperationReport (Action.ParseReport observed)})]

noextract let http_receipt (call:incomplete_call) (position:nat) : GTot Batch.positioned_capture =
  {callback_position = position; call = Batch.CapturedHttp call}

noextract let finite_receipt (call:incomplete_call) (entries:list Batch.positioned_capture) : GTot Server.capture_trace =
  {trace_site = Http.http_call_site call; receipts = entries}

let ledger_accepts_one_exact_http_receipt (call:incomplete_call)
  : Lemma (Server.check_capture_trace (http_rows call 1uL) (finite_receipt call [http_receipt call 1])) = ()

let ledger_rejects_missing_duplicate_shifted_or_extra_receipts (call:incomplete_call)
  : Lemma (let rows = http_rows call 1uL in
      let exact = http_receipt call 1 in
      not (Server.check_capture_trace rows (finite_receipt call [])) /\
      not (Server.check_capture_trace rows (finite_receipt call [exact; exact])) /\
      not (Server.check_capture_trace rows (finite_receipt call [http_receipt call 0])) /\
      not (Server.check_capture_trace rows (finite_receipt call [exact; http_receipt call 2]))) = ()

let ledger_rejects_another_socket_guard (call:incomplete_call)
  : Lemma (not (Server.check_capture_trace (http_rows call 2uL) (finite_receipt call [http_receipt call 1]))) = ()

private noextract let positioned_http (call:incomplete_call) : GTot (list Server.positioned_callback) =
  match http_rows call 1uL with
  | [guard; operation] ->
      [{Server.reported_position = Some (U128.uint_to_t 0); observation = guard};
       {Server.reported_position = Some (U128.uint_to_t 1); observation = operation}]
  | _ -> []

let native_result_list_matches_the_callback (call:incomplete_call)
  : Lemma (let rows = positioned_http call in
      let report = Http.http_result_report call in
      let observed : Server.native_observation = { callback_position = Some (U128.uint_to_t 1);
        socket_token = 1uL; readiness_mask = 1ul; result = Server.HttpResult report } in
      let wrong_status = {report with result_words = Seq.upd report.result_words 0 1ul} in
      Server.check_native_observations rows [observed] /\
      not (Server.check_native_observations rows []) /\
      not (Server.check_native_observations rows [{observed with callback_position = None}]) /\
      not (Server.check_native_observations rows [{observed with socket_token = 2uL}]) /\
      not (Server.check_native_observations rows [{observed with readiness_mask = 4ul}]) /\
      not (Server.check_native_observations rows [{observed with result = Server.HttpResult wrong_status}])) = ()

let indexed_http_receipt_certifies_reported_result (call:incomplete_call)
  : Lemma (match List.nth (Server.native_observations (positioned_http call)) 0 with
      | Some report ->
          Server.position_matches 1 report.callback_position /\
          report.socket_token == 1uL /\ report.readiness_mask == 1ul /\
          Server.native_result_matches_capture report.result (Batch.CapturedHttp call)
      | None -> False) =
  let rows = positioned_http call in
  let entry = http_receipt call 1 in
  let trace = finite_receipt call [entry] in
  ledger_accepts_one_exact_http_receipt call;
  Server.receipt_justifies_native_observation rows (Server.native_observations rows) trace entry
