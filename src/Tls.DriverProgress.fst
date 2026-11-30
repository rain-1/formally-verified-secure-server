module Tls.DriverProgress

module S = FStar.Seq
module Ingress = Tls.SocketIngress
module Egress = Tls.SocketEgress
module Events = Tls.ConnectionLifetime

type phase =
  | NeedsParse
  | Serving
  | Closing

let phase_rank (value:phase) : Tot nat =
  match value with
  | NeedsParse -> 2
  | Serving -> 1
  | Closing -> 0

type drive_state = {
  wire_pending: nat;
  request_pending: nat;
  mode: phase;
  response_remaining: nat;
  output_pending: nat;
}

(* The driver reads at most once before entering the loop. A continuing
   iteration must consume wire or a head, dispatch a parse or close, stage
   response bytes, or write pending ciphertext. A blocked operation yields. *)
noextract
type drive_step (before:drive_state) =
  | Yield
  | ConsumeWire of (after:drive_state{after.wire_pending < before.wire_pending})
  | RetireHead of (after:drive_state{after.wire_pending == before.wire_pending /\
      after.request_pending < before.request_pending})
  | ParseOrClose of (after:drive_state{after.wire_pending == before.wire_pending /\
      after.request_pending == before.request_pending /\ phase_rank after.mode < phase_rank before.mode})
  | AdvanceResponse of (after:drive_state{after.wire_pending == before.wire_pending /\
      after.request_pending == before.request_pending /\ after.mode == before.mode /\
      after.response_remaining < before.response_remaining})
  | WriteOutput of (after:drive_state{after.wire_pending == before.wire_pending /\
      after.request_pending == before.request_pending /\ after.mode == before.mode /\
      after.response_remaining == before.response_remaining /\ after.output_pending < before.output_pending})

(* A supplied transition procedure represents returning operations. The
   lexicographic measure bounds internal progress during one wake. *)
noextract
let rec steps_before_yield (step:(s:drive_state -> GTot (drive_step s))) (before:drive_state)
  : GTot nat (decreases %[before.wire_pending; before.request_pending; phase_rank before.mode;
    before.response_remaining; before.output_pending]) =
  match step before with
  | Yield -> 0
  | ConsumeWire after -> 1 + steps_before_yield step after
  | RetireHead after -> 1 + steps_before_yield step after
  | ParseOrClose after -> 1 + steps_before_yield step after
  | AdvanceResponse after -> 1 + steps_before_yield step after
  | WriteOutput after -> 1 + steps_before_yield step after

noextract let precedes (before after:drive_state) : prop =
  after.wire_pending < before.wire_pending \/
  (after.wire_pending == before.wire_pending /\
   (after.request_pending < before.request_pending \/
    (after.request_pending == before.request_pending /\
     (phase_rank after.mode < phase_rank before.mode \/
      (after.mode == before.mode /\
       (after.response_remaining < before.response_remaining \/
        (after.response_remaining == before.response_remaining /\
         after.output_pending < before.output_pending)))))))

private let continuing_state (#before:drive_state) (step:drive_step before) : GTot (option drive_state) =
  match step with
  | Yield -> None
  | ConsumeWire after -> Some after
  | RetireHead after -> Some after
  | ParseOrClose after -> Some after
  | AdvanceResponse after -> Some after
  | WriteOutput after -> Some after

noextract let checked_drive_step (before after:drive_state)
  : GTot (step:drive_step before{
      (precedes before after ==> continuing_state step == Some after) /\
      (~ (precedes before after) ==> continuing_state step == None)}) =
  if after.wire_pending < before.wire_pending then ConsumeWire after
  else if after.wire_pending <> before.wire_pending then Yield
  else if after.request_pending < before.request_pending then RetireHead after
  else if after.request_pending <> before.request_pending then Yield
  else if phase_rank after.mode < phase_rank before.mode then ParseOrClose after
  else if after.mode <> before.mode then Yield
  else if after.response_remaining < before.response_remaining then AdvanceResponse after
  else if after.response_remaining <> before.response_remaining then Yield
  else if after.output_pending < before.output_pending then WriteOutput after
  else Yield

let valid_continuations_pass_guard (#before:drive_state) (step:drive_step before)
  : Lemma
      (ensures (match continuing_state step with
        | None -> True
        | Some after -> continuing_state (checked_drive_step before after) == Some after)) =
  match step with
  | Yield -> ()
  | ConsumeWire _ -> ()
  | RetireHead _ -> ()
  | ParseOrClose _ -> ()
  | AdvanceResponse _ -> ()
  | WriteOutput _ -> ()

(* A proposed continuation becomes a recursive step only when the same
   lexicographic comparison used in the Rust guard accepts its counters. *)
noextract let guarded_steps_before_yield
    (step:drive_state -> GTot (option drive_state)) (before:drive_state) : GTot nat =
  steps_before_yield (fun state ->
    match step state with
    | None -> Yield
    | Some next -> checked_drive_step state next) before

type drive_action =
  | WriteTls
  | Linger
  | Respond
  | ParseRequest
  | ReceiveTls
  | WaitRead

noextract let next_action (state:drive_state) (tls reply:bool) : Tot drive_action =
  if tls && state.output_pending <> 0 then WriteTls
  else if tls && Closing? state.mode then Linger
  else if reply then Respond
  else if NeedsParse? state.mode then ParseRequest
  else if tls then ReceiveTls
  else WaitRead

let returning_parse_makes_progress (before:drive_state) (tls reply_ready:bool) (response_length:nat)
  : Lemma
      (requires next_action before tls false == ParseRequest)
      (ensures
        (let after = {before with mode = Serving; response_remaining = response_length} in
         precedes before after /\
         next_action after tls reply_ready ==
           (if reply_ready then Respond else if tls then ReceiveTls else WaitRead))) =
  ()

let positive_tls_write_preserves_priority (before:drive_state) (reply:bool)
    (written:nat{0 < written /\ written <= before.output_pending})
  : Lemma
      (ensures
        (let after = {before with output_pending = before.output_pending - written} in
         precedes before after /\
         (next_action after true reply == WriteTls <==> written < before.output_pending) /\
         (next_action after true reply == Linger <==>
           written == before.output_pending /\ before.mode == Closing) /\
         (next_action after true reply == ReceiveTls <==>
           written == before.output_pending /\ before.mode == Serving /\ not reply))) =
  ()

(* Compose the two socket histories once the core reports a consuming
   result. The emitted bytes include a synthesized close alert when used. *)
noextract let accept_tls_input
    (before:drive_state{next_action before true false == ReceiveTls})
    (#receive_cap #send_cap:nat)
    (#received #consumed:Ingress.wire)
    (#pending:Ingress.wire{S.length pending == before.wire_pending})
    (#staged #sent:Egress.wire)
    (input_history:Ingress.ingress_history receive_cap true received consumed pending)
    (output_history:Egress.egress_history send_cap Egress.Sending staged sent S.empty)
    (count:nat{0 < count /\ count <= S.length pending})
    (terminal:bool) (appended:nat{terminal ==> appended == 0})
    (emitted:Egress.wire{S.length emitted <= send_cap})
  : GTot (after:drive_state{
      after.wire_pending == before.wire_pending - count /\
      after.request_pending == before.request_pending + appended /\
      after.mode == (if terminal then Closing else if appended <> 0 then NeedsParse else Serving) /\
      after.response_remaining == before.response_remaining /\
      after.output_pending == S.length emitted /\
      precedes before after /\
      next_action after true false ==
        (if S.length emitted <> 0 then WriteTls
         else if terminal then Linger
         else if appended <> 0 then ParseRequest else ReceiveTls)} &
    Ingress.ingress_history receive_cap (not terminal) received
      (S.append consumed (S.slice pending 0 count))
      (S.slice pending count (S.length pending)) &
    Egress.egress_history send_cap (if terminal then Egress.Closing else Egress.Sending)
      (S.append staged emitted) sent emitted) =
  let after = {
    wire_pending = before.wire_pending - count;
    request_pending = before.request_pending + appended;
    mode = if terminal then Closing else if appended <> 0 then NeedsParse else Serving;
    response_remaining = before.response_remaining;
    output_pending = S.length emitted;
  } in
  (| after, Ingress.CoreInput input_history count (not terminal),
     Egress.Stage output_history emitted terminal |)

noextract let tls_write_preserves_other_fields (before after:drive_state) : prop =
  after.wire_pending == before.wire_pending /\
  after.request_pending == before.request_pending /\
  after.mode == before.mode /\
  after.response_remaining == before.response_remaining

(* A retry leaves the queue and driver snapshot unchanged. A positive
   write records exactly the bytes the socket reported accepting. *)
noextract let account_tls_write
    (#capacity:nat) (#phase:Egress.writable_phase) (#staged #sent #pending:Egress.wire)
    (before:drive_state{before.output_pending == S.length pending /\ 0 < before.output_pending})
    (history:Egress.egress_history capacity phase staged sent pending)
    (written:option (n:nat{0 < n /\ n <= S.length pending}))
  : GTot (after:drive_state{
      tls_write_preserves_other_fields before after /\
      (match written with
       | None -> after == before
       | Some n -> after.output_pending == before.output_pending - n /\ precedes before after)} &
    Egress.egress_history capacity phase staged
      (match written with None -> sent | Some n -> S.append sent (S.slice pending 0 n))
      (match written with None -> pending | Some n -> S.slice pending n (S.length pending))) =
  match written with
  | None -> (| before, Egress.WriteRetry history |)
  | Some n ->
      (| {before with output_pending = before.output_pending - n}, Egress.SocketWrite history n |)

private let rec record_write_retries
    (#capacity:nat) (#phase:Egress.writable_phase) (#staged #sent #pending:Egress.wire)
    (history:Egress.egress_history capacity phase staged sent pending)
    (wakes:list (Events.watch_resumption Events.WatchWrite))
  : GTot (after:Egress.egress_history capacity phase staged sent pending{
      Egress.current_record_writes capacity after == Egress.current_record_writes capacity history})
      (decreases wakes) =
  match wakes with
  | [] -> history
  | (| _, resumed |) :: rest ->
      Events.a_resumption_uses_the_registered_interest resumed;
      record_write_retries (Egress.WriteRetry history) rest

noextract let writable_service =
  (queued:Egress.wire{0 < S.length queued} ->
    GTot (resumptions:list (Events.watch_resumption Events.WatchWrite) &
      written:nat{0 < written /\ written <= S.length queued}))

(* Each request for write progress represents continued writable service
   and a positive write after finitely many retries. There are no input
   or parser actions while this routine drains the queue. *)
noextract let rec drain_tls_output
    (#capacity:nat) (#phase:Egress.writable_phase) (#staged #sent #pending:Egress.wire)
    (before:drive_state{before.output_pending == S.length pending})
    (history:Egress.egress_history capacity phase staged sent pending)
    (write:writable_service)
  : GTot (after:drive_state{
      tls_write_preserves_other_fields before after /\ after.output_pending == 0} &
      writes:nat{writes <= before.output_pending} &
      drained:Egress.egress_history capacity phase staged staged S.empty{
        (let (length, previous_writes) = Egress.current_record_writes capacity history in
         Egress.current_record_writes capacity drained == (length, previous_writes + writes))})
      (decreases before.output_pending) =
  if before.output_pending = 0 then begin
    Egress.egress_conserves_staged_bytes capacity history;
    S.lemma_empty pending;
    S.append_empty_r sent;
    (| before, 0, history |)
  end else begin
    let (| retries, count |) = write pending in
    let retried = record_write_retries history retries in
    let (| next, advanced |) = account_tls_write before retried (Some count) in
    let (| after, writes, drained |) = drain_tls_output next advanced write in
    (| after, writes + 1, drained |)
  end

(* Consume one record and drain its output before the next non-write
   action. Each retry is followed by a writable resumption, which skips
   the initial read and retains the buffered input suffix. *)
noextract let receive_and_drain_tls_output
    (before:drive_state{next_action before true false == ReceiveTls})
    (#receive_cap #send_cap:nat)
    (#received #consumed:Ingress.wire)
    (#pending:Ingress.wire{S.length pending == before.wire_pending})
    (#staged #sent:Egress.wire)
    (input_history:Ingress.ingress_history receive_cap true received consumed pending)
    (output_history:Egress.egress_history send_cap Egress.Sending staged sent S.empty)
    (count:nat{0 < count /\ count <= S.length pending})
    (terminal:bool) (appended:nat{terminal ==> appended == 0})
    (emitted:Egress.wire{S.length emitted <= send_cap})
    (write:writable_service)
  : GTot (after:drive_state{
      after.wire_pending == before.wire_pending - count /\
      after.request_pending == before.request_pending + appended /\
      after.response_remaining == before.response_remaining /\
      after.output_pending == 0 /\
      next_action after true false ==
        (if terminal then Linger else if appended <> 0 then ParseRequest else ReceiveTls)} &
    writes:nat{writes <= S.length emitted} &
    Ingress.ingress_history receive_cap (not terminal) received
      (S.append consumed (S.slice pending 0 count))
      (S.slice pending count (S.length pending)) &
    drained:Egress.egress_history send_cap (if terminal then Egress.Closing else Egress.Sending)
      (S.append staged emitted) (S.append staged emitted) S.empty{
        Egress.current_record_writes send_cap drained == (S.length emitted, writes)}) =
  let (| staged_state, kept_input, queued |) =
    accept_tls_input before input_history output_history count terminal appended emitted in
  let (| after, writes, drained |) = drain_tls_output staged_state queued write in
  (| after, writes, kept_input, drained |)
