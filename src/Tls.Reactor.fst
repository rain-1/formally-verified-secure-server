module Tls.Reactor

module S = FStar.Seq
module Driver = Tls.DriverProgress
module Hs = Tls.HandshakeDriver
module App = Tls.ApplicationDriver
module HsBytes = Tls.HandshakeBytes
module AppBytes = Tls.ApplicationBytes
module Bytes = Tls.DriverBytes
module Ingress = Tls.SocketIngress
module Egress = Tls.SocketEgress
module Events = Tls.ConnectionLifetime

type state =
  | Handshaking of (c:Hs.connection{c.position <> Hs.Application})
  | Established of App.connection

let socket (c:state) : Tot Hs.connection =
  match c with
  | Handshaking before -> before
  | Established after -> after.socket

let driving (c:state) : Tot bool = (socket c).position = Hs.Driving

let handshake_destination (c:Hs.connection) : Tot state =
  if c.position = Hs.Application then Established (App.enter c) else Handshaking c

noextract type observations : nat -> state -> Type0 =
  | HandshakeHistory :
      #at:nat -> #c:Hs.connection{c.position <> Hs.Application} ->
      trace:Hs.history at c -> HsBytes.observed_history at c trace ->
      observations at (Handshaking c)
  | ApplicationHistory :
      #at:nat -> #c:App.connection -> trace:App.history at c -> AppBytes.observed_history at c trace ->
      observations at (Established c)

noextract type transition (at:nat) : state -> state -> Type0 =
  | HandshakeStep :
      #before:Hs.connection{before.position <> Hs.Application} -> event:Hs.event ->
      after:Hs.connection{Hs.next before at event == Some after} ->
      bytes:Bytes.bytes{S.length bytes == HsBytes.observed_length before after event} ->
      transition at (Handshaking before) (handshake_destination after)
  | ApplicationStep :
      #before:App.connection -> event:App.event ->
      after:App.connection{App.next before at event == Some after} ->
      bytes:Bytes.bytes{S.length bytes == AppBytes.observed_length before after event} ->
      transition at (Established before) (Established after)

noextract let accepted (at:nat) (aes_enabled:bool) : GTot (observations at (Handshaking (Hs.accept at aes_enabled))) =
  HandshakeHistory (Hs.Accept at aes_enabled) (HsBytes.ObserveAccept at aes_enabled)

#set-options "--fuel 2 --ifuel 1 --split_queries always --z3rlimit 350"

noextract let advance (#earlier:nat) (#before #after:state)
    (prior:observations earlier before) (at:nat{earlier <= at}) (step:transition at before after)
  : GTot (observations at after) =
  match step with
  | HandshakeStep event next bytes ->
      let HandshakeHistory trace seen = prior in
      let history = Hs.Step trace at event next in
      let observed = HsBytes.ObserveStep seen at event next bytes in
      if next.position = Hs.Application then
        ApplicationHistory (App.FromHandshake history) (AppBytes.HandshakeBytes history observed)
      else HandshakeHistory history observed
  | ApplicationStep event next bytes ->
      let ApplicationHistory trace seen = prior in
      ApplicationHistory (App.Step trace at event next) (AppBytes.ObserveStep seen at event next bytes)

let continuing_step_decreases (#earlier:nat) (#before #after:state)
    (prior:observations earlier before) (at:nat) (step:transition at before after)
  : Lemma
      (requires driving before /\ driving after)
      (ensures Driver.precedes (socket before).drive (socket after).drive) =
  match step with
  | HandshakeStep event next _ ->
      let HandshakeHistory trace _ = prior in
      Hs.reachable_handshake_has_no_http_work trace;
      Hs.next_preserves_handshake_invariant (socket before) next at event
  | ApplicationStep event next _ ->
      let Established previous = before in
      let ApplicationHistory trace _ = prior in
      App.reachable_application_driver trace;
      App.next_preserves_driver previous next at event

noextract let readiness (#at:nat) (#before #after:state) (step:transition at before after) : Tot bool =
  match step with
  | HandshakeStep event _ _ -> Hs.SocketReady? event
  | ApplicationStep (App.Transport event) _ _ -> Hs.SocketReady? event
  | _ -> false

private let transport_action (event:Hs.event) : Tot (option Driver.drive_action) =
  match event with
  | Hs.SocketWrite _ _ -> Some Driver.WriteTls
  | Hs.TlsResult _ _ | Hs.AwaitInput _ -> Some Driver.ReceiveTls
  | Hs.HalfClose _ _ -> Some Driver.Linger
  | Hs.SocketReady _ _ | Hs.Sweep | Hs.StopServer -> None

noextract let transition_action (#at:nat) (#before #after:state) (step:transition at before after)
  : Tot (option Driver.drive_action) =
  match step with
  | HandshakeStep event _ _ -> transport_action event
  | ApplicationStep event _ _ ->
      (match event with
       | App.Transport transport -> transport_action transport
       | App.Input _ _ -> Some Driver.ReceiveTls
       | App.Parse _ | App.ParseFailed -> Some Driver.ParseRequest
       | App.Seal | App.SealFailed | App.RetireKeepAlive | App.RetireAndClose _ -> Some Driver.Respond)

noextract let action (state:state) : Tot Driver.drive_action =
  let c = socket state in
  Driver.next_action c.drive true c.reply_active

let driving_uses_selected_action (#at:nat) (#before #after:state)
    (step:transition at before after)
  : Lemma
      (requires driving before)
      (ensures not (readiness step) /\ transition_action step == Some (action before)) =
  match step with
  | HandshakeStep event _ _ ->
      (match event with
       | Hs.SocketWrite _ _ | Hs.TlsResult _ _ | Hs.AwaitInput _ | Hs.HalfClose _ _
       | Hs.SocketReady _ _ | Hs.Sweep | Hs.StopServer -> ())
  | ApplicationStep event _ _ ->
      (match event with
       | App.Transport transport ->
           (match transport with
            | Hs.SocketWrite _ _ | Hs.TlsResult _ _ | Hs.AwaitInput _ | Hs.HalfClose _ _
            | Hs.SocketReady _ _ | Hs.Sweep | Hs.StopServer -> ())
       | App.Input _ _ | App.Parse _ | App.ParseFailed | App.Seal | App.SealFailed
       | App.RetireKeepAlive | App.RetireAndClose _ -> ())

noextract type guarded_action (at:nat) (before after:state) =
  step:transition at before after{driving before /\ not (readiness step) /\
    transition_action step == Some (action before) /\
    (driving after ==> Driver.precedes (socket before).drive (socket after).drive)}

(* A wake ends at its first non-driving state. The observations at the end
   are built by extending the supplied history with these exact steps. *)
noextract type wake_steps (#initial_time:nat) (#initial:state) (prior:observations initial_time initial)
    : later:nat -> after:state -> observations later after -> Type0 =
  | Parked : stopped:unit{not (driving initial)} -> wake_steps prior initial_time initial prior
  | Continue :
      at:nat{initial_time <= at} -> next:state ->
      step:guarded_action at initial next ->
      #later:nat -> #after:state -> #seen:observations later after ->
      wake_steps (advance prior at step) later after seen -> wake_steps prior later after seen

(* Each supplied operation returns a legal transition. The recursion uses
   the same order as the Rust loop guard, including the Finished handoff. *)
noextract type drive_operation =
  #at:nat -> before:state{driving before} -> observations at before ->
  GTot (later:nat{at <= later} & after:state & transition later before after)

noextract let rec finish_wake (perform:drive_operation) (#at:nat) (before:state)
    (prior:observations at before)
  : GTot (later:nat{at <= later} & after:state{not (driving after)} &
      seen:observations later after & wake_steps prior later after seen)
      (decreases %[(socket before).drive.wire_pending; (socket before).drive.request_pending;
        Driver.phase_rank (socket before).drive.mode; (socket before).drive.response_remaining;
        (socket before).drive.output_pending]) =
  if driving before then
    let (| later, next, step |) = perform before prior in
    driving_uses_selected_action step;
    let seen = advance prior later step in
    if driving next then (
      continuing_step_decreases prior later step;
      let (| ended, after, history, remaining |) = finish_wake perform next seen in
      (| ended, after, history, Continue later next step remaining |)
    ) else (| later, next, seen, Continue later next step (Parked ()) |)
  else (| at, before, prior, Parked () |)

noextract type poll_history : #at:nat -> #c:state -> observations at c -> Type0 =
  | Accept : at:nat -> aes_enabled:bool -> poll_history (accepted at aes_enabled)
  | Poll :
      #earlier:nat -> #before:state{not (driving before)} -> #prior:observations earlier before ->
      poll_history prior -> at:nat{earlier <= at} -> #resumed:state ->
      first:transition at before resumed ->
      #later:nat -> #after:state{not (driving after)} -> #seen:observations later after ->
      wake_steps (advance prior at first) later after seen -> poll_history seen

(* The first operation is the poll notification, expiry sweep, or server
   stop. A stale event or removal completes without running the driver. *)
noextract let run_poll_event (perform:drive_operation) (#earlier:nat)
    (#before:state{not (driving before)}) (#prior:observations earlier before)
    (history:poll_history prior) (at:nat{earlier <= at}) (#resumed:state)
    (first:transition at before resumed)
  : GTot (later:nat{at <= later} & after:state{not (driving after)} &
      seen:observations later after & wake_steps (advance prior at first) later after seen & poll_history seen) =
  let (| later, after, seen, rest |) = finish_wake perform resumed (advance prior at first) in
  (| later, after, seen, rest, Poll history at first rest |)

noextract type stream = {
  supplied: Bytes.bytes;
  processed: Bytes.bytes;
  pending: suffix:Bytes.bytes{supplied == S.append processed suffix};
}

noextract type connection_streams = {
  wire: stream;
  request: stream;
  output: stream;
  discarded: Bytes.bytes;
}

private let has_bytes (stream:stream) (supplied processed pending:Bytes.bytes) : prop =
  stream.supplied == supplied /\ stream.processed == processed /\ stream.pending == pending

noextract let matches_observations (#at:nat) (#c:state) (seen:observations at c)
    (streams:connection_streams) : prop =
  match seen with
  | HandshakeHistory _ observed ->
      let ledger = HsBytes.collect_observed_bytes observed in
      has_bytes streams.wire ledger.wire.received ledger.wire.consumed ledger.wire.pending /\
      has_bytes streams.request S.empty S.empty S.empty /\
      has_bytes streams.output ledger.output.staged ledger.output.written ledger.output.queued /\
      streams.discarded == ledger.discarded
  | ApplicationHistory _ observed ->
      let ledger = AppBytes.collect_observed_bytes observed in
      has_bytes streams.wire ledger.wire.received ledger.wire.consumed ledger.wire.pending /\
      has_bytes streams.request ledger.request.received ledger.request.consumed ledger.request.pending /\
      has_bytes streams.output ledger.output.staged ledger.output.written ledger.output.queued /\
      streams.discarded == ledger.discarded

noextract let streams_at_poll_boundary (#at:nat) (#c:state) (#seen:observations at c)
    (_:poll_history seen) : GTot (streams:connection_streams{matches_observations seen streams}) =
  match seen with
  | HandshakeHistory _ observed ->
      let ledger = HsBytes.collect_observed_bytes observed in
      Ingress.ingress_conserves_received_bytes 16700 ledger.wire.ingress;
      Egress.egress_conserves_staged_bytes 20480 ledger.output.egress;
      S.append_empty_l #FStar.UInt8.t S.empty;
      { wire = {supplied = ledger.wire.received; processed = ledger.wire.consumed; pending = ledger.wire.pending};
        request = {supplied = S.empty; processed = S.empty; pending = S.empty};
        output = {supplied = ledger.output.staged; processed = ledger.output.written; pending = ledger.output.queued};
        discarded = ledger.discarded }
  | ApplicationHistory _ observed ->
      let Established app = c in
      let ledger = AppBytes.collect_observed_bytes observed in
      AppBytes.byte_streams_are_conserved app ledger;
      { wire = {supplied = ledger.wire.received; processed = ledger.wire.consumed; pending = ledger.wire.pending};
        request = {supplied = ledger.request.received; processed = ledger.request.consumed; pending = ledger.request.pending};
        output = {supplied = ledger.output.staged; processed = ledger.output.written; pending = ledger.output.queued};
        discarded = ledger.discarded }

noextract let pending_wire (#at:nat) (#c:state) (seen:observations at c)
  : GTot (data:Bytes.bytes{S.length data == (socket c).drive.wire_pending}) =
  match seen with
  | HandshakeHistory _ observed -> (HsBytes.collect_observed_bytes observed).wire.pending
  | ApplicationHistory _ observed -> (AppBytes.collect_observed_bytes observed).wire.pending

noextract let queued_wire (#at:nat) (#c:state) (seen:observations at c)
  : GTot (data:Bytes.bytes{S.length data == (socket c).drive.output_pending}) =
  match seen with
  | HandshakeHistory _ observed -> (HsBytes.collect_observed_bytes observed).output.queued
  | ApplicationHistory _ observed -> (AppBytes.collect_observed_bytes observed).output.queued

noextract let written_wire (#at:nat) (#c:state) (seen:observations at c) : GTot Bytes.bytes =
  match seen with
  | HandshakeHistory _ observed -> (HsBytes.collect_observed_bytes observed).output.written
  | ApplicationHistory _ observed -> (AppBytes.collect_observed_bytes observed).output.written

noextract let discarded_wire (#at:nat) (#c:state) (seen:observations at c) : GTot Bytes.bytes =
  match seen with
  | HandshakeHistory _ observed -> (HsBytes.collect_observed_bytes observed).discarded
  | ApplicationHistory _ observed -> (AppBytes.collect_observed_bytes observed).discarded

noextract let transport_event (#at:nat) (#before #after:state) (step:transition at before after)
  : Tot (option Hs.event) =
  match step with
  | HandshakeStep event _ _ | ApplicationStep (App.Transport event) _ _ -> Some event
  | _ -> None

noextract let observation_bytes (#at:nat) (#before #after:state) (step:transition at before after)
  : Tot Bytes.bytes =
  match step with
  | HandshakeStep _ _ bytes | ApplicationStep _ _ bytes -> bytes

private let read_start (c:state) : Tot nat =
  if (socket c).position = Hs.Lingering then 0 else (socket c).drive.wire_pending

private let read_capacity (c:state) : Tot nat =
  if (socket c).position = Hs.Lingering then 1024 else 16700

private let io_result_or_retry (read:option Hs.io_result) : Tot Hs.io_result =
  match read with
  | None -> Hs.Retry
  | Some result -> result

private let read_allowed (before:state) (ready:Events.socket_readiness) (read:option Hs.io_result) : prop =
  (Some? read <==> Events.decide_event (socket before).registered ready == Events.Drive true) /\
  (match read with | Some (Hs.Transferred count) -> read_start before + count <= read_capacity before | _ -> True)

private let read_length (read:option Hs.io_result) : Tot nat =
  match read with | Some (Hs.Transferred count) -> count | _ -> 0

noextract let read_updates (#earlier #later:nat) (#before #after:state)
    (prior:observations earlier before) (seen:observations later after)
    (read:option Hs.io_result) (data:Bytes.bytes) : prop =
  match read with
  | Some (Hs.Transferred _) ->
      (if (socket before).position = Hs.Waiting then
         pending_wire seen == S.append (pending_wire prior) data /\
         discarded_wire seen == discarded_wire prior
       else pending_wire seen == pending_wire prior /\
         discarded_wire seen == S.append (discarded_wire prior) data)
  | _ -> pending_wire seen == pending_wire prior /\ discarded_wire seen == discarded_wire prior

private let observe_socket_bytes
    (#earlier:nat) (#before:state{(socket before).position == Hs.Waiting \/ (socket before).position == Hs.Lingering})
    (prior:observations earlier before) (at:nat{earlier <= at}) (ready:Events.socket_readiness)
    (read:option Hs.io_result{read_allowed before ready read}) (data:Bytes.bytes{S.length data == read_length read})
  : GTot (after:state & step:transition at before after{
      transport_event step == Some (Hs.SocketReady ready (io_result_or_retry read)) /\
      observation_bytes step == data /\
      read_updates prior (advance prior at step) read data}) =
  let event = Hs.SocketReady ready (io_result_or_retry read) in
  match prior with
  | HandshakeHistory trace _ ->
      Hs.reachable_handshake_has_no_http_work trace;
      let Handshaking c = before in
      (match Hs.next c at event with
       | Some next -> (| handshake_destination next, HandshakeStep #at #c event next data |)
       | None -> assert False; FStar.Pervasives.false_elim ())
  | ApplicationHistory trace _ ->
      App.reachable_application_driver trace;
      let Established c = before in
      (match App.next c at (App.Transport event) with
       | Some next -> (| Established next, ApplicationStep #at #c (App.Transport event) next data |)
       | None -> assert False; FStar.Pervasives.false_elim ())

(* A skipped read has no syscall result. The low-level readiness event
   ignores its read field in that case. A readable wake carries exactly
   the checked result and the bytes of its reported positive prefix. *)
noextract let observe_socket_ready
    (#earlier:nat) (#before:state{(socket before).position == Hs.Waiting \/ (socket before).position == Hs.Lingering})
    (prior:observations earlier before) (at:nat{earlier <= at}) (ready:Events.socket_readiness)
    (read:option Hs.io_result{read_allowed before ready read})
    (buffer:Bytes.bytes{
      match read with
      | Some (Hs.Transferred _) ->
          S.length buffer == read_capacity before /\
          ((socket before).position == Hs.Waiting ==>
            S.slice buffer 0 (read_start before) == pending_wire prior)
      | _ -> buffer == S.empty})
  : GTot (after:state & step:transition at before after{
      transport_event step == Some (Hs.SocketReady ready (io_result_or_retry read)) /\
      observation_bytes step ==
        (match read with
         | Some (Hs.Transferred count) -> S.slice buffer (read_start before) (read_start before + count)
         | _ -> S.empty) /\
      (let seen = advance prior at step in
       match read with
       | Some (Hs.Transferred count) ->
           (if (socket before).position = Hs.Waiting then
              pending_wire seen == S.slice buffer 0 (read_start before + count) /\
              discarded_wire seen == discarded_wire prior
            else pending_wire seen == pending_wire prior /\
              discarded_wire seen == S.append (discarded_wire prior) (observation_bytes step))
       | _ -> pending_wire seen == pending_wire prior /\ discarded_wire seen == discarded_wire prior)}) =
  let data : (data:Bytes.bytes{
      S.length data == read_length read /\
      (match read with
       | Some (Hs.Transferred count) ->
           data == S.slice buffer (read_start before) (read_start before + count) /\
           ((socket before).position == Hs.Waiting ==>
             S.append (pending_wire prior) data == S.slice buffer 0 (read_start before + count))
       | _ -> data == S.empty)}) =
    match read with
    | Some (Hs.Transferred count) ->
        if (socket before).position = Hs.Waiting then
          Bytes.socket_read_prefix #16700 #(read_start before) (pending_wire prior) count buffer
        else (
          S.lemma_len_slice buffer 0 count;
          S.slice buffer 0 count
        )
    | _ -> S.empty in
  let (| after, step |) = observe_socket_bytes prior at ready read data in
  (match read with | Some (Hs.Transferred _) -> () | _ -> ());
  (| after, step |)

(* The write callback sees the exact currently queued span. Only positive,
   in-bounds results advance it, and the transition records the exact count. *)
noextract let observe_socket_write
    (#earlier:nat) (#before:state{driving before /\ action before == Driver.WriteTls})
    (prior:observations earlier before) (at:nat{earlier <= at})
    (offered:Bytes.bytes{offered == queued_wire prior})
    (write:Hs.io_result{match write with | Hs.Transferred count -> count <= S.length offered | _ -> True})
    (registered_ok:bool)
  : GTot (after:state & step:transition at before after{
      transport_event step == Some (Hs.SocketWrite write registered_ok) /\ observation_bytes step == S.empty /\
      queued_wire (advance prior at step) ==
        (match write with
         | Hs.Transferred count -> S.slice offered count (S.length offered)
         | _ -> offered) /\
      written_wire (advance prior at step) ==
        (match write with
         | Hs.Transferred count -> S.append (written_wire prior) (S.slice offered 0 count)
         | _ -> written_wire prior)}) =
  let event = Hs.SocketWrite write registered_ok in
  match prior with
  | HandshakeHistory trace _ ->
      Hs.reachable_handshake_has_no_http_work trace;
      let Handshaking c = before in
      (match Hs.next c at event with
       | Some next -> (| handshake_destination next, HandshakeStep #at #c event next S.empty |)
       | None -> assert False; FStar.Pervasives.false_elim ())
  | ApplicationHistory trace _ ->
      App.reachable_application_driver trace;
      let Established c = before in
      (match App.next c at (App.Transport event) with
       | Some next -> (| Established next, ApplicationStep #at #c (App.Transport event) next S.empty |)
       | None -> assert False; FStar.Pervasives.false_elim ())

(* The borrowed Rust observation exposes only the bytes transferred.
   Its positive count is therefore the length of that slice. *)
type observed_transfer =
  | TransferSkipped
  | TransferRetry
  | TransferBytes of (data:Bytes.bytes{0 < S.length data})
  | TransferError

noextract let transfer_result (seen:observed_transfer) : Tot (option Hs.io_result) =
  match seen with
  | TransferSkipped -> None
  | TransferRetry -> Some Hs.Retry
  | TransferBytes data -> Some (Hs.Transferred (S.length data))
  | TransferError -> Some Hs.IoFailed

let transfer_bytes (seen:observed_transfer) : Tot Bytes.bytes =
  match seen with
  | TransferBytes data -> data
  | _ -> S.empty

noextract let observe_live_read
    (#earlier:nat) (#before:state{(socket before).position == Hs.Waiting \/ (socket before).position == Hs.Lingering})
    (prior:observations earlier before) (at:nat{earlier <= at}) (ready:Events.socket_readiness)
    (transfer:observed_transfer{read_allowed before ready (transfer_result transfer)})
  : GTot (after:state & step:transition at before after{
      transport_event step == Some (Hs.SocketReady ready (io_result_or_retry (transfer_result transfer))) /\
      observation_bytes step == transfer_bytes transfer /\
      read_updates prior (advance prior at step) (transfer_result transfer) (transfer_bytes transfer)}) =
  observe_socket_bytes prior at ready (transfer_result transfer) (transfer_bytes transfer)

noextract let observe_live_write
    (#earlier:nat) (#before:state{driving before /\ action before == Driver.WriteTls})
    (prior:observations earlier before) (at:nat{earlier <= at})
    (offered:Bytes.bytes{offered == queued_wire prior})
    (transfer:observed_transfer{not (TransferSkipped? transfer) /\
      (match transfer with
       | TransferBytes data -> S.length data <= S.length offered /\ data == S.slice offered 0 (S.length data)
       | _ -> True)})
    (registered_ok:bool)
  : GTot (after:state & step:transition at before after{
      transport_event step == Some (Hs.SocketWrite (io_result_or_retry (transfer_result transfer)) registered_ok) /\
      queued_wire (advance prior at step) == S.slice offered (S.length (transfer_bytes transfer)) (S.length offered) /\
      written_wire (advance prior at step) == S.append (written_wire prior) (transfer_bytes transfer)}) =
  let write = io_result_or_retry (transfer_result transfer) in
  let (| after, step |) = observe_socket_write prior at offered write registered_ok in
  (match transfer with
   | TransferBytes _ -> ()
   | _ -> S.slice_length offered; S.append_empty_r (written_wire prior));
  (| after, step |)

noextract let pending_request (#at:nat) (#c:App.connection) (seen:observations at (Established c))
  : GTot (data:Bytes.bytes{S.length data == c.socket.drive.request_pending}) =
  let ApplicationHistory _ history = seen in
  (AppBytes.collect_observed_bytes history).request.pending

type observed_parse =
  | ParseIncomplete
  | ParseReply of App.reply
  | ParseError

let parse_event (report:observed_parse) : Tot App.event =
  match report with
  | ParseIncomplete -> App.Parse None
  | ParseReply reply -> App.Parse (Some reply)
  | ParseError -> App.ParseFailed

noextract let observe_live_parse
    (#earlier:nat) (#c:App.connection{driving (Established c) /\ action (Established c) == Driver.ParseRequest})
    (prior:observations earlier (Established c)) (at:nat{earlier <= at})
    (request:Bytes.bytes{request == pending_request prior})
    (report:observed_parse{match report with | ParseReply reply -> reply.consumed <= S.length request | _ -> True})
  : GTot (after:App.connection{App.next c at (parse_event report) == Some after} &
      step:transition at (Established c) (Established after){
      step == ApplicationStep (parse_event report) after S.empty /\
      pending_request (advance prior at step) == request /\
      (match report with
       | ParseReply reply -> after.active_reply == Some reply
       | ParseError -> after.socket.position == Hs.Removed
       | ParseIncomplete -> after.active_reply == None)}) =
  let ApplicationHistory trace _ = prior in
  App.reachable_application_driver trace;
  let event = parse_event report in
  match App.next c at event with
  | Some next -> (| next, ApplicationStep event next S.empty |)
  | None -> assert False; FStar.Pervasives.false_elim ()

noextract let observe_live_seal
    (#earlier:nat) (#c:App.connection{driving (Established c) /\ action (Established c) == Driver.Respond /\
        0 < c.socket.drive.response_remaining})
    (prior:observations earlier (Established c)) (at:nat{earlier <= at})
    (plaintext:Bytes.bytes{S.length plaintext ==
      (if c.socket.drive.response_remaining <= 16384 then c.socket.drive.response_remaining else 16384)})
    (ciphertext:Bytes.bytes{S.length ciphertext == S.length plaintext + 22})
  : GTot (after:App.connection{App.next c at App.Seal == Some after} &
      step:transition at (Established c) (Established after){
      step == ApplicationStep App.Seal after ciphertext /\
      after.active_reply == c.active_reply /\
      after.socket.drive.response_remaining + S.length plaintext == c.socket.drive.response_remaining /\
      queued_wire (advance prior at step) == ciphertext /\
      pending_request (advance prior at step) == pending_request prior}) =
  let ApplicationHistory trace _ = prior in
  App.reachable_application_driver trace;
  match App.next c at App.Seal with
  | Some next -> (| next, ApplicationStep App.Seal next ciphertext |)
  | None -> assert False; FStar.Pervasives.false_elim ()

noextract let observe_live_retirement
    (#earlier:nat) (#c:App.connection{driving (Established c) /\ action (Established c) == Driver.Respond /\
        c.socket.drive.response_remaining == 0})
    (prior:observations earlier (Established c)) (at:nat{earlier <= at})
    (reply:App.reply{c.active_reply == Some reply /\ not reply.close})
  : GTot (after:App.connection{App.next c at App.RetireKeepAlive == Some after} &
      step:transition at (Established c) (Established after){
      step == ApplicationStep App.RetireKeepAlive after S.empty /\ after.active_reply == None /\
      (let request = pending_request prior in
       pending_request (advance prior at step) == S.slice request reply.consumed (S.length request))}) =
  let ApplicationHistory trace _ = prior in
  App.reachable_application_driver trace;
  match App.next c at App.RetireKeepAlive with
  | Some next -> (| next, ApplicationStep App.RetireKeepAlive next S.empty |)
  | None -> assert False; FStar.Pervasives.false_elim ()

noextract let observe_live_close_output
    (#earlier:nat) (#c:App.connection{driving (Established c) /\ action (Established c) == Driver.Respond /\
        c.socket.drive.response_remaining == 0})
    (prior:observations earlier (Established c)) (at:nat{earlier <= at})
    (reply:App.reply{c.active_reply == Some reply /\ reply.close})
    (output:Bytes.bytes{S.length output == 0 \/ S.length output == 24})
  : GTot (after:App.connection{
      App.next c at (App.RetireAndClose (App.CloseOutput (S.length output))) == Some after} &
      step:transition at (Established c) (Established after){
      step == ApplicationStep (App.RetireAndClose (App.CloseOutput (S.length output))) after output /\
      after.active_reply == None /\ pending_request (advance prior at step) == pending_request prior /\
      queued_wire (advance prior at step) == output /\
      action (Established after) == (if S.length output = 0 then Driver.Linger else Driver.WriteTls)}) =
  let ApplicationHistory trace _ = prior in
  App.reachable_application_driver trace;
  let event = App.RetireAndClose (App.CloseOutput (S.length output)) in
  match App.next c at event with
  | Some next -> (| next, ApplicationStep event next output |)
  | None -> assert False; FStar.Pervasives.false_elim ()

noextract let observe_live_half_close
    (#earlier:nat) (#before:state{driving before /\ action before == Driver.Linger})
    (prior:observations earlier before) (at:nat{earlier <= at}) (shutdown_ok registered_ok:bool)
  : GTot (after:state & step:transition at before after{
      transport_event step == Some (Hs.HalfClose shutdown_ok registered_ok) /\
      pending_wire (advance prior at step) == pending_wire prior /\
      written_wire (advance prior at step) == written_wire prior /\
      (socket after).position ==
        (if shutdown_ok && ((socket before).registered = Events.WatchRead || registered_ok)
         then Hs.Lingering else Hs.Removed)}) =
  let event = Hs.HalfClose shutdown_ok registered_ok in
  match prior with
  | HandshakeHistory trace _ ->
      Hs.reachable_handshake_has_no_http_work trace;
      let Handshaking c = before in
      (match Hs.next c at event with
       | Some next -> (| handshake_destination next, HandshakeStep #at #c event next S.empty |)
       | None -> assert False; FStar.Pervasives.false_elim ())
  | ApplicationHistory trace _ ->
      App.reachable_application_driver trace;
      let Established c = before in
      (match App.next c at (App.Transport event) with
       | Some next -> (| Established next, ApplicationStep #at #c (App.Transport event) next S.empty |)
       | None -> assert False; FStar.Pervasives.false_elim ())

type dispatch_outcome =
  | Ignored
  | Hangup
  | DriveFailed
  | InterestUnchanged
  | InterestChanged of Events.socket_interest
  | RegistrationFailed of Events.socket_interest

let retained_interest (registered:Events.socket_interest) (outcome:dispatch_outcome)
  : Tot (option Events.socket_interest) =
  match outcome with
  | Ignored | InterestUnchanged -> Some registered
  | InterestChanged requested -> Some requested
  | Hangup | DriveFailed | RegistrationFailed _ -> None

private let parked_interest (c:state) : Tot (option Events.socket_interest) =
  if (socket c).position = Hs.Removed then None else Some (socket c).registered

private let driver_outcome (registered:Events.socket_interest) (outcome:dispatch_outcome) : prop =
  match outcome with
  | Ignored | Hangup -> False
  | InterestChanged interest | RegistrationFailed interest -> interest <> registered
  | _ -> True

noextract let matches_readiness (registered:Events.socket_interest) (ready:Events.socket_readiness)
    (outcome:dispatch_outcome) : prop =
  match Events.decide_event registered ready with
  | Events.Ignore -> outcome == Ignored
  | Events.Remove -> outcome == Hangup
  | Events.Drive _ -> driver_outcome registered outcome

private let watch_outcome (registered:Events.socket_interest)
    (request:option (Events.socket_interest & bool))
  : Tot (outcome:dispatch_outcome{driver_outcome registered outcome}) =
  match request with
  | None -> DriveFailed
  | Some (interest, registered_ok) ->
      if registered = interest then InterestUnchanged
      else if registered_ok then InterestChanged interest
      else RegistrationFailed interest

private let transport_watch_request (event:Hs.event) : Tot (option (Events.socket_interest & bool)) =
  match event with
  | Hs.SocketWrite Hs.Retry registered_ok -> Some (Events.WatchWrite, registered_ok)
  | Hs.TlsResult Hs.NeedMore registered_ok
  | Hs.AwaitInput registered_ok
  | Hs.HalfClose true registered_ok -> Some (Events.WatchRead, registered_ok)
  | _ -> None

private let drive_watch_request (#at:nat) (#before #after:state) (step:transition at before after)
  : Tot (option (Events.socket_interest & bool)) =
  match step with
  | HandshakeStep event _ _ | ApplicationStep (App.Transport event) _ _ -> transport_watch_request event
  | ApplicationStep (App.Input App.NeedMore registered_ok) _ _ -> Some (Events.WatchRead, registered_ok)
  | _ -> None

let driving_keeps_or_returns_watch (#at:nat) (#before #after:state)
    (step:transition at before after)
  : Lemma
      (requires driving before)
      (ensures
        (let registered = (socket before).registered in
         if driving after then (socket after).registered == registered
         else retained_interest registered (watch_outcome registered (drive_watch_request step)) == parked_interest after)) =
  match step with
  | HandshakeStep event _ _ ->
      (match event with
       | Hs.SocketWrite write _ -> (match write with | Hs.Retry | Hs.IoFailed | Hs.Transferred _ -> ())
       | Hs.TlsResult result _ ->
           (match result with
            | Hs.InputFailed | Hs.NeedMore | Hs.ServerFlight _ _ _ | Hs.CompatibilityCcs
            | Hs.ClientFinished _ | Hs.TerminalInput _ _ | Hs.ShutdownOutputFailed _ -> ())
       | Hs.HalfClose shutdown_ok _ -> if shutdown_ok then () else ()
       | Hs.SocketReady _ _ | Hs.AwaitInput _ | Hs.Sweep | Hs.StopServer -> ())
  | ApplicationStep event _ _ ->
      (match event with
       | App.Transport transport ->
           (match transport with
            | Hs.SocketWrite write _ -> (match write with | Hs.Retry | Hs.IoFailed | Hs.Transferred _ -> ())
            | Hs.HalfClose shutdown_ok _ -> if shutdown_ok then () else ()
            | Hs.SocketReady _ _ | Hs.TlsResult _ _ | Hs.AwaitInput _ | Hs.Sweep | Hs.StopServer -> ())
       | App.Input input _ ->
           (match input with
            | App.InputFailed | App.NeedMore | App.Delivered _ _ | App.Terminal _ _ | App.ShutdownOutputFailed _ -> ())
       | App.Parse reply -> (match reply with | None | Some _ -> ())
       | App.RetireAndClose close -> (match close with | App.CloseFailed | App.CloseOutput _ -> ())
       | App.ParseFailed | App.Seal | App.SealFailed | App.RetireKeepAlive -> ())

private let parked_wake_is_empty
    (#start:nat) (#before #after:state) (#prior:observations start before)
    (#later:nat) (#seen:observations later after) (wake:wake_steps prior later after seen)
  : Lemma (requires not (driving before)) (ensures after == before) =
  match wake with
  | Parked _ -> ()
  | Continue _ _ _ _ -> ()

noextract let rec final_watch_request
    (#start:nat) (#before:state) (#prior:observations start before)
    (#later:nat) (#after:state) (#seen:observations later after)
    (wake:wake_steps prior later after seen)
  : GTot (option (Events.socket_interest & bool)) (decreases wake) =
  match wake with
  | Parked _ -> None
  | Continue _ next step rest ->
      if driving next then final_watch_request rest else drive_watch_request step

(* Interest is installed outside the driver, after the last operation of
   the wake. All preceding actions keep the original poll registration. *)
noextract let rec completed_drive_outcome
    (#start:nat) (#before:state{driving before}) (#prior:observations start before)
    (#later:nat) (#after:state) (#seen:observations later after)
    (wake:wake_steps prior later after seen)
  : GTot (outcome:dispatch_outcome{
      driver_outcome (socket before).registered outcome /\
      outcome == watch_outcome (socket before).registered (final_watch_request wake) /\
      retained_interest (socket before).registered outcome == parked_interest after})
      (decreases wake) =
  match wake with
  | Parked _ -> assert False; FStar.Pervasives.false_elim ()
  | Continue at next step rest ->
      driving_keeps_or_returns_watch step;
      if driving next then completed_drive_outcome rest
      else (
        parked_wake_is_empty rest;
        watch_outcome (socket before).registered (drive_watch_request step)
      )

noextract let observe_socket_dispatch
    (#earlier:nat) (#before:state{(socket before).position == Hs.Waiting \/ (socket before).position == Hs.Lingering})
    (prior:observations earlier before) (at:nat{earlier <= at})
    (ready:Events.socket_readiness) (read:Hs.io_result) (#resumed:state)
    (first:transition at before resumed{transport_event first == Some (Hs.SocketReady ready read)})
    (#later:nat) (#after:state) (#seen:observations later after)
    (wake:wake_steps (advance prior at first) later after seen)
  : GTot (outcome:dispatch_outcome{
      matches_readiness (socket before).registered ready outcome /\
      (Events.Drive? (Events.decide_event (socket before).registered ready) ==>
        outcome ==
          (if driving resumed then watch_outcome (socket before).registered (final_watch_request wake)
           else if (socket resumed).position = Hs.Removed then DriveFailed else InterestUnchanged)) /\
      retained_interest (socket before).registered outcome == parked_interest after}) =
  let registered = (socket before).registered in
  let decision = Events.decide_event registered ready in
  assert ((socket resumed).registered == registered);
  match decision with
  | Events.Ignore ->
      assert (not (driving resumed));
      parked_wake_is_empty wake;
      Ignored
  | Events.Remove ->
      assert ((socket resumed).position == Hs.Removed);
      parked_wake_is_empty wake;
      Hangup
  | Events.Drive _ ->
      if driving resumed then completed_drive_outcome wake
      else (
        parked_wake_is_empty wake;
        if (socket resumed).position = Hs.Removed then DriveFailed else InterestUnchanged
      )

noextract let run_socket_dispatch (perform:drive_operation)
    (#earlier:nat) (#before:state{(socket before).position == Hs.Waiting \/ (socket before).position == Hs.Lingering})
    (#prior:observations earlier before) (history:poll_history prior) (at:nat{earlier <= at})
    (ready:Events.socket_readiness) (read:Hs.io_result) (#resumed:state)
    (first:transition at before resumed{transport_event first == Some (Hs.SocketReady ready read)})
  : GTot (later:nat{at <= later} & after:state{not (driving after)} &
      seen:observations later after & poll_history seen &
      outcome:dispatch_outcome{
        matches_readiness (socket before).registered ready outcome /\
        retained_interest (socket before).registered outcome == parked_interest after}) =
  let (| later, after, seen, wake, next_history |) = run_poll_event perform history at first in
  let outcome = observe_socket_dispatch prior at ready read first wake in
  (| later, after, seen, next_history, outcome |)

noextract let receive_gate_open (#at:nat) (#c:state) (seen:observations at c) : GTot bool =
  match seen with
  | HandshakeHistory trace _ -> Hs.receive_gate_open trace
  | ApplicationHistory trace _ -> App.receive_gate_open trace

noextract let step_stops_receive_gate (#at:nat) (#before #after:state)
    (step:transition at before after) : Tot bool =
  match step with
  | HandshakeStep event _ _ -> Hs.event_stops_receive_gate event
  | ApplicationStep event _ _ -> App.event_stops_receive_gate event

let advance_updates_receive_gate (#earlier:nat) (#before #after:state)
    (prior:observations earlier before) (at:nat{earlier <= at}) (step:transition at before after)
  : Lemma
      (ensures receive_gate_open (advance prior at step) ==
        (receive_gate_open prior && not (step_stops_receive_gate step))) =
  match step with
  | HandshakeStep _ next _ ->
      let HandshakeHistory _ _ = prior in
      if next.position = Hs.Application then () else ()
  | ApplicationStep _ _ _ ->
      let ApplicationHistory _ _ = prior in
      ()

(* An observation may be the end of any finite history from accept, or an
   intermediate iteration in a wake. Closing sockets drain and linger. *)
let selected_receive_has_open_gate (#at:nat) (#c:state) (seen:observations at c)
  : Lemma
      (requires driving c /\ action c == Driver.ReceiveTls)
      (ensures receive_gate_open seen) =
  match seen with
  | HandshakeHistory trace _ -> Hs.stopped_gate_is_terminal trace
  | ApplicationHistory trace _ -> App.stopped_gate_is_terminal trace

let step_keeps_cipher_selection (#earlier:nat) (#before #after:state)
    (prior:observations earlier before) (at:nat{earlier <= at}) (step:transition at before after)
  : Lemma (ensures Hs.keeps_cipher_selection (socket before) (socket after)) =
  match step with
  | HandshakeStep event next _ ->
      let Handshaking initial = before in
      let HandshakeHistory trace _ = prior in
      Hs.reachable_handshake_has_no_http_work trace;
      Hs.next_keeps_cipher_selection initial next at event
  | ApplicationStep event next _ ->
      let Established initial = before in
      let ApplicationHistory trace _ = prior in
      App.reachable_application_driver trace;
      App.next_keeps_cipher_selection initial next at event

let rec wake_keeps_cipher_selection
    (#earlier:nat) (#before:state) (#prior:observations earlier before)
    (#later:nat) (#after:state) (#seen:observations later after) (wake:wake_steps prior later after seen)
  : Lemma (ensures Hs.keeps_cipher_selection (socket before) (socket after)) (decreases wake) =
  match wake with
  | Parked _ -> ()
  | Continue at _ step rest ->
      step_keeps_cipher_selection prior at step;
      wake_keeps_cipher_selection rest
