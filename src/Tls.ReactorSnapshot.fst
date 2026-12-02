module Tls.ReactorSnapshot

module S = FStar.Seq
module U8 = FStar.UInt8
module App = Tls.ApplicationDriver
module Bytes = Tls.DriverBytes
module Chunks = Tls.ResponseChunk
module Driver = Tls.DriverProgress
module Events = Tls.ConnectionLifetime
module Hs = Tls.HandshakeDriver
module HsBytes = Tls.HandshakeBytes
module Reactor = Tls.Reactor

type reply_view = {
  consumed: pos;
  header: (bytes:Bytes.bytes{S.length bytes <= 4096});
  body: Bytes.bytes;
  close: bool;
}

let response_length (reply:reply_view) : Tot nat = S.length reply.header + S.length reply.body

(* The slices and flags are those borrowed at the point where the guard
   has accepted the same captured state used to select the action. *)
type iteration = {
  native_phase: nat;
  aes_enabled: bool;
  suite: option U8.t;
  gate_open: bool;
  registered: Events.socket_interest;
  wire: Bytes.bytes;
  request: Bytes.bytes;
  queued: Bytes.bytes;
  closing: bool;
  parse_pending: bool;
  reply: option reply_view;
  sent: (cursor:nat{match reply with | None -> cursor == 0 | Some r -> cursor <= response_length r});
}

let response_remaining (live:iteration) : Tot nat =
  match live.reply with
  | None -> 0
  | Some reply -> response_length reply - live.sent

let drive_mode (live:iteration) : Tot Driver.phase =
  if live.closing then Driver.Closing
  else if live.parse_pending && None? live.reply then Driver.NeedsParse
  else Driver.Serving

let capture (live:iteration) : Tot Driver.drive_state = {
  Driver.wire_pending = S.length live.wire;
  Driver.request_pending = S.length live.request;
  Driver.mode = drive_mode live;
  Driver.response_remaining = response_remaining live;
  Driver.output_pending = S.length live.queued;
}

noextract let reply_metadata (live:option reply_view) : Tot (option App.reply) =
  match live with
  | None -> None
  | Some reply -> Some {App.consumed = reply.consumed; App.length = response_length reply; App.close = reply.close}

noextract let agrees (#at:nat) (#c:Reactor.state) (prior:Reactor.observations at c) (live:iteration) : prop =
  let socket = Reactor.socket c in
  live.aes_enabled == socket.aes_enabled /\ live.suite == socket.suite /\
  live.gate_open == Reactor.receive_gate_open prior /\
  live.registered == socket.registered /\
  live.wire == Reactor.pending_wire prior /\
  live.queued == Reactor.queued_wire prior /\
  (live.closing <==> socket.drive.mode == Driver.Closing) /\
  (not live.closing /\ None? live.reply ==> (live.parse_pending <==> socket.drive.mode == Driver.NeedsParse)) /\
  (match prior with
   | Reactor.HandshakeHistory _ _ ->
       let Reactor.Handshaking h = c in
       live.native_phase == (if h.handshake = Hs.WaitingForHello then 0 else 1) /\
       live.request == S.empty /\ live.reply == None
   | Reactor.ApplicationHistory _ _ ->
       let Reactor.Established app = c in
       live.native_phase == 2 /\
       live.request == Reactor.pending_request #at #app prior /\
       reply_metadata live.reply == app.active_reply /\
       (match live.reply with
        | None -> True
        | Some reply -> live.sent + app.socket.drive.response_remaining == response_length reply))

#set-options "--fuel 2 --ifuel 1 --split_queries always --z3rlimit 350"

let capture_agrees (#at:nat) (#c:Reactor.state) (prior:Reactor.observations at c)
    (live:iteration{agrees prior live})
  : Lemma (ensures capture live == (Reactor.socket c).drive /\
      Some? live.reply == (Reactor.socket c).reply_active /\
      Driver.next_action (capture live) true (Some? live.reply) == Reactor.action c) =
  match prior with
  | Reactor.HandshakeHistory trace _ -> Hs.reachable_handshake_has_no_http_work trace
  | Reactor.ApplicationHistory trace _ ->
      App.reachable_application_driver trace;
      (match live.reply with | None -> () | Some _ -> ())

let receive_snapshot_has_abi_counts (#at:nat) (#c:Reactor.state{Reactor.driving c})
    (prior:Reactor.observations at c) (live:iteration{agrees prior live /\
      Driver.next_action (capture live) true (Some? live.reply) == Driver.ReceiveTls})
  : Lemma (ensures live.gate_open /\ S.length live.wire <= 16700 /\ S.length live.request <= 8192 /\
      live.queued == S.empty /\ not live.closing /\ None? live.reply /\ live.sent == 0 /\
      (live.native_phase < 2 ==> live.request == S.empty) /\ live.native_phase <= 2) =
  capture_agrees prior live;
  Reactor.selected_receive_has_open_gate prior;
  (match prior with
   | Reactor.HandshakeHistory trace _ -> Hs.reachable_core_call_has_handshake_snapshot trace
   | Reactor.ApplicationHistory trace _ -> App.reachable_tls_call_has_abi_counts trace);
  S.lemma_empty live.queued

noextract let response_chunk_for_snapshot (#at:nat) (#c:App.connection{Reactor.driving (Reactor.Established c)})
    (prior:Reactor.observations at (Reactor.Established c))
    (live:iteration{agrees prior live /\
      Driver.next_action (capture live) true (Some? live.reply) == Driver.Respond /\ 0 < response_remaining live})
    (reply:reply_view{live.reply == Some reply /\ S.length reply.header <= 4096})
  : GTot (plain:Bytes.bytes{
      reply_metadata (Some reply) == c.active_reply /\
      live.sent == response_length reply - c.socket.drive.response_remaining /\
      (let remaining = c.socket.drive.response_remaining in
       let count = if remaining <= 16384 then remaining else 16384 in
       S.length plain == count /\
       plain == S.slice (S.append reply.header reply.body) live.sent (live.sent + count))}) =
  capture_agrees prior live;
  let Reactor.ApplicationHistory _ _ = prior in
  Chunks.response_chunk_exact 16384 reply.header reply.body live.sent;
  Chunks.response_chunk 16384 reply.header reply.body live.sent

noextract let permits (previous:option Driver.drive_state) (current:Driver.drive_state) : prop =
  match previous with | None -> True | Some before -> Driver.precedes before current

let continuing_capture_decreases (#earlier:nat) (#before #after:Reactor.state)
    (prior:Reactor.observations earlier before) (at:nat{earlier <= at})
    (step:Reactor.transition at before after{Reactor.driving before /\ Reactor.driving after})
    (old:iteration{agrees prior old})
    (live:iteration{agrees (Reactor.advance prior at step) live})
  : Lemma (ensures permits (Some (capture old)) (capture live) /\
      Reactor.transition_action step == Some (Driver.next_action (capture old) true (Some? old.reply))) =
  capture_agrees prior old;
  capture_agrees (Reactor.advance prior at step) live;
  Reactor.continuing_step_decreases prior at step;
  Reactor.driving_uses_selected_action step

let after_positive_write (live:iteration) (count:pos{count <= S.length live.queued}) : Tot iteration =
  {live with queued = S.slice live.queued count (S.length live.queued)}

private let positive_write_preserves_agreement
    (#earlier:nat) (#before #after:Reactor.state)
    (prior:Reactor.observations earlier before) (at:nat{earlier <= at})
    (live:iteration{agrees prior live}) (count:pos{count <= S.length live.queued})
    (step:Reactor.transition at before after{
      Reactor.transport_event step == Some (Hs.SocketWrite (Hs.Transferred count) false) /\
      Reactor.queued_wire (Reactor.advance prior at step) == (after_positive_write live count).queued})
  : Lemma (ensures Reactor.driving after /\ (Reactor.socket after).last_activity == at /\
      agrees (Reactor.advance prior at step) (after_positive_write live count)) =
  capture_agrees prior live;
  Reactor.advance_updates_receive_gate prior at step;
  match step with
  | Reactor.HandshakeStep _ _ _ ->
      let Reactor.HandshakeHistory trace _ = prior in
      Hs.reachable_handshake_has_no_http_work trace
  | Reactor.ApplicationStep _ _ _ ->
      let Reactor.ApplicationHistory trace _ = prior in
      App.reachable_application_driver trace

(* A checked write advances only the queue. The next observed iteration
   receives the same request, wire input, active reply, phase and cursor. *)
noextract let advance_live_positive_write
    (#earlier:nat) (#before:Reactor.state{Reactor.driving before})
    (prior:Reactor.observations earlier before) (at:nat{earlier <= at})
    (live:iteration{agrees prior live /\ Driver.next_action (capture live) true (Some? live.reply) == Driver.WriteTls})
    (accepted:Bytes.bytes{0 < S.length accepted /\ S.length accepted <= S.length live.queued /\
      accepted == S.slice live.queued 0 (S.length accepted)})
  : GTot (after:Reactor.state{Reactor.driving after} & step:Reactor.transition at before after{
      Reactor.transport_event step == Some (Hs.SocketWrite (Hs.Transferred (S.length accepted)) false) /\
      (Reactor.socket after).last_activity == at /\
      agrees (Reactor.advance prior at step) (after_positive_write live (S.length accepted)) /\
      permits (Some (capture live)) (capture (after_positive_write live (S.length accepted))) /\
      Reactor.written_wire (Reactor.advance prior at step) == S.append (Reactor.written_wire prior) accepted}) =
  capture_agrees prior live;
  let (| after, step |) = Reactor.observe_live_write prior at live.queued (Reactor.TransferBytes accepted) false in
  positive_write_preserves_agreement prior at live (S.length accepted) step;
  continuing_capture_decreases prior at step live (after_positive_write live (S.length accepted));
  (| after, step |)

let write_stop_outcome (registered:Events.socket_interest)
    (write:Hs.io_result{not (Hs.Transferred? write)}) (registered_ok:bool) : Tot Reactor.dispatch_outcome =
  if Hs.IoFailed? write then Reactor.DriveFailed
  else if registered = Events.WatchWrite then Reactor.InterestUnchanged
  else if registered_ok then Reactor.InterestChanged Events.WatchWrite
  else Reactor.RegistrationFailed Events.WatchWrite

let after_write_retry (live:iteration) : Tot iteration =
  {live with registered = Events.WatchWrite}

private let stopped_write_preserves_agreement
    (#earlier:nat) (#before:Reactor.state{Reactor.driving before}) (#after:Reactor.state)
    (prior:Reactor.observations earlier before) (at:nat{earlier <= at}) (live:iteration{agrees prior live})
    (write:Hs.io_result{not (Hs.Transferred? write)}) (registered_ok:bool)
    (step:Reactor.transition at before after{
      Reactor.transport_event step == Some (Hs.SocketWrite write registered_ok) /\
      Reactor.queued_wire (Reactor.advance prior at step) == live.queued})
  : Lemma (ensures
      (Reactor.socket after).position ==
        (if Hs.Retry? write && (live.registered = Events.WatchWrite || registered_ok)
         then Hs.Waiting else Hs.Removed) /\
      (Reactor.socket after).last_activity == (Reactor.socket before).last_activity /\
      Reactor.pending_wire (Reactor.advance prior at step) == live.wire /\
      ((Reactor.socket after).position == Hs.Waiting ==>
        agrees (Reactor.advance prior at step) (after_write_retry live))) =
  Reactor.advance_updates_receive_gate prior at step;
  match step with
  | Reactor.HandshakeStep _ next _ ->
      let Reactor.Handshaking initial = before in
      let Reactor.HandshakeHistory trace _ = prior in
      Hs.reachable_handshake_has_no_http_work trace;
      Hs.nonprogressing_write_outcome initial next at write registered_ok
  | Reactor.ApplicationStep _ next _ ->
      let Reactor.Established initial = before in
      let Reactor.ApplicationHistory trace _ = prior in
      App.reachable_application_driver trace;
      Hs.nonprogressing_write_outcome initial.socket next.socket at write registered_ok

(* Only a successful write updates the streams or the activity clock. A
   retry keeps the socket only if write interest is already installed or
   the poller accepts the requested change. *)
noextract let stop_live_write
    (#earlier:nat) (#before:Reactor.state{Reactor.driving before})
    (prior:Reactor.observations earlier before) (at:nat{earlier <= at})
    (live:iteration{agrees prior live /\ Driver.next_action (capture live) true (Some? live.reply) == Driver.WriteTls})
    (write:Hs.io_result{not (Hs.Transferred? write)}) (registered_ok:bool)
  : GTot (after:Reactor.state{(Reactor.socket after).position ==
      (if Hs.Retry? write && (live.registered = Events.WatchWrite || registered_ok) then Hs.Waiting else Hs.Removed)} &
      step:Reactor.transition at before after{
        Reactor.transport_event step == Some (Hs.SocketWrite write registered_ok) /\
        (Reactor.socket after).last_activity == (Reactor.socket before).last_activity /\
        Reactor.pending_wire (Reactor.advance prior at step) == live.wire /\
        Reactor.queued_wire (Reactor.advance prior at step) == live.queued /\
        Reactor.written_wire (Reactor.advance prior at step) == Reactor.written_wire prior /\
        ((Reactor.socket after).position == Hs.Waiting ==>
          agrees (Reactor.advance prior at step) (after_write_retry live))} &
      outcome:Reactor.dispatch_outcome{outcome == write_stop_outcome live.registered write registered_ok /\
        Reactor.retained_interest live.registered outcome ==
          (if (Reactor.socket after).position = Hs.Waiting then Some Events.WatchWrite else None)}) =
  capture_agrees prior live;
  let (| after, step |) = Reactor.observe_socket_write prior at live.queued write registered_ok in
  stopped_write_preserves_agreement prior at live write registered_ok step;
  Reactor.driving_uses_selected_action step;
  let wake : Reactor.wake_steps prior at after (Reactor.advance prior at step) =
    Reactor.Continue at after step (Reactor.Parked ()) in
  let outcome = Reactor.completed_drive_outcome #earlier #before #prior wake in
  (| after, step, outcome |)

let after_writable_notification (live:iteration) : Tot iteration =
  {live with parse_pending = (S.length live.request <> 0)}

(* A writable notification skips the read prelude, even when the poller
   also reports readability. Only the loop's parse flag is recomputed. *)
noextract let resume_live_writable
    (#earlier:nat) (#before:Reactor.state{(Reactor.socket before).position == Hs.Waiting /\
      (Reactor.socket before).registered == Events.WatchWrite})
    (prior:Reactor.observations earlier before) (at:nat{earlier <= at})
    (ready:Events.socket_readiness{ready.writable /\ not ready.hung_up})
    (live:iteration{agrees prior live})
  : GTot (after:Reactor.state{Reactor.driving after /\ Reactor.action after == Driver.WriteTls} &
      step:Reactor.transition at before after{
        Reactor.transport_event step == Some (Hs.SocketReady ready Hs.Retry) /\
        Reactor.observation_bytes step == S.empty /\
        Reactor.written_wire (Reactor.advance prior at step) == Reactor.written_wire prior /\
        (Reactor.socket after).last_activity == (Reactor.socket before).last_activity /\
        agrees (Reactor.advance prior at step) (after_writable_notification live)}) =
  let (| after, step |) = Reactor.observe_live_read prior at ready Reactor.TransferSkipped in
  Reactor.advance_updates_receive_gate prior at step;
  match step with
  | Reactor.HandshakeStep event next _ ->
      let Reactor.Handshaking initial = before in
      let Reactor.HandshakeHistory trace _ = prior in
      Hs.reachable_handshake_has_no_http_work trace;
      Hs.writable_wake_resumes_the_pending_write trace at ready Hs.Retry;
      assert (event == Hs.SocketReady ready Hs.Retry);
      assert (next == {initial with position = Hs.Driving});
      let seen = Reactor.advance prior at step in
      assert (Reactor.pending_wire seen == live.wire);
      assert (Reactor.queued_wire seen == live.queued);
      assert (Reactor.written_wire seen == Reactor.written_wire prior);
      assert (agrees seen (after_writable_notification live));
      (| after, step |)
  | Reactor.ApplicationStep _ _ _ ->
      let Reactor.ApplicationHistory trace _ = prior in
      App.reachable_application_driver trace;
      App.writable_wake_preserves_pending_input trace at ready Hs.Retry;
      (| after, step |)

let application_receive_event (report:option App.input_result) (registered_ok:bool) : Tot App.event =
  match report with
  | None -> App.Transport (Hs.AwaitInput registered_ok)
  | Some result -> App.Input result registered_ok

let receive_consumed (report:option App.input_result) : Tot nat =
  match report with
  | Some (App.Delivered count _) | Some (App.Terminal count _) | Some (App.ShutdownOutputFailed count) -> count
  | _ -> 0

let receive_observed_length (report:option App.input_result) : Tot nat =
  match report with
  | Some (App.Delivered _ length) | Some (App.Terminal _ length) -> length
  | _ -> 0

noextract let valid_receive_report (live:iteration) (report:option App.input_result) : Tot bool =
  receive_consumed report <= S.length live.wire &&
  (match report with
   | None -> S.length live.wire = 0
   | Some App.NeedMore | Some App.InputFailed -> 0 < S.length live.wire
   | Some (App.Delivered _ payload) -> S.length live.request + payload <= 8192
   | Some (App.Terminal _ count) -> count <= 20480
   | Some (App.ShutdownOutputFailed _) -> true)

let waits_for_read (report:option App.input_result) : Tot bool =
  match report with | None | Some App.NeedMore -> true | _ -> false

let receive_position (live:iteration) (report:option App.input_result) (registered_ok:bool)
  : Tot Hs.driver_position =
  match report with
  | None | Some App.NeedMore ->
      if live.registered = Events.WatchRead || registered_ok then Hs.Waiting else Hs.Removed
  | Some App.InputFailed | Some (App.ShutdownOutputFailed _) -> Hs.Removed
  | Some (App.Delivered _ _) | Some (App.Terminal _ _) -> Hs.Driving

noextract let after_application_receive (live:iteration) (report:option App.input_result{valid_receive_report live report})
    (data:Bytes.bytes{S.length data == receive_observed_length report}) (registered_ok:bool)
  : GTot iteration =
  let wire = S.slice live.wire (receive_consumed report) (S.length live.wire) in
  let registered =
    if waits_for_read report && (live.registered = Events.WatchRead || registered_ok)
    then Events.WatchRead else live.registered in
  let gate_open =
    live.gate_open && not (App.event_stops_receive_gate (application_receive_event report registered_ok)) in
  let live = {live with wire = wire; gate_open = gate_open; registered = registered; parse_pending = false} in
  match report with
  | Some (App.Delivered _ length) ->
      {live with request = S.append live.request data; parse_pending = (length <> 0)}
  | Some (App.Terminal _ _) -> {live with queued = data; closing = true}
  | _ -> live

(* Apply the checked Rust outcome before the next action. Failed close
   output still consumes its authenticated record, unlike a failed input. *)
noextract let advance_live_application_receive
    (#earlier:nat) (#before:App.connection{Reactor.driving (Reactor.Established before)})
    (prior:Reactor.observations earlier (Reactor.Established before)) (at:nat{earlier <= at})
    (live:iteration{agrees prior live /\ Driver.next_action (capture live) true (Some? live.reply) == Driver.ReceiveTls})
    (report:option App.input_result{valid_receive_report live report})
    (data:Bytes.bytes{S.length data == receive_observed_length report}) (registered_ok:bool)
  : GTot (after:App.connection{App.next before at (application_receive_event report registered_ok) == Some after /\
      after.socket.position == receive_position live report registered_ok} &
      step:Reactor.transition at (Reactor.Established before) (Reactor.Established after){
        step == Reactor.ApplicationStep (application_receive_event report registered_ok) after data /\
        (let seen = Reactor.advance prior at step in
         let next = after_application_receive live report data registered_ok in
         agrees seen next /\ Reactor.written_wire seen == Reactor.written_wire prior /\
         (Reactor.driving (Reactor.Established after) ==> permits (Some (capture live)) (capture next)))}) =
  capture_agrees prior live;
  receive_snapshot_has_abi_counts prior live;
  let Reactor.ApplicationHistory trace _ = prior in
  App.reachable_application_driver trace;
  let event = application_receive_event report registered_ok in
  let count = receive_consumed report in
  S.lemma_len_slice live.wire count (S.length live.wire);
  if count = 0 then S.slice_length live.wire else ();
  let after =
    match App.next before at event with
    | Some next -> next
    | None -> assert False; FStar.Pervasives.false_elim () in
  let step = Reactor.ApplicationStep event after data in
  Reactor.advance_updates_receive_gate prior at step;
  let next = after_application_receive live report data registered_ok in
  (match report with
   | Some (App.Delivered _ length) -> if length = 0 then (S.lemma_empty data; S.append_empty_r live.request) else ()
   | None | Some App.NeedMore | Some App.InputFailed | Some (App.Terminal _ _) | Some (App.ShutdownOutputFailed _) -> ());
  (if Reactor.driving (Reactor.Established after) then continuing_capture_decreases prior at step live next else ());
  (| after, step |)

let handshake_receive_event (report:option Hs.handshake_result) (registered_ok:bool) : Tot Hs.event =
  match report with
  | None -> Hs.AwaitInput registered_ok
  | Some result -> Hs.TlsResult result registered_ok

let handshake_consumed (report:option Hs.handshake_result) : Tot nat =
  match report with
  | Some (Hs.ServerFlight count _ _) | Some (Hs.ClientFinished count)
  | Some (Hs.TerminalInput count _) | Some (Hs.ShutdownOutputFailed count) -> count
  | Some Hs.CompatibilityCcs -> 6
  | _ -> 0

let handshake_emitted (report:option Hs.handshake_result) : Tot nat =
  match report with
  | Some (Hs.ServerFlight _ length _) | Some (Hs.TerminalInput _ length) -> length
  | _ -> 0

noextract let valid_handshake_report (live:iteration) (report:option Hs.handshake_result) : Tot bool =
  handshake_consumed report <= S.length live.wire && handshake_emitted report <= 20480 &&
  (match report with
   | None -> S.length live.wire = 0
   | Some Hs.InputFailed | Some Hs.NeedMore -> 0 < S.length live.wire
   | Some (Hs.ServerFlight count _ suite) ->
       live.native_phase = 0 && 9 <= count && count <= 4105 && (suite <> 1uy || live.aes_enabled)
   | Some Hs.CompatibilityCcs -> live.native_phase = 1
   | Some (Hs.ClientFinished count) -> live.native_phase = 1 && 58 <= count && count <= 16645
   | Some (Hs.TerminalInput _ _) | Some (Hs.ShutdownOutputFailed _) -> true)

noextract let after_handshake_receive (live:iteration)
    (report:option Hs.handshake_result{valid_handshake_report live report})
    (data:Bytes.bytes{S.length data == handshake_emitted report}) (registered_ok:bool) : GTot iteration =
  let wire = S.slice live.wire (handshake_consumed report) (S.length live.wire) in
  let gate_open =
    live.gate_open && not (Hs.event_stops_receive_gate (handshake_receive_event report registered_ok)) in
  let live = {live with wire = wire; gate_open = gate_open} in
  match report with
  | None | Some Hs.NeedMore ->
      if live.registered = Events.WatchRead || registered_ok
      then {live with registered = Events.WatchRead} else live
  | Some (Hs.ServerFlight _ _ suite) -> {live with native_phase = 1; suite = Some suite; queued = data}
  | Some (Hs.ClientFinished _) -> {live with native_phase = 2}
  | Some (Hs.TerminalInput _ _) -> {live with queued = data; closing = true}
  | _ -> live

(* Finished transfers the existing wire suffix and output history to the
   application driver. The Rust loop continues with the same guard. *)
noextract let advance_live_handshake_receive
    (#earlier:nat) (#before:Hs.connection{before.position == Hs.Driving})
    (prior:Reactor.observations earlier (Reactor.Handshaking before)) (at:nat{earlier <= at})
    (live:iteration{agrees prior live /\ Driver.next_action (capture live) true (Some? live.reply) == Driver.ReceiveTls})
    (report:option Hs.handshake_result{valid_handshake_report live report})
    (data:Bytes.bytes{S.length data == handshake_emitted report}) (registered_ok:bool)
  : GTot (after:Hs.connection{Hs.next before at (handshake_receive_event report registered_ok) == Some after} &
      step:Reactor.transition at (Reactor.Handshaking before) (Reactor.handshake_destination after){
        step == Reactor.HandshakeStep (handshake_receive_event report registered_ok) after data /\
        (let destination = Reactor.handshake_destination after in
         let seen = Reactor.advance prior at step in
         let next = after_handshake_receive live report data registered_ok in
         agrees seen next /\ Reactor.written_wire seen == Reactor.written_wire prior /\
         (Reactor.driving destination ==> permits (Some (capture live)) (capture next)) /\
         (match report with
          | Some (Hs.ClientFinished _) -> Reactor.Established? destination /\ Reactor.action destination == Driver.ReceiveTls
          | _ -> Reactor.Handshaking? destination))}) =
  capture_agrees prior live;
  receive_snapshot_has_abi_counts prior live;
  let Reactor.HandshakeHistory trace observed = prior in
  Hs.reachable_core_call_has_handshake_snapshot trace;
  let event = handshake_receive_event report registered_ok in
  let count = handshake_consumed report in
  S.lemma_len_slice live.wire count (S.length live.wire);
  if count = 0 then S.slice_length live.wire else ();
  let after =
    match Hs.next before at event with
    | Some next -> next
    | None -> assert False; FStar.Pervasives.false_elim () in
  let step = Reactor.HandshakeStep event after data in
  Reactor.advance_updates_receive_gate prior at step;
  let next = after_handshake_receive live report data registered_ok in
  (match report with
   | Some (Hs.ClientFinished _) ->
       let prefix = Hs.Step trace at event after in
       Hs.reachable_handshake_has_no_http_work prefix;
       let history = HsBytes.ObserveStep observed at event after data in
       let _ = HsBytes.completed_handshake_bytes history in ()
   | _ -> ());
  (if Reactor.driving (Reactor.handshake_destination after) then continuing_capture_decreases prior at step live next else ());
  (| after, step |)

let after_keep_alive_retirement (live:iteration) (consumed:pos{consumed <= S.length live.request})
  : Tot iteration =
  let pending = S.slice live.request consumed (S.length live.request) in
  {live with request = pending; reply = None; sent = 0; parse_pending = (consumed < S.length live.request)}

noextract let advance_live_keep_alive_retirement
    (#earlier:nat) (#before:App.connection{Reactor.driving (Reactor.Established before)})
    (prior:Reactor.observations earlier (Reactor.Established before)) (at:nat{earlier <= at})
    (live:iteration{agrees prior live /\ response_remaining live == 0 /\
      Driver.next_action (capture live) true (Some? live.reply) == Driver.Respond})
    (reply:reply_view{live.reply == Some reply /\ not reply.close /\ reply.consumed <= S.length live.request})
  : GTot (after:App.connection{Reactor.driving (Reactor.Established after)} &
      step:Reactor.transition at (Reactor.Established before) (Reactor.Established after){
        agrees (Reactor.advance prior at step) (after_keep_alive_retirement live reply.consumed) /\
        permits (Some (capture live)) (capture (after_keep_alive_retirement live reply.consumed))}) =
  capture_agrees prior live;
  let Reactor.ApplicationHistory trace _ = prior in
  App.reachable_application_driver trace;
  let metadata = {App.consumed = reply.consumed; App.length = response_length reply; App.close = reply.close} in
  let (| after, step |) = Reactor.observe_live_retirement prior at metadata in
  Reactor.advance_updates_receive_gate prior at step;
  let next = after_keep_alive_retirement live reply.consumed in
  S.lemma_len_slice live.request reply.consumed (S.length live.request);
  S.lemma_empty live.queued;
  S.lemma_empty (Reactor.queued_wire (Reactor.advance prior at step));
  assert (agrees (Reactor.advance prior at step) next);
  continuing_capture_decreases prior at step live next;
  (| after, step |)

type local_close_bytes = data:Bytes.bytes{S.length data == 0 \/ S.length data == 24}

let local_close_event (output:option local_close_bytes) : Tot App.event =
  App.RetireAndClose (match output with | None -> App.CloseFailed | Some data -> App.CloseOutput (S.length data))

let local_close_data (output:option local_close_bytes) : Tot Bytes.bytes =
  match output with | None -> S.empty | Some data -> data

let after_local_close (live:iteration) (output:option local_close_bytes) : Tot iteration =
  {live with reply = None; sent = 0; parse_pending = false; closing = Some? output; queued = local_close_data output}

(* Retirement clears the reply before the close call. An empty successful
   output still enters terminal drain, while a failed call removes the socket. *)
noextract let advance_live_local_close
    (#earlier:nat) (#before:App.connection{Reactor.driving (Reactor.Established before)})
    (prior:Reactor.observations earlier (Reactor.Established before)) (at:nat{earlier <= at})
    (live:iteration{agrees prior live /\ response_remaining live == 0 /\
      Driver.next_action (capture live) true (Some? live.reply) == Driver.Respond})
    (reply:reply_view{live.reply == Some reply /\ reply.close}) (output:option local_close_bytes)
  : GTot (after:App.connection{App.next before at (local_close_event output) == Some after /\
        after.active_reply == None /\
        after.socket.position == (if Some? output then Hs.Driving else Hs.Removed)} &
      step:Reactor.transition at (Reactor.Established before) (Reactor.Established after){
        step == Reactor.ApplicationStep (local_close_event output) after (local_close_data output) /\
        (let seen = Reactor.advance prior at step in
         let next = after_local_close live output in
         agrees seen next /\ Reactor.written_wire seen == Reactor.written_wire prior /\
         (Some? output ==>
           permits (Some (capture live)) (capture next) /\
           Reactor.action (Reactor.Established after) ==
             (if S.length next.queued = 0 then Driver.Linger else Driver.WriteTls)))}) =
  capture_agrees prior live;
  let Reactor.ApplicationHistory trace _ = prior in
  App.reachable_application_driver trace;
  let event = local_close_event output in
  let after =
    match App.next before at event with
    | Some next -> next
    | None -> assert False; FStar.Pervasives.false_elim () in
  let step = Reactor.ApplicationStep event after (local_close_data output) in
  Reactor.advance_updates_receive_gate prior at step;
  let next = after_local_close live output in
  S.lemma_empty live.queued;
  (match output with
   | Some _ -> continuing_capture_decreases prior at step live next
   | None -> S.lemma_empty (Reactor.queued_wire (Reactor.advance prior at step)));
  (| after, step |)

let after_http_parse (live:iteration) (reply:option reply_view) : Tot iteration =
  {live with reply = reply; parse_pending = false; sent = 0}

let parsed_snapshot_agrees (#earlier:nat) (#before #after:App.connection)
    (prior:Reactor.observations earlier (Reactor.Established before)) (at:nat{earlier <= at})
    (live:iteration{agrees prior live}) (reply:option reply_view)
    (step:Reactor.transition at (Reactor.Established before) (Reactor.Established after){
      App.next before at (App.Parse (reply_metadata reply)) == Some after /\
      step == Reactor.ApplicationStep (App.Parse (reply_metadata reply)) after S.empty})
  : Lemma (ensures Reactor.driving (Reactor.Established after) ==>
      agrees (Reactor.advance prior at step) (after_http_parse live reply)) =
  Reactor.advance_updates_receive_gate prior at step;
  let Reactor.ApplicationHistory trace _ = prior in
  App.reachable_application_driver trace;
  (match reply with | Some _ -> () | None -> ())

let after_successful_seal (live:iteration) (count:pos{count <= response_remaining live}) (cipher:Bytes.bytes)
  : Tot iteration =
  match live.reply with
  | None -> assert False; FStar.Pervasives.false_elim ()
  | Some _ -> {live with sent = live.sent + count; queued = cipher}

let sealed_snapshot_agrees (#earlier:nat) (#before #after:App.connection)
    (prior:Reactor.observations earlier (Reactor.Established before)) (at:nat{earlier <= at})
    (live:iteration{agrees prior live})
    (count:pos{count <= response_remaining live /\ after.socket.drive.response_remaining + count == response_remaining live})
    (cipher:Bytes.bytes{S.length cipher == after.socket.drive.output_pending})
    (step:Reactor.transition at (Reactor.Established before) (Reactor.Established after){
      App.next before at App.Seal == Some after /\ step == Reactor.ApplicationStep App.Seal after cipher})
  : Lemma (ensures Reactor.driving (Reactor.Established after) /\
      agrees (Reactor.advance prior at step) (after_successful_seal live count cipher)) =
  Reactor.advance_updates_receive_gate prior at step;
  let Reactor.ApplicationHistory trace _ = prior in
  App.reachable_application_driver trace;
  (match live.reply with | Some _ -> () | None -> assert False)

noextract let rec wake_reports_agree
    (#start:nat) (#before:Reactor.state) (#prior:Reactor.observations start before)
    (#last:nat) (#after:Reactor.state) (#seen:Reactor.observations last after)
    (wake:Reactor.wake_steps prior last after seen) (reports:list iteration)
  : Tot prop (decreases wake) =
  match wake with
  | Reactor.Parked _ -> reports == []
  | Reactor.Continue _ _ _ rest ->
      (match reports with
       | [] -> False
       | live :: remaining -> agrees prior live /\ wake_reports_agree rest remaining)

noextract let rec wake_reports_pass
    (#start:nat) (#before:Reactor.state) (#prior:Reactor.observations start before)
    (#last:nat) (#after:Reactor.state) (#seen:Reactor.observations last after)
    (wake:Reactor.wake_steps prior last after seen)
    (previous:option Driver.drive_state) (reports:list iteration)
  : Tot prop (decreases wake) =
  match wake with
  | Reactor.Parked _ -> reports == []
  | Reactor.Continue _ _ step rest ->
      (match reports with
       | [] -> False
       | live :: remaining ->
           permits previous (capture live) /\
           Reactor.transition_action step == Some (Driver.next_action (capture live) true (Some? live.reply)) /\
           wake_reports_pass rest (Some (capture live)) remaining)

(* One concrete sample is required for each guarded action in the wake.
   The previous counters come from the preceding sample, just as in Rust. *)
let rec agreeing_wake_reports_pass
    (#start:nat) (#before:Reactor.state) (#prior:Reactor.observations start before)
    (#last:nat) (#after:Reactor.state) (#seen:Reactor.observations last after)
    (wake:Reactor.wake_steps prior last after seen)
    (previous:option Driver.drive_state{Reactor.driving before ==> permits previous (Reactor.socket before).drive})
    (reports:list iteration{wake_reports_agree wake reports})
  : Lemma (ensures wake_reports_pass wake previous reports) (decreases wake) =
  match wake with
  | Reactor.Parked _ -> ()
  | Reactor.Continue _ _ step rest ->
      (match reports with
       | [] -> ()
       | live :: remaining ->
           capture_agrees prior live;
           Reactor.driving_uses_selected_action step;
           agreeing_wake_reports_pass rest (Some (capture live)) remaining)
