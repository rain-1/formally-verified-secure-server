module Tls.ApplicationDriver

module Driver = Tls.DriverProgress
module Handshake = Tls.HandshakeDriver
module Events = Tls.ConnectionLifetime

type reply = {
  consumed: pos;
  length: nat;
  close: bool;
}

type connection = {
  socket: Handshake.connection;
  active_reply: option reply;
}

type input_result =
  | InputFailed
  | NeedMore
  | Delivered : consumed:pos -> payload:nat -> input_result
  | Terminal : consumed:pos -> emitted:nat -> input_result
  | ShutdownOutputFailed of (consumed:pos)

type close_result =
  | CloseFailed
  | CloseOutput of (length:nat{length == 0 \/ length == 24})

type event =
  | Transport of (ev:Handshake.event{not (Handshake.TlsResult? ev)})
  | Input : result:input_result -> registered_ok:bool -> event
  | Parse : result:option reply -> event
  | ParseFailed
  | Seal
  | SealFailed
  | RetireKeepAlive
  | RetireAndClose of close_result

let enter (before:Handshake.connection{before.position == Handshake.Application}) : Tot connection =
  { socket = {before with position = Handshake.Driving}; active_reply = None }

private let remove (c:connection) : Tot connection =
  {c with socket = {c.socket with position = Handshake.Removed}}

noextract let action (c:connection) : Tot Driver.drive_action =
  Driver.next_action c.socket.drive true c.socket.reply_active

private let transport (c:connection) (now:nat) (ev:Handshake.event) : Tot (option connection) =
  match Handshake.next c.socket now ev with
  | None -> None
  | Some socket ->
      let s =
        if c.socket.position = Handshake.Waiting && socket.position = Handshake.Driving &&
           socket.drive.mode <> Driver.Closing && not socket.reply_active then
          {socket with drive = {socket.drive with
            mode = if socket.drive.request_pending = 0 then Driver.Serving else Driver.NeedsParse}}
        else socket in
      Some {c with socket = s}

private let account_input (c:connection) (now:nat) (result:input_result) (registered_ok:bool)
  : Tot (option connection) =
  let socket = c.socket in
  let before = socket.drive in
  match result with
  | InputFailed ->
      if before.wire_pending <> 0 then Some (remove c) else None
  | NeedMore ->
      (match Handshake.next socket now (Handshake.TlsResult Handshake.NeedMore registered_ok) with
       | None -> None
       | Some after -> Some {c with socket = after})
  | Delivered consumed payload ->
      if consumed <= before.wire_pending && before.request_pending + payload <= 8192 then
        Some {c with socket = {socket with drive = {before with
          wire_pending = before.wire_pending - consumed;
          request_pending = before.request_pending + payload;
          mode = if payload = 0 then Driver.Serving else Driver.NeedsParse}}}
      else None
  | Terminal consumed emitted ->
      (match Handshake.next socket now (Handshake.TlsResult (Handshake.TerminalInput consumed emitted) registered_ok) with
       | None -> None
       | Some after -> Some {c with socket = after})
  | ShutdownOutputFailed consumed ->
      (match Handshake.next socket now (Handshake.TlsResult (Handshake.ShutdownOutputFailed consumed) registered_ok) with
       | None -> None
       | Some after -> Some {c with socket = after})

private let account_parse (c:connection) (result:option reply) : Tot connection =
  let socket = c.socket in
  let before = socket.drive in
  match result with
  | None ->
      if before.request_pending = 8192 then remove c
      else {c with socket = {socket with drive = {before with mode = Driver.Serving}}}
  | Some response ->
      if response.consumed > before.request_pending then remove c
      else {
        socket = {socket with reply_active = true;
          drive = {before with mode = Driver.Serving; response_remaining = response.length}};
        active_reply = Some response;
      }

private let stage_response (c:connection) : Tot connection =
  let socket = c.socket in
  let before = socket.drive in
  let count = if before.response_remaining <= 16384 then before.response_remaining else 16384 in
  {c with socket = {socket with drive = {before with
    response_remaining = before.response_remaining - count; output_pending = count + 22}}}

private let retire_keep_alive
    (c:connection) (consumed:pos{consumed <= c.socket.drive.request_pending}) : Tot connection =
  let current = c.socket in
  let before = current.drive in
  let remaining = before.request_pending - consumed in
  {socket = {current with reply_active = false; drive = {before with
     mode = if remaining = 0 then Driver.Serving else Driver.NeedsParse; request_pending = remaining}};
   active_reply = None}

private let retire_and_close (c:connection) (closed:close_result) : Tot connection =
  let cleared = {c.socket with reply_active = false} in
  match closed with
  | CloseFailed -> {socket = {cleared with position = Handshake.Removed}; active_reply = None}
  | CloseOutput n ->
      {socket = {cleared with drive = {cleared.drive with mode = Driver.Closing; output_pending = n}};
       active_reply = None}

private let ready_to_retire (c:connection) : Tot (option (r:reply{r.consumed <= c.socket.drive.request_pending})) =
  match c.active_reply with
  | Some reply ->
      if action c = Driver.Respond && c.socket.drive.response_remaining = 0 &&
         reply.consumed <= c.socket.drive.request_pending
      then Some reply else None
  | None -> None

let next (c:connection) (now:nat) (event:event) : Tot (option connection) =
  match event with
  | Transport ev -> transport c now ev
  | _ ->
      if c.socket.position <> Handshake.Driving then None
      else match event with
      | Transport _ -> None
      | Input result registered_ok ->
          if action c = Driver.ReceiveTls then account_input c now result registered_ok else None
      | Parse result ->
          if action c = Driver.ParseRequest then Some (account_parse c result) else None
      | ParseFailed -> if action c = Driver.ParseRequest then Some (remove c) else None
      | Seal ->
          if action c = Driver.Respond && c.socket.drive.response_remaining <> 0
          then Some (stage_response c)
          else None
      | SealFailed ->
          if action c = Driver.Respond && c.socket.drive.response_remaining <> 0
          then Some (remove c)
          else None
      | RetireKeepAlive ->
          (match ready_to_retire c with
           | Some reply -> if reply.close then None else Some (retire_keep_alive c reply.consumed)
           | None -> None)
      | RetireAndClose closed ->
          (match ready_to_retire c with
           | Some reply -> if reply.close then Some (retire_and_close c closed) else None
           | None -> None)

noextract let valid_driver (c:connection) : prop =
  let s = c.socket in
  let d = s.drive in
  Handshake.cipher_selection s /\ Some? s.suite /\
  d.wire_pending <= 16700 /\ d.request_pending <= 8192 /\ d.output_pending <= 20480 /\
  s.reply_active == Some? c.active_reply /\
  (match c.active_reply with
   | None -> d.response_remaining == 0
   | Some reply ->
       reply.consumed <= d.request_pending /\ d.response_remaining <= reply.length /\ d.mode == Driver.Serving) /\
  (d.mode == Driver.NeedsParse ==> d.request_pending <> 0 /\ not s.reply_active /\ d.output_pending == 0) /\
  (d.output_pending <> 0 /\ d.mode <> Driver.Closing ==> s.reply_active) /\
  (s.position == Handshake.Waiting ==>
    (if s.registered = Events.WatchRead
     then d.output_pending == 0 /\ d.mode == Driver.Serving /\ not s.reply_active
     else 0 < d.output_pending)) /\
  (s.position == Handshake.Lingering ==>
    s.registered == Events.WatchRead /\ d.output_pending == 0 /\ d.mode == Driver.Closing) /\
  s.position <> Handshake.Application

#set-options "--fuel 2 --ifuel 1 --split_queries always --z3rlimit 250"

let next_preserves_driver (before after:connection) (now:nat) (event:event)
  : Lemma
      (requires valid_driver before /\ next before now event == Some after)
      (ensures valid_driver after /\
        (before.socket.last_activity <= now ==> after.socket.last_activity <= now) /\
        (before.socket.position == Handshake.Driving /\ after.socket.position == Handshake.Driving ==>
          Driver.precedes before.socket.drive after.socket.drive)) =
  match event with
  | Transport transport ->
      (match transport with
       | Handshake.SocketReady _ result ->
           (match result with | Handshake.Retry | Handshake.Transferred _ | Handshake.IoFailed -> ())
       | Handshake.SocketWrite result _ ->
           (match result with | Handshake.Retry | Handshake.Transferred _ | Handshake.IoFailed -> ())
       | Handshake.AwaitInput _ | Handshake.HalfClose _ _ | Handshake.Sweep | Handshake.StopServer -> ())
  | Input result _ -> (match result with | InputFailed | NeedMore | Delivered _ _ | Terminal _ _ | ShutdownOutputFailed _ -> ())
  | Parse result -> (match result with | None | Some _ -> ())
  | RetireAndClose result -> (match result with | CloseFailed | CloseOutput _ -> ())
  | ParseFailed | Seal | SealFailed | RetireKeepAlive -> ()

noextract type history : nat -> connection -> Type0 =
  | FromHandshake :
      #now:nat -> #c:Handshake.connection{c.position == Handshake.Application} ->
      Handshake.history now c -> history now (enter c)
  | Step :
      #earlier:nat -> #before:connection -> history earlier before ->
      now:nat{earlier <= now} -> event:event ->
      after:connection{next before now event == Some after} -> history now after

let rec reachable_application_driver (#now:nat) (#c:connection) (trace:history now c)
  : Lemma (ensures valid_driver c /\ c.socket.last_activity <= now) (decreases trace) =
  match trace with
  | FromHandshake prefix -> Handshake.reachable_handshake_has_no_http_work prefix
  | Step #_ #before prior at event after ->
      reachable_application_driver prior;
      next_preserves_driver before after at event

let reachable_tls_call_has_abi_counts (#now:nat) (#c:connection) (trace:history now c)
  : Lemma
      (requires c.socket.position == Handshake.Driving /\ action c == Driver.ReceiveTls)
      (ensures c.socket.drive.wire_pending <= 16700 /\ c.socket.drive.request_pending <= 8192 /\
        c.socket.drive.output_pending == 0 /\ c.active_reply == None /\
        c.socket.drive.response_remaining == 0 /\ c.socket.drive.mode == Driver.Serving) =
  reachable_application_driver trace

let writable_wake_preserves_pending_input (#now:nat) (#c:connection) (trace:history now c)
    (later:nat) (ready:Events.socket_readiness) (read:Handshake.io_result)
  : Lemma
      (requires c.socket.position == Handshake.Waiting /\ c.socket.registered == Events.WatchWrite /\
        ready.writable /\ not ready.hung_up)
      (ensures
        (let resumed = {c with socket = {c.socket with position = Handshake.Driving}} in
         next c later (Transport (Handshake.SocketReady ready read)) == Some resumed /\
         action resumed == Driver.WriteTls)) =
  reachable_application_driver trace

let keep_alive_retirement_rearms_parse (#now:nat) (#before:connection) (trace:history now before)
    (reply:reply{before.active_reply == Some reply /\ not reply.close})
    (at:nat) (after:connection)
  : Lemma
      (requires next before at RetireKeepAlive == Some after)
      (ensures after.active_reply == None /\
        after.socket.drive.wire_pending == before.socket.drive.wire_pending /\
        after.socket.drive.request_pending + reply.consumed == before.socket.drive.request_pending /\
        action after == (if after.socket.drive.request_pending = 0 then Driver.ReceiveTls else Driver.ParseRequest)) =
  reachable_application_driver trace

noextract let event_stops_receive_gate (event:event) : Tot bool =
  match event with
  | Input InputFailed _ | Input (Terminal _ _) _ | Input (ShutdownOutputFailed _) _ -> true
  | _ -> false

let next_preserves_stopped_receive_gate (before after:connection) (now:nat) (event:event)
  : Lemma
      (requires next before now event == Some after /\
        (Handshake.terminal_for_receive before.socket \/ event_stops_receive_gate event))
      (ensures Handshake.terminal_for_receive after.socket) =
  match event with
  | Transport transport ->
      (match Handshake.next before.socket now transport with
       | None -> ()
       | Some socket ->
           Handshake.next_preserves_stopped_receive_gate before.socket socket now transport)
  | Input result _ ->
      (match result with | InputFailed | NeedMore | Delivered _ _ | Terminal _ _ | ShutdownOutputFailed _ -> ())
  | Parse _ | ParseFailed | Seal | SealFailed | RetireKeepAlive | RetireAndClose _ -> ()

(* Native Finished enters application processing with the same gate. *)
noextract let rec receive_gate_open (#now:nat) (#c:connection) (trace:history now c)
  : GTot bool (decreases trace) =
  match trace with
  | FromHandshake prefix -> Handshake.receive_gate_open prefix
  | Step prior _ event _ -> receive_gate_open prior && not (event_stops_receive_gate event)

let rec stopped_gate_is_terminal (#now:nat) (#c:connection) (trace:history now c)
  : Lemma
      (ensures not (receive_gate_open trace) ==> Handshake.terminal_for_receive c.socket)
      (decreases trace) =
  match trace with
  | FromHandshake prefix -> Handshake.stopped_gate_is_terminal prefix
  | Step #_ #before prior at event after ->
      stopped_gate_is_terminal prior;
      if not (receive_gate_open prior) || event_stops_receive_gate event
      then next_preserves_stopped_receive_gate before after at event
      else ()

let next_keeps_cipher_selection (before after:connection) (now:nat) (event:event)
  : Lemma
      (requires Handshake.cipher_selection before.socket /\ next before now event == Some after)
      (ensures Handshake.keeps_cipher_selection before.socket after.socket) =
  match event with
  | Transport transport ->
      (match Handshake.next before.socket now transport with
       | Some socket -> Handshake.next_keeps_cipher_selection before.socket socket now transport
       | None -> ())
  | Input result _ ->
      (match result with
       | InputFailed | NeedMore | Delivered _ _ | Terminal _ _ | ShutdownOutputFailed _ -> ())
  | Parse _ | ParseFailed | Seal | SealFailed | RetireKeepAlive | RetireAndClose _ -> ()
