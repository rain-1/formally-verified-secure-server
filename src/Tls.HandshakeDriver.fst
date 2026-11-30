module Tls.HandshakeDriver

module Driver = Tls.DriverProgress
module Events = Tls.ConnectionLifetime
module U8 = FStar.UInt8

type handshake_phase =
  | WaitingForHello
  | WaitingForFinished

type record_suite = suite:U8.t{suite == 1uy \/ suite == 3uy}

type driver_position =
  | Waiting
  | Driving
  | Lingering
  | Application
  | Removed

type connection = {
  position: driver_position;
  registered: Events.socket_interest;
  handshake: handshake_phase;
  aes_enabled: bool;
  suite: option U8.t;
  drive: Driver.drive_state;
  reply_active: bool;
  last_activity: nat;
}

type io_result =
  | Retry
  | Transferred of pos
  | IoFailed

type handshake_result =
  | InputFailed
  | NeedMore
  | ServerFlight : consumed:pos -> emitted:pos -> suite:record_suite -> handshake_result
  | CompatibilityCcs
  | ClientFinished of (consumed:pos)
  | TerminalInput : consumed:pos -> emitted:nat -> handshake_result
  | ShutdownOutputFailed of (consumed:pos)

type fallback_output (plaintext:bool) =
  option (n:nat{if plaintext then n == 7 else n == 0 \/ n == 24})

type event =
  | SocketReady : ready:Events.socket_readiness -> read:io_result -> event
  | SocketWrite : write:io_result -> registered_ok:bool -> event
  | TlsResult : result:handshake_result -> registered_ok:bool -> event
  | AwaitInput of (registered_ok:bool)
  | HalfClose : shutdown_ok:bool -> registered_ok:bool -> event
  | Sweep
  | StopServer

let accept (now:nat) (aes_enabled:bool) : Tot connection = {
  position = Waiting;
  registered = Events.WatchRead;
  handshake = WaitingForHello;
  aes_enabled = aes_enabled;
  suite = None;
  drive = {
    Driver.wire_pending = 0;
    Driver.request_pending = 0;
    Driver.mode = Driver.Serving;
    Driver.response_remaining = 0;
    Driver.output_pending = 0;
  };
  reply_active = false;
  last_activity = now;
}

private let remove (c:connection) : Tot connection =
  {c with position = Removed}

(* The poller only updates interest after a successful change. *)
private let suspend (c:connection) (position:driver_position)
    (interest:Events.socket_interest) (registered_ok:bool) : Tot connection =
  if interest = c.registered || registered_ok
  then {c with position = position; registered = interest}
  else remove c

private let read_wake (c:connection) (now:nat) (read:io_result) : Tot connection =
  if c.drive.wire_pending >= 16700 then remove c
  else match read with
  | IoFailed -> remove c
  | Retry -> {c with position = Driving}
  | Transferred n ->
      if c.drive.wire_pending + n > 16700 then remove c
      else {c with position = Driving; last_activity = now;
        drive = {c.drive with wire_pending = c.drive.wire_pending + n}}

private let linger_wake (c:connection) (read:io_result) : Tot connection =
  match read with
  | IoFailed -> remove c
  | Retry -> c
  | Transferred n -> if n <= 1024 then c else remove c

private let dispatch (c:connection) (now:nat) (ready:Events.socket_readiness)
    (read:io_result) : Tot (option connection) =
  match c.position with
  | Waiting ->
      Some (match Events.decide_event c.registered ready with
      | Events.Remove -> remove c
      | Events.Ignore -> c
      | Events.Drive true -> read_wake c now read
      | Events.Drive false -> {c with position = Driving})
  | Lingering ->
      Some (match Events.decide_event c.registered ready with
      | Events.Remove -> remove c
      | Events.Ignore -> c
      | Events.Drive _ -> linger_wake c read)
  | _ -> None

private let write_step (c:connection) (now:nat)
    (write:io_result) (registered_ok:bool) : Tot connection =
  match write with
  | IoFailed -> remove c
  | Retry -> suspend c Waiting Events.WatchWrite registered_ok
  | Transferred n ->
      if n > c.drive.output_pending then remove c
      else {c with last_activity = now;
        drive = {c.drive with output_pending = c.drive.output_pending - n}}

private let receive_step (c:connection) (result:handshake_result) (registered_ok:bool)
  : Tot (option connection) =
  match result with
  | InputFailed ->
      if c.drive.wire_pending > 0 then Some (remove c) else None
  | NeedMore ->
      if c.drive.wire_pending > 0 then Some (suspend c Waiting Events.WatchRead registered_ok) else None
  | ServerFlight consumed emitted suite ->
      if c.handshake = WaitingForHello && 9 <= consumed && consumed <= 4105 &&
         consumed <= c.drive.wire_pending && emitted <= 20480 && (suite <> 1uy || c.aes_enabled)
      then Some {c with handshake = WaitingForFinished; suite = Some suite;
        drive = {c.drive with wire_pending = c.drive.wire_pending - consumed; output_pending = emitted}}
      else None
  | CompatibilityCcs ->
      if c.handshake = WaitingForFinished && 6 <= c.drive.wire_pending
      then Some {c with drive = {c.drive with wire_pending = c.drive.wire_pending - 6}}
      else None
  | ClientFinished consumed ->
      if c.handshake = WaitingForFinished && 58 <= consumed && consumed <= 16645 &&
         consumed <= c.drive.wire_pending
      then Some {c with position = Application;
        drive = {c.drive with wire_pending = c.drive.wire_pending - consumed}}
      else None
  | TerminalInput consumed emitted ->
      if consumed <= c.drive.wire_pending && emitted <= 20480
      then Some {c with drive = {c.drive with
        wire_pending = c.drive.wire_pending - consumed; output_pending = emitted; mode = Driver.Closing}}
      else None
  | ShutdownOutputFailed consumed ->
      if consumed <= c.drive.wire_pending
      then Some (remove {c with drive = {c.drive with wire_pending = c.drive.wire_pending - consumed}})
      else None

let next (c:connection) (now:nat) (event:event) : Tot (option connection) =
  match event with
  | SocketReady ready read -> dispatch c now ready read
  | SocketWrite write registered_ok ->
      if c.position = Driving && Driver.next_action c.drive true c.reply_active = Driver.WriteTls
      then Some (write_step c now write registered_ok)
      else None
  | TlsResult result registered_ok ->
      if c.position = Driving && Driver.next_action c.drive true c.reply_active = Driver.ReceiveTls
      then receive_step c result registered_ok
      else None
  | AwaitInput registered_ok ->
      if c.position = Driving && Driver.next_action c.drive true c.reply_active = Driver.ReceiveTls &&
         c.drive.wire_pending = 0
      then Some (suspend c Waiting Events.WatchRead registered_ok)
      else None
  | HalfClose shutdown_ok registered_ok ->
      if c.position = Driving && Driver.next_action c.drive true c.reply_active = Driver.Linger
      then Some (if shutdown_ok
        then suspend {c with last_activity = now} Lingering Events.WatchRead registered_ok
        else remove c)
      else None
  | Sweep ->
      (match c.position with
       | Waiting -> Some (if now <= c.last_activity + Events.idle_timeout Events.Active then c else remove c)
       | Lingering -> Some (if now <= c.last_activity + Events.idle_timeout Events.Lingering then c else remove c)
       | _ -> None)
  | StopServer ->
      if c.position = Waiting || c.position = Lingering then Some (remove c) else None

noextract let cipher_selection (c:connection) : prop =
  (Some? c.suite <==> WaitingForFinished? c.handshake) /\
  (match c.suite with
   | None -> True
   | Some suite -> (suite == 1uy \/ suite == 3uy) /\ (suite == 1uy ==> c.aes_enabled))

noextract let handshake_driver_invariant (c:connection) : prop =
  cipher_selection c /\
  c.drive.wire_pending <= 16700 /\ c.drive.output_pending <= 20480 /\
  c.drive.request_pending == 0 /\ c.drive.response_remaining == 0 /\ not c.reply_active /\
  (c.drive.mode == Driver.Serving \/ c.drive.mode == Driver.Closing) /\
  (c.position == Waiting ==>
    (if c.registered = Events.WatchRead
     then c.drive.output_pending == 0 /\ c.drive.mode == Driver.Serving
     else 0 < c.drive.output_pending)) /\
  (c.position == Lingering ==>
    c.registered == Events.WatchRead /\ c.drive.output_pending == 0 /\ c.drive.mode == Driver.Closing) /\
  (c.position == Application ==>
    c.handshake == WaitingForFinished /\ c.drive.output_pending == 0 /\ c.drive.mode == Driver.Serving)

#push-options "--fuel 2 --ifuel 1 --split_queries always --z3rlimit 200"
let next_preserves_handshake_invariant (before after:connection) (now:nat) (event:event)
  : Lemma
      (requires handshake_driver_invariant before /\ next before now event == Some after)
      (ensures handshake_driver_invariant after /\
        (before.position == Driving /\ (after.position == Driving \/ after.position == Application) ==>
          Driver.precedes before.drive after.drive)) =
  match event with
  | SocketReady _ read -> (match read with | Retry | IoFailed | Transferred _ -> ())
  | SocketWrite write _ -> (match write with | Retry | IoFailed | Transferred _ -> ())
  | TlsResult result _ ->
      (match result with
       | InputFailed | NeedMore | ServerFlight _ _ _ | CompatibilityCcs | ClientFinished _
       | TerminalInput _ _ | ShutdownOutputFailed _ -> ())
  | AwaitInput _ | HalfClose _ _ | Sweep | StopServer -> ()

let half_close_outcome (before after:connection) (now:nat) (shutdown_ok registered_ok:bool)
  : Lemma
      (requires next before now (HalfClose shutdown_ok registered_ok) == Some after)
      (ensures
        (let kept = shutdown_ok && (before.registered = Events.WatchRead || registered_ok) in
         before.drive.mode == Driver.Closing /\ before.drive.output_pending == 0 /\
         after.drive == before.drive /\
         after.position == (if kept then Lingering else Removed) /\
         after.registered == (if kept then Events.WatchRead else before.registered) /\
         after.last_activity == (if shutdown_ok then now else before.last_activity))) =
  ()

let nonprogressing_write_outcome (before after:connection) (now:nat)
    (write:io_result{not (Transferred? write)}) (registered_ok:bool)
  : Lemma
      (requires next before now (SocketWrite write registered_ok) == Some after)
      (ensures
        (let kept = Retry? write && (before.registered = Events.WatchWrite || registered_ok) in
         0 < before.drive.output_pending /\ after.drive == before.drive /\
         after.position == (if kept then Waiting else Removed) /\
         after.registered == (if kept then Events.WatchWrite else before.registered) /\
         after.last_activity == before.last_activity)) =
  ()

noextract type history : nat -> connection -> Type0 =
  | Accept : now:nat -> aes_enabled:bool -> history now (accept now aes_enabled)
  | Step :
      #earlier:nat -> #before:connection -> prior:history earlier before ->
      now:nat{earlier <= now} -> event:event ->
      after:connection{next before now event == Some after} -> history now after

let rec reachable_handshake_has_no_http_work (#now:nat) (#c:connection) (trace:history now c)
  : Lemma
      (ensures handshake_driver_invariant c /\ c.last_activity <= now /\
        (c.position == Driving ==>
          (let action = Driver.next_action c.drive true c.reply_active in
           action == Driver.WriteTls \/ action == Driver.Linger \/ action == Driver.ReceiveTls)))
      (decreases trace) =
  match trace with
  | Accept _ _ -> ()
  | Step #_ #before prior at event after ->
      reachable_handshake_has_no_http_work prior;
      next_preserves_handshake_invariant before after at event;
      (match event with
       | SocketReady _ _ | SocketWrite _ _ | TlsResult _ _
       | AwaitInput _ | HalfClose _ _ | Sweep | StopServer -> ())

let reachable_core_call_has_handshake_snapshot (#now:nat) (#c:connection) (trace:history now c)
  : Lemma
      (requires c.position == Driving /\ Driver.next_action c.drive true c.reply_active == Driver.ReceiveTls)
      (ensures c.drive.wire_pending <= 16700 /\ c.drive.output_pending == 0 /\
        c.drive.mode == Driver.Serving /\ c.drive.request_pending == 0 /\
        c.drive.response_remaining == 0 /\ not c.reply_active) =
  reachable_handshake_has_no_http_work trace

let writable_wake_resumes_the_pending_write (#now:nat) (#c:connection) (trace:history now c)
    (later:nat) (ready:Events.socket_readiness) (read:io_result)
  : Lemma
      (requires c.position == Waiting /\ c.registered == Events.WatchWrite /\ ready.writable /\ not ready.hung_up)
      (ensures next c later (SocketReady ready read) == Some {c with position = Driving} /\
        Driver.next_action c.drive true c.reply_active == Driver.WriteTls) =
  reachable_handshake_has_no_http_work trace

let lingering_keeps_deadline_and_buffers (before after:connection) (now:nat) (event:event)
  : Lemma
      (requires before.position == Lingering /\ after.position == Lingering /\ next before now event == Some after)
      (ensures after == before) =
  match event with
  | SocketReady _ read -> (match read with | Retry | Transferred _ | IoFailed -> ())
  | SocketWrite _ _ | TlsResult _ _ | AwaitInput _ | HalfClose _ _ | Sweep | StopServer -> ()

let removed_and_established_have_no_handshake_steps (c:connection) (now:nat) (event:event)
  : Lemma
      (requires c.position == Removed \/ c.position == Application)
      (ensures next c now event == None) =
  match event with
  | SocketReady _ _ | SocketWrite _ _ | TlsResult _ _ | AwaitInput _ | HalfClose _ _ | Sweep | StopServer -> ()

(* AwaitInput skips the Rust receive gate. A failed call or a terminal
   disposition stops it, including when the subsequent close call fails. *)
noextract let event_stops_receive_gate (event:event) : Tot bool =
  match event with
  | TlsResult InputFailed _ | TlsResult (TerminalInput _ _) _
  | TlsResult (ShutdownOutputFailed _) _ -> true
  | _ -> false

noextract let terminal_for_receive (c:connection) : prop =
  c.position == Removed \/ c.drive.mode == Driver.Closing

let next_preserves_stopped_receive_gate (before after:connection) (now:nat) (event:event)
  : Lemma
      (requires next before now event == Some after /\
        (terminal_for_receive before \/ event_stops_receive_gate event))
      (ensures terminal_for_receive after) =
  if before.position = Removed then removed_and_established_have_no_handshake_steps before now event
  else match event with
  | SocketReady _ read -> (match read with | Retry | Transferred _ | IoFailed -> ())
  | SocketWrite write _ -> (match write with | Retry | Transferred _ | IoFailed -> ())
  | TlsResult result _ ->
      (match result with
       | InputFailed | NeedMore | ServerFlight _ _ _ | CompatibilityCcs | ClientFinished _
       | TerminalInput _ _ | ShutdownOutputFailed _ -> ())
  | AwaitInput _ | HalfClose _ _ | Sweep | StopServer -> ()

noextract let rec receive_gate_open (#now:nat) (#c:connection) (trace:history now c)
  : GTot bool (decreases trace) =
  match trace with
  | Accept _ _ -> true
  | Step prior _ event _ -> receive_gate_open prior && not (event_stops_receive_gate event)

let rec stopped_gate_is_terminal (#now:nat) (#c:connection) (trace:history now c)
  : Lemma (ensures not (receive_gate_open trace) ==> terminal_for_receive c) (decreases trace) =
  match trace with
  | Accept _ _ -> ()
  | Step #_ #before prior at event after ->
      stopped_gate_is_terminal prior;
      if not (receive_gate_open prior) || event_stops_receive_gate event
      then next_preserves_stopped_receive_gate before after at event
      else ()

noextract let keeps_cipher_selection (before after:connection) : prop =
  after.aes_enabled == before.aes_enabled /\
  (Some? before.suite ==> after.suite == before.suite)

let next_keeps_cipher_selection (before after:connection) (now:nat) (event:event)
  : Lemma
      (requires cipher_selection before /\ next before now event == Some after)
      (ensures keeps_cipher_selection before after) =
  match event with
  | SocketReady _ read -> (match read with | Retry | Transferred _ | IoFailed -> ())
  | SocketWrite write _ -> (match write with | Retry | Transferred _ | IoFailed -> ())
  | TlsResult result _ ->
      (match result with
       | InputFailed | NeedMore | ServerFlight _ _ _ | CompatibilityCcs | ClientFinished _
       | TerminalInput _ _ | ShutdownOutputFailed _ -> ())
  | AwaitInput _ | HalfClose _ _ | Sweep | StopServer -> ()
#pop-options
