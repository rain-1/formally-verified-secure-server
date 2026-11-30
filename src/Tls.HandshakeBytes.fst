module Tls.HandshakeBytes

module S = FStar.Seq
module Ingress = Tls.SocketIngress
module Egress = Tls.SocketEgress
module Events = Tls.ConnectionLifetime
module Handshake = Tls.HandshakeDriver
open Tls.DriverBytes

#set-options "--fuel 2 --ifuel 1 --split_queries always --z3rlimit 350"

noextract type connection_bytes (c:Handshake.connection) = {
  wire: input_bytes 16700 (accepts_input c) c.drive.wire_pending;
  output: output_bytes c;
  discarded: bytes;
}

let observed_length (before after:Handshake.connection) (event:Handshake.event) : Tot nat =
  match event with
  | Handshake.SocketReady ready (Handshake.Transferred n) ->
      if receives_wire before after ready || receives_discard before after ready then n else 0
  | Handshake.TlsResult (Handshake.ServerFlight _ emitted _) _
  | Handshake.TlsResult (Handshake.TerminalInput _ emitted) _ -> emitted
  | _ -> 0

private let next_wire
    (before:Handshake.connection{Handshake.handshake_driver_invariant before}) (at:nat) (ev:Handshake.event)
    (after:Handshake.connection{Handshake.next before at ev == Some after})
    (old:input_bytes 16700 (accepts_input before) before.drive.wire_pending)
    (observed:bytes{S.length observed == observed_length before after ev})
  : GTot (input_bytes 16700 (accepts_input after) after.drive.wire_pending) =
  match ev with
  | Handshake.SocketReady ready (Handshake.Transferred _) ->
      if receives_wire before after ready then receive_bytes old observed
      else frame_input old (accepts_input after)
  | Handshake.SocketReady ready Handshake.Retry ->
      if receives_wire before after ready then {old with ingress = Ingress.SocketRetry old.ingress}
      else frame_input old (accepts_input after)
  | Handshake.TlsResult (Handshake.ServerFlight count _ _) _
  | Handshake.TlsResult (Handshake.ClientFinished count) _ -> consume_bytes old count true
  | Handshake.TlsResult Handshake.CompatibilityCcs _ -> consume_bytes old 6 true
  | Handshake.TlsResult (Handshake.TerminalInput count _) _
  | Handshake.TlsResult (Handshake.ShutdownOutputFailed count) _ -> consume_bytes old count false
  | _ -> frame_input old (accepts_input after)

private let next_output
    (before:Handshake.connection{Handshake.handshake_driver_invariant before}) (at:nat) (ev:Handshake.event)
    (after:Handshake.connection{Handshake.next before at ev == Some after})
    (old:output_bytes before) (observed:bytes{S.length observed == observed_length before after ev})
  : GTot (output_bytes after) =
  match ev with
  | Handshake.SocketWrite (Handshake.Transferred count) _ ->
      if after.position = Handshake.Removed then frame_output before after old
      else write_output before after old count
  | Handshake.SocketWrite Handshake.Retry _ -> retry_output before after old
  | Handshake.HalfClose true _ -> finish_output before after old
  | Handshake.TlsResult (Handshake.ServerFlight _ _ _) _ -> stage_output before after old observed false
  | Handshake.TlsResult (Handshake.TerminalInput _ _) _ -> stage_output before after old observed true
  | _ -> frame_output before after old

noextract let advance_bytes
    (#now:nat) (#before:Handshake.connection) (trace:Handshake.history now before)
    (at:nat{now <= at}) (ev:Handshake.event) (after:Handshake.connection{Handshake.next before at ev == Some after})
    (old:connection_bytes before) (observed:bytes{S.length observed == observed_length before after ev})
  : GTot (connection_bytes after) =
  Handshake.reachable_handshake_has_no_http_work trace;
  Handshake.next_preserves_handshake_invariant before after at ev;
  let discarded =
    match ev with
    | Handshake.SocketReady ready (Handshake.Transferred _) ->
        if receives_discard before after ready then S.append old.discarded observed else old.discarded
    | _ -> old.discarded in
  { wire = next_wire before at ev after old.wire observed;
    output = next_output before at ev after old.output observed;
    discarded = discarded }

noextract type observed_history : now:nat -> c:Handshake.connection -> Handshake.history now c -> Type0 =
  | ObserveAccept : now:nat -> aes_enabled:bool ->
      observed_history now (Handshake.accept now aes_enabled) (Handshake.Accept now aes_enabled)
  | ObserveStep :
      #now:nat -> #before:Handshake.connection -> #trace:Handshake.history now before ->
      prior:observed_history now before trace ->
      at:nat{now <= at} -> event:Handshake.event ->
      after:Handshake.connection{Handshake.next before at event == Some after} ->
      observed:bytes{S.length observed == observed_length before after event} ->
      observed_history at after (Handshake.Step trace at event after)

noextract let rec collect_observed_bytes
    (#now:nat) (#c:Handshake.connection) (#trace:Handshake.history now c) (history:observed_history now c trace)
  : GTot (connection_bytes c) (decreases history) =
  match history with
  | ObserveAccept now aes_enabled ->
      {wire = start_input 16700; output = start_output (Handshake.accept now aes_enabled); discarded = S.empty}
  | ObserveStep #_ #_ #previous prior at event after bytes ->
      advance_bytes previous at event after (collect_observed_bytes prior) bytes

let stages_handshake_output (event:Handshake.event) : Tot bool =
  match event with
  | Handshake.TlsResult (Handshake.ServerFlight _ _ _) _
  | Handshake.TlsResult (Handshake.TerminalInput _ _) _ -> true
  | _ -> false

let step_preserves_staged_output
    (#now:nat) (#before:Handshake.connection) (#trace:Handshake.history now before)
    (prior:observed_history now before trace) (at:nat{now <= at})
    (event:Handshake.event{not (stages_handshake_output event)})
    (after:Handshake.connection{Handshake.next before at event == Some after})
    (data:bytes{S.length data == observed_length before after event})
  : Lemma (ensures
      (collect_observed_bytes (ObserveStep prior at event after data)).output.staged ==
      (collect_observed_bytes prior).output.staged) =
  match event with
  | Handshake.SocketReady _ _ -> ()
  | Handshake.SocketWrite write _ ->
      (match write with | Handshake.Retry | Handshake.Transferred _ | Handshake.IoFailed -> ())
  | Handshake.HalfClose ok _ -> if ok then () else ()
  | Handshake.TlsResult _ _ | Handshake.AwaitInput _ | Handshake.Sweep | Handshake.StopServer -> ()

private let rec before_first_flight_has_no_output
    (#now:nat) (#c:Handshake.connection) (#trace:Handshake.history now c)
    (history:observed_history now c trace)
  : Lemma (ensures (Handshake.WaitingForHello? c.handshake /\ Handshake.receive_gate_open trace ==>
      (collect_observed_bytes history).output.staged == S.empty))
    (decreases history) =
  match history with
  | ObserveAccept _ _ -> ()
  | ObserveStep #_ #before #prefix prior at event after data ->
      if Handshake.WaitingForHello? c.handshake && Handshake.receive_gate_open trace then (
        Handshake.reachable_handshake_has_no_http_work prefix;
        Handshake.next_preserves_handshake_invariant before after at event;
        Handshake.next_keeps_cipher_selection before after at event;
        before_first_flight_has_no_output prior;
        match event with
        | Handshake.TlsResult (Handshake.ServerFlight _ _ _) _ -> assert False
        | Handshake.TlsResult (Handshake.TerminalInput _ _) _ -> assert False
        | _ -> step_preserves_staged_output prior at event after data
      )

let first_flight_is_exact_staged_output
    (#now:nat) (#before:Handshake.connection) (#trace:Handshake.history now before)
    (prior:observed_history now before trace) (at:nat{now <= at})
    (count emitted:pos) (suite:Handshake.record_suite) (registered_ok:bool)
    (after:Handshake.connection{
      Handshake.next before at (Handshake.TlsResult (Handshake.ServerFlight count emitted suite) registered_ok) == Some after})
    (data:bytes{S.length data == emitted})
  : Lemma (ensures
      (let event = Handshake.TlsResult (Handshake.ServerFlight count emitted suite) registered_ok in
       let streams = collect_observed_bytes (ObserveStep prior at event after data) in
       streams.output.staged == data /\ streams.output.queued == data /\ streams.output.written == S.empty)) =
  Handshake.reachable_handshake_has_no_http_work trace;
  Handshake.stopped_gate_is_terminal trace;
  before_first_flight_has_no_output prior;
  let old = (collect_observed_bytes prior).output in
  Egress.egress_conserves_staged_bytes 20480 old.egress;
  S.lemma_empty old.written;
  S.append_empty_l data

noextract let observe_socket_read
    (#now:nat) (#before:Handshake.connection) (#trace:Handshake.history now before)
    (prior:observed_history now before trace) (at:nat{now <= at})
    (ready:Events.socket_readiness) (count:pos{before.drive.wire_pending + count <= 16700})
    (after:Handshake.connection{
      Handshake.next before at (Handshake.SocketReady ready (Handshake.Transferred count)) == Some after /\
      receives_wire before after ready})
    (buffer:bytes{S.length buffer == 16700 /\
      S.slice buffer 0 before.drive.wire_pending == (collect_observed_bytes prior).wire.pending})
  : GTot (incoming:bytes{S.length incoming == count /\
      incoming == S.slice buffer before.drive.wire_pending (before.drive.wire_pending + count)} &
      observation:observed_history at after
        (Handshake.Step trace at (Handshake.SocketReady ready (Handshake.Transferred count)) after){
          observation == ObserveStep prior at (Handshake.SocketReady ready (Handshake.Transferred count)) after incoming /\
          (collect_observed_bytes observation).wire.pending == S.slice buffer 0 (before.drive.wire_pending + count)}) =
  let event = Handshake.SocketReady ready (Handshake.Transferred count) in
  let pending = (collect_observed_bytes prior).wire.pending in
  let incoming = socket_read_prefix #16700 #before.drive.wire_pending pending count buffer in
  Handshake.reachable_handshake_has_no_http_work trace;
  (| incoming, ObserveStep prior at event after incoming |)

noextract let observe_socket_write
    (#now:nat) (#before:Handshake.connection) (#trace:Handshake.history now before)
    (prior:observed_history now before trace) (at:nat{now <= at})
    (offered:bytes{offered == (collect_observed_bytes prior).output.queued})
    (count:pos{count <= S.length offered}) (registered_ok:bool)
    (after:Handshake.connection{
      Handshake.next before at (Handshake.SocketWrite (Handshake.Transferred count) registered_ok) == Some after /\
      after.position <> Handshake.Removed})
  : GTot (observation:observed_history at after
      (Handshake.Step trace at (Handshake.SocketWrite (Handshake.Transferred count) registered_ok) after){
        observation == ObserveStep prior at (Handshake.SocketWrite (Handshake.Transferred count) registered_ok) after S.empty /\
        (collect_observed_bytes observation).output.written ==
          S.append (collect_observed_bytes prior).output.written (S.slice offered 0 count) /\
        (collect_observed_bytes observation).output.queued == S.slice offered count (S.length offered)}) =
  Handshake.reachable_handshake_has_no_http_work trace;
  ObserveStep prior at (Handshake.SocketWrite (Handshake.Transferred count) registered_ok) after S.empty

noextract let observe_half_close
    (#now:nat) (#before:Handshake.connection) (#trace:Handshake.history now before)
    (prior:observed_history now before trace) (at:nat{now <= at})
    (shutdown_ok registered_ok:bool)
    (after:Handshake.connection{Handshake.next before at (Handshake.HalfClose shutdown_ok registered_ok) == Some after})
  : GTot (observation:observed_history at after
      (Handshake.Step trace at (Handshake.HalfClose shutdown_ok registered_ok) after){
        observation == ObserveStep prior at (Handshake.HalfClose shutdown_ok registered_ok) after S.empty /\
        (let old = collect_observed_bytes prior in
         let streams = collect_observed_bytes observation in
         streams.output.phase == (if shutdown_ok then Egress.Shutdown else Egress.Aborted) /\
         streams.output.queued == S.empty /\ streams.output.staged == old.output.staged /\
         streams.output.written == old.output.written /\ streams.wire.pending == old.wire.pending)}) =
  Handshake.half_close_outcome before after at shutdown_ok registered_ok;
  Handshake.reachable_handshake_has_no_http_work trace;
  let observation = ObserveStep prior at (Handshake.HalfClose shutdown_ok registered_ok) after S.empty in
  S.lemma_empty (collect_observed_bytes observation).output.queued;
  observation

noextract let observe_nonprogressing_write
    (#now:nat) (#before:Handshake.connection) (#trace:Handshake.history now before)
    (prior:observed_history now before trace) (at:nat{now <= at})
    (write:Handshake.io_result{not (Handshake.Transferred? write)}) (registered_ok:bool)
    (after:Handshake.connection{Handshake.next before at (Handshake.SocketWrite write registered_ok) == Some after})
  : GTot (observation:observed_history at after
      (Handshake.Step trace at (Handshake.SocketWrite write registered_ok) after){
        observation == ObserveStep prior at (Handshake.SocketWrite write registered_ok) after S.empty /\
        (let old = (collect_observed_bytes prior).output in
         let output = (collect_observed_bytes observation).output in
         output.phase == (if after.position = Handshake.Removed then Egress.Aborted else old.phase) /\
         output.queued == old.queued /\ output.staged == old.staged /\ output.written == old.written)}) =
  Handshake.nonprogressing_write_outcome before after at write registered_ok;
  Handshake.reachable_handshake_has_no_http_work trace;
  ObserveStep prior at (Handshake.SocketWrite write registered_ok) after S.empty

(* At client Finished the staged handshake stream is already drained.
   The ciphertext buffered for application processing is exactly the
   unconsumed suffix of the stream from the original accept. *)
noextract let completed_handshake_bytes
    (#now:nat) (#c:Handshake.connection{c.position == Handshake.Application})
    (#trace:Handshake.history now c) (history:observed_history now c trace)
  : GTot (streams:connection_bytes c{
      streams.wire.received == S.append streams.wire.consumed streams.wire.pending /\
      streams.output.phase == Egress.Sending /\ streams.output.queued == S.empty /\
      streams.output.staged == streams.output.written}) =
  Handshake.reachable_handshake_has_no_http_work trace;
  let streams = collect_observed_bytes history in
  Ingress.ingress_conserves_received_bytes 16700 streams.wire.ingress;
  Egress.egress_conserves_staged_bytes 20480 streams.output.egress;
  S.lemma_empty streams.output.queued;
  S.append_empty_r streams.output.written;
  streams
