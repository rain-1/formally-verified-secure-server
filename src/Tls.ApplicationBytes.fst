module Tls.ApplicationBytes

module S = FStar.Seq
module Ingress = Tls.SocketIngress
module Egress = Tls.SocketEgress
module Driver = Tls.DriverProgress
module Events = Tls.ConnectionLifetime
module Handshake = Tls.HandshakeDriver
module App = Tls.ApplicationDriver
module HandshakeBytes = Tls.HandshakeBytes
open Tls.DriverBytes

noextract type connection_bytes (c:App.connection) = {
  wire: input_bytes 16700 (accepts_input c.socket) c.socket.drive.wire_pending;
  request: input_bytes 8192 (accepts_input c.socket) c.socket.drive.request_pending;
  output: output_bytes c.socket;
  discarded: bytes;
}

let observed_length (before after:App.connection) (event:App.event) : Tot nat =
  match event with
  | App.Transport (Handshake.SocketReady ready (Handshake.Transferred n)) ->
      if receives_wire before.socket after.socket ready || receives_discard before.socket after.socket ready then n else 0
  | App.Input (App.Delivered _ payload) _ -> payload
  | App.Input (App.Terminal _ emitted) _ -> emitted
  | App.Seal -> after.socket.drive.output_pending
  | App.RetireAndClose (App.CloseOutput n) -> n
  | _ -> 0

#set-options "--fuel 2 --ifuel 1 --split_queries always --z3rlimit 350"

private let next_wire
    (before:App.connection{App.valid_driver before}) (at:nat) (ev:App.event)
    (after:App.connection{App.next before at ev == Some after})
    (old:input_bytes 16700 (accepts_input before.socket) before.socket.drive.wire_pending)
    (observed:bytes{S.length observed == observed_length before after ev})
  : GTot (input_bytes 16700 (accepts_input after.socket) after.socket.drive.wire_pending) =
  match ev with
  | App.Transport (Handshake.SocketReady ready (Handshake.Transferred _)) ->
      if receives_wire before.socket after.socket ready then receive_bytes old observed
      else frame_input old (accepts_input after.socket)
  | App.Transport (Handshake.SocketReady ready Handshake.Retry) ->
      if receives_wire before.socket after.socket ready then {old with ingress = Ingress.SocketRetry old.ingress}
      else frame_input old (accepts_input after.socket)
  | App.Input (App.Delivered consumed _) _ -> consume_bytes old consumed true
  | App.Input (App.Terminal consumed _) _ | App.Input (App.ShutdownOutputFailed consumed) _ ->
      consume_bytes old consumed false
  | _ -> frame_input old (accepts_input after.socket)

private let next_request
    (before:App.connection{App.valid_driver before}) (at:nat) (ev:App.event)
    (after:App.connection{App.next before at ev == Some after})
    (old:input_bytes 8192 (accepts_input before.socket) before.socket.drive.request_pending)
    (observed:bytes{S.length observed == observed_length before after ev})
  : GTot (input_bytes 8192 (accepts_input after.socket) after.socket.drive.request_pending) =
  match ev with
  | App.Input (App.Delivered _ payload) _ ->
      if payload = 0 then old else receive_bytes old observed
  | App.RetireKeepAlive ->
      (match before.active_reply with
       | Some reply -> consume_bytes old reply.consumed true
       | None -> assert False; FStar.Pervasives.false_elim ())
  | _ -> frame_input old (accepts_input after.socket)

private let next_output
    (before:App.connection{App.valid_driver before}) (at:nat) (ev:App.event)
    (after:App.connection{App.next before at ev == Some after})
    (old:output_bytes before.socket) (observed:bytes{S.length observed == observed_length before after ev})
  : GTot (output_bytes after.socket) =
  match ev with
  | App.Transport (Handshake.SocketWrite (Handshake.Transferred count) _) ->
      if after.socket.position = Handshake.Removed then frame_output before.socket after.socket old
      else write_output before.socket after.socket old count
  | App.Transport (Handshake.SocketWrite Handshake.Retry _) ->
      retry_output before.socket after.socket old
  | App.Transport (Handshake.HalfClose true _) ->
      finish_output before.socket after.socket old
  | App.Input (App.Terminal _ _) _ | App.RetireAndClose (App.CloseOutput _) ->
      stage_output before.socket after.socket old observed true
  | App.Seal -> stage_output before.socket after.socket old observed false
  | _ -> frame_output before.socket after.socket old

noextract let advance_bytes (#now:nat) (#before:App.connection) (trace:App.history now before)
    (at:nat{now <= at}) (ev:App.event) (after:App.connection{App.next before at ev == Some after})
    (old:connection_bytes before) (observed:bytes{S.length observed == observed_length before after ev})
  : GTot (connection_bytes after) =
  App.reachable_application_driver trace;
  App.next_preserves_driver before after at ev;
  let discarded =
    match ev with
    | App.Transport (Handshake.SocketReady ready (Handshake.Transferred _)) ->
        if receives_discard before.socket after.socket ready then S.append old.discarded observed else old.discarded
    | _ -> old.discarded in
  { wire = next_wire before at ev after old.wire observed;
    request = next_request before at ev after old.request observed;
    output = next_output before at ev after old.output observed;
    discarded = discarded }

let byte_streams_are_conserved (c:App.connection) (streams:connection_bytes c)
  : Lemma (ensures streams.wire.received == S.append streams.wire.consumed streams.wire.pending /\
      streams.request.received == S.append streams.request.consumed streams.request.pending /\
      streams.output.staged == S.append streams.output.written streams.output.queued) =
  Ingress.ingress_conserves_received_bytes 16700 streams.wire.ingress;
  Ingress.ingress_conserves_received_bytes 8192 streams.request.ingress;
  Egress.egress_conserves_staged_bytes 20480 streams.output.egress

(* The application history inherits the exact observations from accept
   through client Finished. HTTP input starts empty at that handoff. *)
noextract type observed_history : now:nat -> c:App.connection -> App.history now c -> Type0 =
  | HandshakeBytes :
      #now:nat -> #before:Handshake.connection{before.position == Handshake.Application} ->
      prefix:Handshake.history now before ->
      observations:HandshakeBytes.observed_history now before prefix ->
      observed_history now (App.enter before) (App.FromHandshake prefix)
  | ObserveStep :
      #now:nat -> #before:App.connection -> #trace:App.history now before ->
      prior:observed_history now before trace ->
      at:nat{now <= at} -> event:App.event ->
      after:App.connection{App.next before at event == Some after} ->
      observed:bytes{S.length observed == observed_length before after event} ->
      observed_history at after (App.Step trace at event after)

noextract let rec collect_observed_bytes
    (#now:nat) (#c:App.connection) (#trace:App.history now c) (history:observed_history now c trace)
  : GTot (connection_bytes c) (decreases history) =
  match history with
  | HandshakeBytes prefix observations ->
      Handshake.reachable_handshake_has_no_http_work prefix;
      let handshake = HandshakeBytes.completed_handshake_bytes observations in
      let outgoing = handshake.output in
      { wire = handshake.wire;
        request = start_input 8192;
        output = { phase = outgoing.phase; staged = outgoing.staged; written = outgoing.written;
          queued = outgoing.queued; egress = outgoing.egress };
        discarded = handshake.discarded }
  | ObserveStep #_ #_ #previous prior at event after bytes ->
      advance_bytes previous at event after (collect_observed_bytes prior) bytes

noextract let observe_socket_read
    (#now:nat) (#before:App.connection) (#trace:App.history now before)
    (prior:observed_history now before trace) (at:nat{now <= at})
    (ready:Events.socket_readiness) (count:pos{before.socket.drive.wire_pending + count <= 16700})
    (after:App.connection{
      App.next before at (App.Transport (Handshake.SocketReady ready (Handshake.Transferred count))) == Some after /\
      receives_wire before.socket after.socket ready})
    (buffer:bytes{S.length buffer == 16700 /\
      S.slice buffer 0 before.socket.drive.wire_pending == (collect_observed_bytes prior).wire.pending})
  : GTot (incoming:bytes{S.length incoming == count /\
      incoming == S.slice buffer before.socket.drive.wire_pending (before.socket.drive.wire_pending + count)} &
      observation:observed_history at after
        (App.Step trace at (App.Transport (Handshake.SocketReady ready (Handshake.Transferred count))) after){
          observation == ObserveStep prior at (App.Transport (Handshake.SocketReady ready (Handshake.Transferred count))) after incoming /\
          (collect_observed_bytes observation).wire.pending == S.slice buffer 0 (before.socket.drive.wire_pending + count)}) =
  let event = App.Transport (Handshake.SocketReady ready (Handshake.Transferred count)) in
  let pending = (collect_observed_bytes prior).wire.pending in
  let incoming = socket_read_prefix #16700 #before.socket.drive.wire_pending pending count buffer in
  App.reachable_application_driver trace;
  (| incoming, ObserveStep prior at event after incoming |)

noextract let observe_socket_write
    (#now:nat) (#before:App.connection) (#trace:App.history now before)
    (prior:observed_history now before trace) (at:nat{now <= at})
    (offered:bytes{offered == (collect_observed_bytes prior).output.queued})
    (count:pos{count <= S.length offered}) (registered_ok:bool)
    (after:App.connection{
      App.next before at (App.Transport (Handshake.SocketWrite (Handshake.Transferred count) registered_ok)) == Some after /\
      after.socket.position <> Handshake.Removed})
  : GTot (observation:observed_history at after
      (App.Step trace at (App.Transport (Handshake.SocketWrite (Handshake.Transferred count) registered_ok)) after){
        observation == ObserveStep prior at (App.Transport (Handshake.SocketWrite (Handshake.Transferred count) registered_ok)) after S.empty /\
        (collect_observed_bytes observation).output.written ==
          S.append (collect_observed_bytes prior).output.written (S.slice offered 0 count) /\
        (collect_observed_bytes observation).output.queued == S.slice offered count (S.length offered)}) =
  App.reachable_application_driver trace;
  ObserveStep prior at (App.Transport (Handshake.SocketWrite (Handshake.Transferred count) registered_ok)) after S.empty

noextract let observe_half_close
    (#now:nat) (#before:App.connection) (#trace:App.history now before)
    (prior:observed_history now before trace) (at:nat{now <= at})
    (shutdown_ok registered_ok:bool)
    (after:App.connection{
      App.next before at (App.Transport (Handshake.HalfClose shutdown_ok registered_ok)) == Some after})
  : GTot (observation:observed_history at after
      (App.Step trace at (App.Transport (Handshake.HalfClose shutdown_ok registered_ok)) after){
        observation == ObserveStep prior at (App.Transport (Handshake.HalfClose shutdown_ok registered_ok)) after S.empty /\
        (let old = collect_observed_bytes prior in
         let streams = collect_observed_bytes observation in
         streams.output.phase == (if shutdown_ok then Egress.Shutdown else Egress.Aborted) /\
         streams.output.queued == S.empty /\ streams.output.staged == old.output.staged /\
         streams.output.written == old.output.written /\ streams.wire.pending == old.wire.pending /\
         streams.request.pending == old.request.pending)}) =
  App.reachable_application_driver trace;
  Handshake.half_close_outcome before.socket after.socket at shutdown_ok registered_ok;
  let observation = ObserveStep prior at (App.Transport (Handshake.HalfClose shutdown_ok registered_ok)) after S.empty in
  S.lemma_empty (collect_observed_bytes observation).output.queued;
  observation

noextract let observe_nonprogressing_write
    (#now:nat) (#before:App.connection) (#trace:App.history now before)
    (prior:observed_history now before trace) (at:nat{now <= at})
    (write:Handshake.io_result{not (Handshake.Transferred? write)}) (registered_ok:bool)
    (after:App.connection{App.next before at (App.Transport (Handshake.SocketWrite write registered_ok)) == Some after})
  : GTot (observation:observed_history at after
      (App.Step trace at (App.Transport (Handshake.SocketWrite write registered_ok)) after){
        observation == ObserveStep prior at (App.Transport (Handshake.SocketWrite write registered_ok)) after S.empty /\
        (let old = (collect_observed_bytes prior).output in
         let output = (collect_observed_bytes observation).output in
         output.phase == (if after.socket.position = Handshake.Removed then Egress.Aborted else old.phase) /\
         output.queued == old.queued /\ output.staged == old.staged /\ output.written == old.written)}) =
  App.reachable_application_driver trace;
  Handshake.nonprogressing_write_outcome before.socket after.socket at write registered_ok;
  ObserveStep prior at (App.Transport (Handshake.SocketWrite write registered_ok)) after S.empty

noextract let conserved_bytes_for_application_history
    (#now:nat) (#c:App.connection) (#trace:App.history now c) (history:observed_history now c trace)
  : GTot (streams:connection_bytes c{
      streams.wire.received == S.append streams.wire.consumed streams.wire.pending /\
      streams.request.received == S.append streams.request.consumed streams.request.pending /\
      streams.output.staged == S.append streams.output.written streams.output.queued}) =
  let streams = collect_observed_bytes history in
  byte_streams_are_conserved c streams;
  streams

let active_reply_keeps_its_request (#now:nat) (#before:App.connection) (trace:App.history now before)
    (at:nat{now <= at}) (ev:App.event) (after:App.connection{App.next before at ev == Some after})
    (reply:App.reply{before.active_reply == Some reply /\ after.active_reply == Some reply})
    (old:connection_bytes before) (observed:bytes{S.length observed == observed_length before after ev})
  : Lemma
      (ensures
        (let next = advance_bytes trace at ev after old observed in
         next.request.received == old.request.received /\
         next.request.consumed == old.request.consumed /\
         next.request.pending == old.request.pending)) =
  App.reachable_application_driver trace;
  match ev with
  | App.Input _ _ | App.RetireKeepAlive -> assert False
  | _ -> ()
