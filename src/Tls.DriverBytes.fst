module Tls.DriverBytes

module S = FStar.Seq
module Ingress = Tls.SocketIngress
module Egress = Tls.SocketEgress
module Driver = Tls.DriverProgress
module Handshake = Tls.HandshakeDriver
module Events = Tls.ConnectionLifetime

type bytes = Ingress.wire

let accepts_input (c:Handshake.connection) : Tot bool =
  (c.position = Handshake.Driving || c.position = Handshake.Waiting || c.position = Handshake.Application) &&
  c.drive.mode <> Driver.Closing

noextract type input_bytes (capacity:nat) (accepting:bool) (length:nat) = {
  received: bytes;
  consumed: bytes;
  pending: p:bytes{S.length p == length};
  ingress: Ingress.ingress_history capacity accepting received consumed pending;
}

noextract let output_phase (c:Handshake.connection) (phase:Egress.write_phase) : prop =
  if c.position = Handshake.Removed then phase == Egress.Aborted \/ phase == Egress.Shutdown
  else if c.position = Handshake.Lingering then phase == Egress.Shutdown
  else if c.drive.mode = Driver.Closing then phase == Egress.Closing
  else phase == Egress.Sending

noextract type output_bytes (c:Handshake.connection) = {
  phase: p:Egress.write_phase{output_phase c p};
  staged: bytes;
  written: bytes;
  queued: q:bytes{S.length q == c.drive.output_pending};
  egress: Egress.egress_history 20480 phase staged written queued;
}

(* A positive socket result can belong to the TLS receive buffer or to the
   discard read in linger. A stale event has neither effect. *)
noextract let receives_wire (before after:Handshake.connection) (ready:Events.socket_readiness) : Tot bool =
  before.position = Handshake.Waiting && after.position = Handshake.Driving &&
  Events.decide_event before.registered ready = Events.Drive true

noextract let receives_discard (before after:Handshake.connection) (ready:Events.socket_readiness) : Tot bool =
  before.position = Handshake.Lingering && after.position = Handshake.Lingering &&
  Events.decide_event before.registered ready = Events.Drive true

#set-options "--fuel 2 --ifuel 1 --split_queries always --z3rlimit 350"

noextract let stop_input (#capacity #length:nat) (#before:bool)
    (input:input_bytes capacity before length) : GTot (input_bytes capacity false length) =
  if before then {input with ingress = Ingress.SocketStop input.ingress}
  else input

noextract let receive_bytes (#capacity #length:nat)
    (input:input_bytes capacity true length)
    (incoming:bytes{0 < S.length incoming /\ length + S.length incoming <= capacity})
  : GTot (input_bytes capacity true (length + S.length incoming)) =
  S.lemma_len_append input.pending incoming;
  { received = S.append input.received incoming; consumed = input.consumed;
    pending = S.append input.pending incoming; ingress = Ingress.SocketRead input.ingress incoming }

(* The reader offers the unused suffix of the receive allocation. Its
   positive count identifies the next bytes, while the old prefix is framed. *)
noextract let socket_read_prefix (#capacity #length:nat)
    (pending:bytes{S.length pending == length}) (count:pos{length + count <= capacity})
    (buffer:bytes{S.length buffer == capacity /\ S.slice buffer 0 length == pending})
  : GTot (incoming:bytes{
      S.length incoming == count /\ incoming == S.slice buffer length (length + count) /\
      S.append pending incoming == S.slice buffer 0 (length + count)}) =
  let next = S.slice buffer 0 (length + count) in
  S.lemma_len_slice buffer 0 (length + count);
  S.lemma_split next length;
  S.slice_slice buffer 0 (length + count) 0 length;
  S.slice_slice buffer 0 (length + count) length (length + count);
  S.slice buffer length (length + count)

noextract let consume_bytes (#capacity #length:nat)
    (input:input_bytes capacity true length) (n:nat{n <= length}) (continues:bool)
  : GTot (input_bytes capacity continues (length - n)) =
  S.lemma_len_slice input.pending n length;
  { received = input.received; consumed = S.append input.consumed (S.slice input.pending 0 n);
    pending = S.slice input.pending n length; ingress = Ingress.CoreInput input.ingress n continues }

noextract let frame_input (#capacity #length:nat) (#before:bool)
    (input:input_bytes capacity before length) (after:bool{after ==> before})
  : GTot (input_bytes capacity after length) =
  if after then input else stop_input input

noextract let stage_output (before after:Handshake.connection)
    (old:output_bytes before{old.phase == Egress.Sending /\ S.length old.queued == 0})
    (bytes:bytes{S.length bytes == after.drive.output_pending /\ S.length bytes <= 20480})
    (terminal:bool{output_phase after (if terminal then Egress.Closing else Egress.Sending)})
  : GTot (output_bytes after) =
  S.lemma_empty old.queued;
  { phase = if terminal then Egress.Closing else Egress.Sending;
    staged = S.append old.staged bytes; written = old.written;
    queued = bytes; egress = Egress.Stage old.egress bytes terminal }

noextract let write_output (before after:Handshake.connection)
    (old:output_bytes before{(old.phase == Egress.Sending \/ old.phase == Egress.Closing) /\
      output_phase after old.phase})
    (count:pos{count <= S.length old.queued /\ S.length old.queued - count == after.drive.output_pending})
  : GTot (output_bytes after) =
  let stop = S.length old.queued in
  S.lemma_len_slice old.queued count stop;
  { phase = old.phase; staged = old.staged; written = S.append old.written (S.slice old.queued 0 count);
    queued = S.slice old.queued count stop; egress = Egress.SocketWrite old.egress count }

noextract let frame_output (before after:Handshake.connection)
    (old:output_bytes before{
      before.drive.output_pending == after.drive.output_pending /\
      (after.position <> Handshake.Removed ==> output_phase after old.phase)})
  : GTot (output_bytes after) =
  if after.position = Handshake.Removed && (old.phase = Egress.Sending || old.phase = Egress.Closing) then
    {phase = Egress.Aborted; staged = old.staged; written = old.written; queued = old.queued;
     egress = Egress.AbortWrite old.egress}
  else {phase = old.phase; staged = old.staged; written = old.written; queued = old.queued; egress = old.egress}

noextract let start_input (capacity:nat) : GTot (input_bytes capacity true 0) =
  {received = S.empty; consumed = S.empty; pending = S.empty; ingress = Ingress.IngressStart}

noextract let start_output (c:Handshake.connection{c.drive.output_pending == 0 /\ output_phase c Egress.Sending})
  : GTot (output_bytes c) =
  {phase = Egress.Sending; staged = S.empty; written = S.empty; queued = S.empty; egress = Egress.EgressStart}

noextract let retry_output (before after:Handshake.connection)
    (old:output_bytes before{
      (old.phase == Egress.Sending \/ old.phase == Egress.Closing) /\
      before.drive.output_pending == after.drive.output_pending /\
      (after.position <> Handshake.Removed ==> output_phase after old.phase)})
  : GTot (output_bytes after) =
  let retried = {old with egress = Egress.WriteRetry old.egress} in
  frame_output before after retried

noextract let finish_output (before after:Handshake.connection)
    (old:output_bytes before{
      old.phase == Egress.Closing /\ S.length old.queued == 0 /\
      after.drive.output_pending == 0 /\ output_phase after Egress.Shutdown})
  : GTot (output_bytes after) =
  S.lemma_empty old.queued;
  {phase = Egress.Shutdown; staged = old.staged; written = old.written;
   queued = S.empty; egress = Egress.FinishShutdown old.egress}
