module Tls.SecurityTrace

module Peer = Tls.PeerCertificate
module Credential = Tls.PeerCredential
module B = LowStar.Buffer
module HS = FStar.HyperStack
module Seq = FStar.Seq
module Sequence = Tls.Sequence
module Spec = Tls.Spec
module TLS = Tls.Trace
module U8 = FStar.UInt8
module U32 = FStar.UInt32
module Util = Tls.Util
module Conn = Tls.Conn
module State = Tls.State
module P256 = Spec.P256

#set-options "--fuel 1 --ifuel 1 --split_queries always --z3rlimit 300"

(* Locally allocated run IDs identify instances. The transcript independently
   identifies which client and server runs can be partners. *)
noeq type handshake = {
  client_hello: hello:Spec.bytes{Seq.length hello <= 4100};
  server_transcript: transcript:Spec.bytes{Seq.length transcript <= 20480};
  server_flight: Spec.bytes;
  suite: TLS.negotiated_suite;
  server_key: Peer.public_point;
}

noeq type session = {
  handshake: handshake;
  client_finished: Spec.bytes;
}

type endpoint =
  | ClientRun : nat -> endpoint
  | ServerRun : nat -> endpoint

noeq type record_position = {
  channel: session;
  direction: TLS.application_direction;
  number: nat;
}

noeq type protected_record = {
  position: record_position;
  ciphertext: Spec.bytes;
  content: Spec.bytes;
}

noeq type wire_observation =
  | NetworkRead : endpoint -> Spec.bytes -> wire_observation
  | NetworkWrite : endpoint -> Spec.bytes -> wire_observation
  | ConnectionClosed : endpoint -> wire_observation

noeq type event =
  | ServerFlightSealed : nat -> handshake -> event
  | ClientAccepted : nat -> session -> event
  | ServerEstablished : nat -> session -> event
  | ApplicationSealed : endpoint -> protected_record -> event
  | ApplicationSent : endpoint -> protected_record -> event
  | ApplicationDelivered : endpoint -> protected_record -> event
  | ReceiveGateOpened : endpoint -> event
  | AuthenticationFailed : endpoint -> event
  | ServerKeyRevealed : Peer.public_point -> event
  | SessionSecretsRevealed : endpoint -> event
  | Wire : wire_observation -> event

type run = Seq.seq event

noextract let earlier (log:run) (at:nat{at <= Seq.length log})
    (pattern:event -> prop) : prop =
  exists (i:nat{i < at}). pattern (Seq.index log i)

noextract let unique_earlier (log:run) (at:nat{at <= Seq.length log})
    (pattern:event -> prop) : prop =
  exists (i:nat{i < at}).
    pattern (Seq.index log i) /\
    (forall (j:nat{j < at}). pattern (Seq.index log j) ==> i == j)

noextract let flight_matches (honest:endpoint -> bool) (exchange:handshake) (entry:event) : prop =
  match entry with
  | ServerFlightSealed server flight -> honest (ServerRun server) /\ flight == exchange
  | _ -> False

noextract let signing_key_fresh (log:run) (at:nat{at <= Seq.length log})
    (key:Peer.public_point) : prop =
  ~ (earlier log at (fun entry -> entry == ServerKeyRevealed key))

(* A client accept exposes the values checked by the concrete peer model.
   The policy is the client's configured policy for its reference identity. *)
noextract let client_accepts (connection:session) (scalar:TLS.traffic_secret)
    (policy:Credential.certificate_policy) : prop =
  let exchange = connection.handshake in
  let suite = exchange.suite in
  let hello = exchange.client_hello in
  let flight = exchange.server_flight in
  (match TLS.peer_certificate_entries hello flight exchange.server_transcript with
   | None -> False
   | Some entries -> Credential.authorizes_leaf_key policy entries exchange.server_key) /\
  TLS.peer_open_server_transcript suite scalar hello flight == Some exchange.server_transcript /\
  (exists (finished:Spec.bytes{Seq.length finished == 58}).
    TLS.peer_finished_with_authorized_certificate suite scalar hello flight policy == Some finished /\
    finished == connection.client_finished)

#push-options "--fuel 1 --ifuel 1 --split_queries always --z3rlimit 220"
noextract let project_client_acceptance
    (suite:TLS.negotiated_suite) (scalar:TLS.traffic_secret)
    (hello:Spec.bytes{Seq.length hello <= 4100}) (flight:Spec.bytes)
    (policy:Credential.certificate_policy)
    (finished:Spec.bytes{Seq.length finished == 58 /\
      TLS.peer_finished_with_authorized_certificate suite scalar hello flight policy == Some finished})
  : GTot (accepted:session{client_accepts accepted scalar policy /\
      accepted.handshake.client_hello == hello /\ accepted.handshake.server_flight == flight /\
      accepted.handshake.suite == suite /\ accepted.client_finished == finished}) =
  TLS.peer_finished_requires_authorized_certificate suite scalar hello flight policy finished;
  match TLS.peer_open_server_transcript suite scalar hello flight with
  | None -> FStar.Pervasives.false_elim ()
  | Some transcript ->
      match TLS.peer_certificate_entries hello flight transcript with
      | None -> FStar.Pervasives.false_elim ()
      | Some entries ->
          match Credential.authorized_leaf_key policy entries with
          | None ->
              let impossible (point:Peer.public_point)
                : Lemma (Credential.authorizes_leaf_key policy entries point ==>
                    Credential.authorized_leaf_key policy entries == Some point) =
                Credential.authorized_leaf_key_exact policy entries point in
              FStar.Classical.forall_intro impossible;
              FStar.Pervasives.false_elim ()
          | Some server_key ->
              Credential.authorized_leaf_key_exact policy entries server_key;
              let accepted = {
                handshake = {client_hello = hello; server_transcript = transcript;
                  server_flight = flight; suite; server_key};
                client_finished = finished;
              } in
              FStar.Classical.exists_intro (fun (f:Spec.bytes{Seq.length f == 58}) ->
                TLS.peer_finished_with_authorized_certificate suite scalar hello flight policy == Some f /\
                f == accepted.client_finished) finished;
              accepted
#pop-options

noextract let server_flight_agrees (exchange:handshake) (model:TLS.handshake_model) : prop =
  model.suite == exchange.suite /\
  model.server_wire == exchange.server_flight /\
  model.server_transcript == exchange.server_transcript

(* The flight's ClientHello and signer come from the same native call that
   produced the transcript and encrypted flight. *)
noextract let project_reported_server_flight
    (before after:HS.mem) (state:State.stb) (transcript:State.trb)
    (chain:Util.ibuf{B.length chain <= 12000})
    (key:Util.ibuf{B.length key == 32})
    (random:Util.ibuf{B.length random == 96})
    (wire:Util.ibuf) (out:Util.ibuf{B.length out == 20480}) (result:Conn.resb)
    (length:nat{Conn.reported_server_flight before after state transcript chain key random
      wire out result length})
  : GTot (model:TLS.handshake_model &
    exchange:handshake{
      server_flight_agrees exchange model /\
      exchange.client_hello == Seq.slice (B.as_seq before wire) 5 (5 + length) /\
      Peer.matches_signing_key exchange.server_key (B.as_seq before key) /\
      exchange.server_flight == Seq.slice (B.as_seq after out) 0 (U32.v (B.get after result 1)) /\
      TLS.observed_flight after state transcript out result model (5 + length)}) =
  let model =
    TLS.reconstruct_reported_flight before after state transcript chain key random wire out result length in
  let hello = Seq.slice (B.as_seq before wire) 5 (5 + length) in
  let aes = B.get before state (U32.v State.o_aesok) = 1uy in
  let signing_key = B.as_seq before key in
  TLS.modeled_handshake_has_signer hello aes (B.as_seq before chain) signing_key (B.as_seq before random);
  let Some public = P256.secret_to_public (Spec.lift signing_key) in
  Tls.Credentials.lift_unlift public;
  let exchange = {
    client_hello = hello;
    server_transcript = model.server_transcript;
    server_flight = model.server_wire;
    suite = model.suite;
    server_key = Spec.unlift public;
  } in
  (| model, exchange |)

noextract let exact_record (wire:Spec.bytes) : prop =
  Seq.length wire >= 5 /\ Seq.length wire == 5 + Util.read_be16 wire 3

noextract let server_accepts (connection:session) (model:TLS.handshake_model) : prop =
  server_flight_agrees connection.handshake model /\ exact_record connection.client_finished /\
  TLS.modeled_client_finished model connection.client_finished

private let prefix_open_agrees (suite:U8.t) (secret:TLS.traffic_secret)
    (sequence:Sequence.record_sequence) (pending:Spec.bytes)
    (size:nat{17 <= size /\ size <= 16640 /\ 5 + size <= Seq.length pending /\
      size == Util.read_be16 pending 3})
    (wire:Spec.bytes{wire == Seq.slice pending 0 (5 + size)})
  : Lemma (ensures
      exact_record wire /\ Seq.index wire 0 == Seq.index pending 0 /\
      TLS.open_at_sequence suite secret sequence wire size ==
        TLS.open_at_sequence suite secret sequence pending size) =
  Seq.lemma_len_slice pending 0 (5 + size);
  Seq.lemma_index_slice pending 0 (5 + size) 0;
  Seq.lemma_index_slice pending 0 (5 + size) 3;
  Seq.lemma_index_slice pending 0 (5 + size) 4;
  Seq.slice_slice pending 0 (5 + size) 0 5;
  Seq.slice_slice pending 0 (5 + size) 5 (5 + size)

noextract let project_server_acceptance
    (model:TLS.handshake_model) (exchange:handshake{server_flight_agrees exchange model})
    (pending:Spec.bytes{TLS.modeled_client_finished model pending})
    (consumed:nat{consumed == 5 + Util.read_be16 pending 3})
  : GTot (accepted:session{server_accepts accepted model /\ accepted.handshake == exchange /\
      accepted.client_finished == Seq.slice pending 0 consumed}) =
  let size = Util.read_be16 pending 3 in
  let wire = Seq.slice pending 0 consumed in
  prefix_open_agrees model.suite model.client_handshake Sequence.sequence_zero pending size wire;
  {handshake = exchange; client_finished = wire}

(* The stream buffer can contain more records. Give the security event the
   authenticated first record and its sequence, never the coalesced suffix. *)
noextract let project_client_application
    (model:TLS.handshake_model) (channel:session{server_accepts channel model})
    (sequence:Sequence.record_sequence) (pending payload:Spec.bytes)
    (consumed:nat{TLS.modeled_client_application_at model sequence pending payload /\
      consumed == 5 + Util.read_be16 pending 3})
  : GTot (record:protected_record{record.position.channel == channel /\
      record.position.direction == TLS.ClientToServer /\
      record.position.number == Sequence.sequence_value sequence /\
      record.ciphertext == Seq.slice pending 0 consumed /\ exact_record record.ciphertext /\
      record.content == payload /\
      TLS.modeled_client_application_at model sequence record.ciphertext record.content}) =
  let size = Util.read_be16 pending 3 in
  let wire = Seq.slice pending 0 consumed in
  prefix_open_agrees model.suite model.client_application sequence pending size wire;
  {position = {channel; direction = TLS.ClientToServer; number = Sequence.sequence_value sequence};
   ciphertext = wire; content = payload}

noextract let application_secret (model:TLS.handshake_model) (direction:TLS.application_direction)
    : TLS.traffic_secret =
  match direction with
  | TLS.ClientToServer -> model.client_application
  | TLS.ServerToClient -> model.server_application

noextract let application_decodes_at (suite:TLS.negotiated_suite) (secret:TLS.traffic_secret)
    (sequence:Sequence.record_sequence) (wire payload:Spec.bytes) : prop =
  5 <= Seq.length wire /\ Seq.index wire 0 == 23uy /\
  (let size = Util.read_be16 wire 3 in
   17 <= size /\ size <= 16640 /\ 5 + size <= Seq.length wire /\
   (match TLS.open_at_sequence suite secret sequence wire size with
    | None -> False
    | Some plain -> Conn.inner_type plain (Seq.length payload) 23uy /\
        Seq.slice plain 0 (Seq.length payload) == payload))

let application_payload_unique (suite:TLS.negotiated_suite) (secret:TLS.traffic_secret)
    (sequence:Sequence.record_sequence) (wire left right:Spec.bytes)
  : Lemma
      (requires application_decodes_at suite secret sequence wire left /\
        application_decodes_at suite secret sequence wire right)
      (ensures left == right) =
  let size = Util.read_be16 wire 3 in
  match TLS.open_at_sequence suite secret sequence wire size with
  | None -> assert False
  | Some plain -> Conn.unique_inner_type plain (Seq.length left) (Seq.length right) 23uy 23uy

noextract let project_server_application
    (model:TLS.handshake_model) (channel:session{server_accepts channel model})
    (sequence:Sequence.record_sequence) (plain:Spec.bytes{Seq.length plain <= 16384})
    (wire:Spec.bytes{wire == TLS.modeled_server_application_at model sequence plain})
  : GTot (record:protected_record{
      record.position.channel == channel /\ record.position.direction == TLS.ServerToClient /\
      record.position.number == Sequence.sequence_value sequence /\
      record.ciphertext == wire /\ exact_record record.ciphertext /\ record.content == plain /\
      application_decodes_at model.suite model.server_application sequence wire plain}) =
  let inner = Seq.append plain (Seq.create 1 23uy) in
  TLS.modeled_record_opens_at_sequence model.suite model.server_application sequence inner;
  Seq.lemma_index_app2 plain (Seq.create 1 23uy) (Seq.length plain);
  Tls.Flight.split_serialized inner plain (Seq.create 1 23uy);
  {position = {channel; direction = TLS.ServerToClient; number = Sequence.sequence_value sequence};
   ciphertext = wire; content = plain}

noextract let matching_server_flight (log:run) (at:nat{at < Seq.length log})
    (honest:endpoint -> bool) : prop =
  forall (client:nat) (connection:session).
    (honest (ClientRun client) /\ Seq.index log at == ClientAccepted client connection /\
      signing_key_fresh log at connection.handshake.server_key)
    ==> unique_earlier log at (flight_matches honest connection.handshake)

noextract let owns_send_direction (sender:endpoint) (direction:TLS.application_direction) : prop =
  match sender, direction with
  | ClientRun _, TLS.ClientToServer | ServerRun _, TLS.ServerToClient -> True
  | _ -> False

noextract let established (owner:endpoint) (channel:session) (entry:event) : prop =
  match owner, entry with
  | ClientRun id, ClientAccepted client cm -> id == client /\ cm == channel
  | ServerRun id, ServerEstablished server cm -> id == server /\ cm == channel
  | _ -> False

noextract let session_secrets_fresh (log:run) (at:nat{at <= Seq.length log})
    (owner:endpoint) : prop =
  ~ (earlier log at (fun entry -> entry == SessionSecretsRevealed owner))

noextract let fresh_honest_pair (log:run) (at:nat{at <= Seq.length log})
    (honest:endpoint -> bool) (channel:session) (client server:nat) : prop =
  honest (ClientRun client) /\ honest (ServerRun server) /\
  session_secrets_fresh log at (ClientRun client) /\ session_secrets_fresh log at (ServerRun server) /\
  (exists (accept:nat{accept < at}).
    Seq.index log accept == ClientAccepted client channel /\
    signing_key_fresh log accept channel.handshake.server_key) /\
  (exists (accept:nat{accept < at}).
    Seq.index log accept == ServerEstablished server channel /\
    signing_key_fresh log accept channel.handshake.server_key)

noextract let record_origin (log:run) (at:nat{at <= Seq.length log})
    (record:protected_record) (entry:event) : prop =
  match entry with
  | ApplicationSent sender sent ->
      sent == record /\ owns_send_direction sender record.position.direction /\
      earlier log at (established sender record.position.channel)
  | _ -> False

noextract let delivers_at (receiver:endpoint) (slot:record_position) (entry:event) : prop =
  match entry with
  | ApplicationDelivered owner record -> receiver == owner /\ slot == record.position
  | _ -> False

(* The integrity experiment selects an honest, fresh pair independently of the
   network schedule. Each delivery must originate once, at a strictly earlier
   transport send, and have a previously unused position at this receiver. *)
noextract let authentic_delivery (log:run) (at:nat{at <= Seq.length log})
    (receiver peer:endpoint) (record:protected_record) : prop =
  let slot = record.position in
  ~ (owns_send_direction receiver slot.direction) /\
  earlier log at (established receiver slot.channel) /\
  (exists (sent:nat{sent < at}).
    Seq.index log sent == ApplicationSent peer record /\
    record_origin log sent record (Seq.index log sent) /\
    (forall (other:nat{other < at}).
      record_origin log other record (Seq.index log other) ==> other == sent)) /\
  ~ (earlier log at (delivers_at receiver slot))

noextract let application_integrity (log:run) (at:nat{at < Seq.length log})
    (honest:endpoint -> bool) : prop =
  forall (client server:nat) (record:protected_record).
    fresh_honest_pair log at honest record.position.channel client server ==>
    (match record.position.direction with
     | TLS.ClientToServer ->
         Seq.index log at == ApplicationDelivered (ServerRun server) record ==>
         authentic_delivery log at (ServerRun server) (ClientRun client) record
     | TLS.ServerToClient ->
         Seq.index log at == ApplicationDelivered (ClientRun client) record ==>
         authentic_delivery log at (ClientRun client) (ServerRun server) record)

noextract let sends_at (slot:record_position) (entry:event) : prop =
  match entry with
  | ApplicationSent _ record -> record.position == slot
  | _ -> False

noextract let single_send_at (log:run) (at:nat{at <= Seq.length log})
    (slot:record_position) : prop =
  forall (left:nat{left < at}) (right:nat{right < at}).
    sends_at slot (Seq.index log left) /\ sends_at slot (Seq.index log right) ==> left == right

(* The integrity game must supply the matching prior send under this key and
   nonce. The peer and receiver histories supply slot uniqueness and
   acceptance under the same key. The wire record itself fixes the payload. *)
let certify_application_delivery (model:TLS.handshake_model) (sequence:Sequence.record_sequence)
    (log:run) (at:nat{at <= Seq.length log}) (sent_at:nat{sent_at < at})
    (sender receiver:endpoint) (sent received:protected_record)
  : Lemma
      (requires
        owns_send_direction sender received.position.direction /\
        ~ (owns_send_direction receiver received.position.direction) /\
        server_accepts received.position.channel model /\
        received.position.number == Sequence.sequence_value sequence /\
        sent.position == received.position /\ sent.ciphertext == received.ciphertext /\
        Seq.index log sent_at == ApplicationSent sender sent /\
        earlier log sent_at (established sender received.position.channel) /\
        earlier log at (established receiver received.position.channel) /\
        single_send_at log at received.position /\
        ~ (earlier log at (delivers_at receiver received.position)) /\
        (let secret = application_secret model received.position.direction in
         application_decodes_at model.suite secret sequence sent.ciphertext sent.content /\
         application_decodes_at model.suite secret sequence received.ciphertext received.content))
      (ensures authentic_delivery log at receiver sender received) =
  let secret = application_secret model received.position.direction in
  application_payload_unique model.suite secret sequence received.ciphertext sent.content received.content;
  assert (sent == received);
  let original (i:nat{i < at}) =
    Seq.index log i == ApplicationSent sender received /\
    record_origin log i received (Seq.index log i) /\
    (forall (other:nat{other < at}).
      record_origin log other received (Seq.index log other) ==> other == i) in
  let only_this_sender (other:nat{other < at})
    : Lemma (record_origin log other received (Seq.index log other) ==> other == sent_at) =
    match Seq.index log other with
    | ApplicationSent _ n ->
        let same_slot () : Lemma (requires n == received) (ensures other == sent_at) =
          assert (sends_at received.position (Seq.index log other));
          assert (sends_at received.position (Seq.index log sent_at)) in
        FStar.Classical.move_requires same_slot ()
    | _ -> () in
  FStar.Classical.forall_intro only_this_sender;
  FStar.Classical.exists_intro original sent_at

(* Internal protocol events carry plaintext for correspondence proofs.
   The network observation contains only the actual wire transfers and close
   notifications. Any timing or routing side information requires a separate
   leakage parameter in the confidentiality experiment. *)
private noextract let rec project_wire (events:list event) : list wire_observation =
  match events with
  | [] -> []
  | Wire observation :: rest -> observation :: project_wire rest
  | _ :: rest -> project_wire rest

noextract let public_view (log:run) : list wire_observation =
  project_wire (Seq.seq_to_list log)
