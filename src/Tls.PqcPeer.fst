module Tls.PqcPeer

open FStar.HyperStack.ST
open Tls.Util
open Tls.State
module B = LowStar.Buffer
module HS = FStar.HyperStack
module S = FStar.Seq
module U8 = FStar.UInt8
module U32 = FStar.UInt32
module Conn = Tls.Conn
module Crypto = Tls.Crypto
module Hello = Tls.Hello
module Hybrid = Tls.PqcHybrid
module Kdf = Tls.Kdf
module Kem = Rust.MlKem768
module Peer = Tls.PeerFinished
module Pqc = Tls.PqcServer
module Seq = Tls.Sequence
module Server = Tls.Server
module Spec = Tls.Spec
module Trace = Tls.Trace
module Wire = Tls.PqcPeerWire
module X25519 = Tls.X25519Group

#set-options "--fuel 1 --ifuel 1 --z3rlimit 500 --split_queries always"

noextract type client_hello = bytes:Spec.bytes{4 <= S.length bytes /\ S.length bytes <= 4100}
noextract type transcript = bytes:Spec.bytes{S.length bytes <= 20480}
noextract type certificate_chain = bytes:Spec.bytes{S.length bytes <= 12000}
noextract type encapsulation_key = key:Hybrid.bytes 1184{Kem.valid_key key}
noextract type decapsulation = Hybrid.bytes 1088 -> GTot (Hybrid.bytes 32)

(* Agreement is a premise on an honest client's ML-KEM key pair. The client
   function takes only a ciphertext. Server entropy appears in the agreement
   statement so it can quantify over all honestly generated encapsulations. *)
noextract let kem_agreement (key:encapsulation_key) (decapsulate:decapsulation) : prop =
  forall (coins:Hybrid.bytes 32).
    let ciphertext, secret = Kem.encapsulation key coins in
    decapsulate ciphertext == secret

private noextract let peer_shared_secret (scalar:Hybrid.bytes 32) (decapsulate:decapsulation)
    (share:Hybrid.bytes 1120) : GTot (Hybrid.bytes 64) =
  Hybrid.combined_secret (decapsulate (S.slice share 0 1088))
    (Spec.x25519_shared scalar (S.slice share 1088 1120))

private let honest_exchange (scalar:Hybrid.bytes 32) (kem_key:encapsulation_key)
    (decapsulate:decapsulation) (random:Hybrid.bytes 128) (m:Pqc.flight_material)
  : Lemma
      (requires kem_agreement kem_key decapsulate /\
        m.client_share == Hybrid.client_share kem_key (Spec.x25519_public scalar) /\
        Pqc.hybrid_exchange m.client_share random m.server_share m.shared_secret)
      (ensures peer_shared_secret scalar decapsulate m.server_share == m.shared_secret) =
  let client_public = Spec.x25519_public scalar in
  let server_scalar = Server.ephemeral_scalar (S.slice random 0 96) in
  let server_public = Spec.x25519_public server_scalar in
  let coins = S.slice random 96 128 in
  let ciphertext, mlkem = Kem.encapsulation kem_key coins in
  Hybrid.client_share_components kem_key client_public;
  assert (m.server_share == Hybrid.server_share ciphertext server_public);
  Hybrid.server_share_components ciphertext server_public;
  assert (decapsulate ciphertext == mlkem);
  X25519.shared_secrets_agree scalar server_scalar

private noextract let make_model (suite:Trace.negotiated_suite) (client:client_hello)
    (hello:Spec.bytes{S.length hello <= 1210}) (messages:transcript) (wire:Spec.bytes)
    (shared:Hybrid.bytes 64) : Trace.handshake_model =
  let handshake = Spec.handshake_secret shared in
  let master = Spec.master_secret handshake in
  let hello_hash = Spec.sha256 (S.append client hello) in
  let transcript_hash = Spec.sha256 messages in
  {
    Trace.suite = suite;
    Trace.server_wire = wire;
    Trace.server_transcript = messages;
    Trace.client_handshake = Spec.derive_secret handshake (Spec.lit_bytes "c hs traffic") hello_hash;
    Trace.client_application = Spec.derive_secret master (Spec.lit_bytes "c ap traffic") transcript_hash;
    Trace.server_application = Spec.derive_secret master (Spec.lit_bytes "s ap traffic") transcript_hash;
  }

private noextract let server_model_from_state (after:state_bytes) (messages:transcript) (wire:Spec.bytes)
  : GTot (option Trace.handshake_model) =
  let suite = S.index after (U32.v o_suite) in
  if suite = 1uy || suite = 3uy then
    Some {
      Trace.suite = suite;
      Trace.server_wire = wire;
      Trace.server_transcript = messages;
      Trace.client_handshake = S.slice after 8 40;
      Trace.client_application = S.slice after 248 280;
      Trace.server_application = Spec.derive_secret (S.slice after 72 104) (Spec.lit_bytes "s ap traffic")
        (Spec.sha256 messages);
    }
  else None

private noextract let server_handshake_secret (shared:Hybrid.bytes 64) (incoming:transcript) : Hybrid.bytes 32 =
  Spec.derive_secret (Spec.handshake_secret shared) (Spec.lit_bytes "s hs traffic") (Spec.sha256 incoming)

noextract let open_server_transcript (suite:Trace.negotiated_suite) (client:client_hello)
    (hello:Spec.bytes{S.length hello <= 1210}) (shared:Hybrid.bytes 64) (record:Spec.bytes)
  : GTot (result:option transcript{
      match result with
      | None -> True
      | Some messages -> Peer.server_finished_matches
          (server_handshake_secret shared (S.append client hello)) messages (S.length client + S.length hello)}) =
  if S.length record < 5 then None
  else
    let size = read_be16 record 3 in
    if S.index record 0 <> 23uy || size < 17 || size > 16640 || 5 + size <> S.length record then None
    else
      let incoming = S.append client hello in
      let secret = server_handshake_secret shared incoming in
      match Trace.open_at_sequence suite secret Seq.sequence_zero record size with
      | None -> None
      | Some inner ->
          let last = S.length inner - 1 in
          if S.index inner last <> 22uy || S.length incoming + last > 20480 then None
          else begin
            let messages = S.append incoming (S.slice inner 0 last) in
            Peer.check_server_finished_exact secret messages (S.length incoming);
            if Peer.check_server_finished secret messages (S.length incoming) then Some messages else None
          end

private let opens_flight_record (keyed after:state_bytes) (suite:Trace.negotiated_suite)
    (client:client_hello) (hello:Spec.bytes{S.length hello <= 1210}) (shared:Hybrid.bytes 64)
    (messages:transcript) (alpn:bool) (chain:certificate_chain) (key:Hybrid.bytes 32)
    (random:Hybrid.bytes 96) (plain:Spec.bytes{S.length plain <= 12300}) (record:Spec.bytes)
  : Lemma
      (requires S.index keyed (U32.v o_suite) == suite /\
        Kdf.handshake_schedule keyed shared (S.append client hello) /\
        Server.flight_result keyed after (S.append client hello) messages alpn chain key random plain record)
      (ensures open_server_transcript suite client hello shared record == Some messages) =
  let incoming = S.append client hello in
  let secret = server_handshake_secret shared incoming in
  let inner = S.append plain (S.create 1 22uy) in
  reveal_opaque (`%Kdf.handshake_schedule) (Kdf.handshake_schedule keyed shared incoming);
  if suite = 1uy then S.slice_slice keyed 188 220 0 16;
  assert (Spec.record_key suite (S.slice keyed 188 220) == Trace.epoch_key suite secret);
  Trace.modeled_record_opens_at_sequence suite secret Seq.sequence_zero inner;
  Tls.Flight.split_serialized inner plain (S.create 1 22uy);
  S.lemma_index_app2 plain (S.create 1 22uy) (S.length plain);
  reveal_opaque (`%Spec.matches_server_flight) (Spec.matches_server_flight incoming secret alpn chain key random plain);
  match Spec.flight_signature incoming alpn chain key random with
  | None -> assert False
  | Some signature -> Peer.verifies_emitted_finished incoming secret alpn chain signature

private let state_matches_model (after:state_bytes) (suite:Trace.negotiated_suite)
    (client:client_hello) (hello:Spec.bytes{S.length hello <= 1210}) (messages:transcript)
    (wire:Spec.bytes) (encrypted:Spec.bytes) (alpn:bool) (chain:certificate_chain)
    (key:Hybrid.bytes 32) (random:Hybrid.bytes 96) (shared:Hybrid.bytes 64) (keyed:state_bytes)
  : Lemma
      (requires S.index keyed (U32.v o_suite) == suite /\
        Kdf.handshake_schedule keyed shared (S.append client hello) /\
        Server.completed_flight keyed after (S.append client hello) messages alpn chain key random encrypted)
      (ensures (let model = make_model suite client hello messages wire shared in
        Trace.waiting_for_finished after model /\ server_model_from_state after messages wire == Some model /\
        open_server_transcript suite client hello shared encrypted == Some messages /\
        Some? (Spec.P256.secret_to_public (Spec.lift key)))) =
  let both = S.append client hello in
  let model = make_model suite client hello messages wire shared in
  let goal = Trace.waiting_for_finished after model /\ server_model_from_state after messages wire == Some model /\
    open_server_transcript suite client hello shared encrypted == Some messages /\
    Some? (Spec.P256.secret_to_public (Spec.lift key)) in
  reveal_opaque (`%Kdf.handshake_schedule) (Kdf.handshake_schedule keyed shared both);
  reveal_opaque (`%Server.completed_flight) (Server.completed_flight keyed after both messages alpn chain key random encrypted);
  FStar.Classical.exists_elim goal
    #(plain:Spec.bytes{S.length plain <= 12300})
    #(fun p -> Server.flight_result keyed after both messages alpn chain key random p encrypted) ()
    (fun plain ->
      opens_flight_record keyed after suite client hello shared messages alpn chain key random plain encrypted;
      reveal_opaque (`%Spec.matches_server_flight)
        (Spec.matches_server_flight both (S.slice keyed 40 72) alpn chain key random plain);
      Trace.signed_flight_has_signer both alpn chain key random;
      let key_len = if suite = 1uy then 16 else 32 in
      S.slice_slice keyed 8 104 0 32;
      S.slice_slice after 8 104 0 32;
      S.slice_slice keyed 8 104 64 96;
      S.slice_slice after 8 104 64 96;
      S.slice_slice keyed 136 188 0 key_len;
      S.slice_slice after 136 188 0 key_len;
      S.slice_slice keyed 136 188 32 44;
      S.slice_slice after 136 188 32 44;
      S.slice_slice keyed 136 188 44 52;
      S.slice_slice after 136 188 44 52)

(* A completed native flight supplies the server's epoch even without a
   peer model. The state and transcript equal the hybrid key schedule. *)
noextract let completed_server_model (after:state_bytes) (aes:bool) (client:client_hello)
    (random:Hybrid.bytes 128) (chain:certificate_chain) (key:Hybrid.bytes 32)
    (messages:transcript) (wire:Spec.bytes{
      Pqc.completed_hybrid_flight after aes client random chain key messages wire})
  : GTot (model:Trace.handshake_model{
      Trace.waiting_for_finished after model /\ model.Trace.server_wire == wire /\
      model.Trace.server_transcript == messages /\ (model.Trace.suite == 1uy ==> aes) /\
      Some? (Spec.P256.secret_to_public (Spec.lift key))}) =
  let matching (model:Trace.handshake_model) : prop =
    server_model_from_state after messages wire == Some model /\ Trace.waiting_for_finished after model /\
    (model.Trace.suite == 1uy ==> aes) /\ Some? (Spec.P256.secret_to_public (Spec.lift key)) in
  let goal = exists (model:Trace.handshake_model). matching model in
  reveal_opaque (`%Pqc.completed_hybrid_flight)
    (Pqc.completed_hybrid_flight after aes client random chain key messages wire);
  FStar.Classical.exists_elim goal #Pqc.flight_material
    #(fun m -> exists (alpn:bool). Pqc.flight_matches after aes alpn client random chain key messages wire m) ()
    (fun m -> FStar.Classical.exists_elim goal #bool
      #(fun alpn -> Pqc.flight_matches after aes alpn client random chain key messages wire m) ()
      (fun alpn ->
        let suite = S.index m.keyed (U32.v o_suite) in
        let body = S.slice client 4 (S.length client) in
        Hello.select_enabled_suite body aes;
        assert (suite == 1uy \/ suite == 3uy);
        let hello = Spec.server_hello_for_group (S.slice random 0 32) m.session_id (4864 + U8.v suite) 4588 m.server_share in
        let prefix = Spec.server_hello_records hello (S.length m.session_id > 0) in
        let encrypted = S.slice wire (S.length prefix) (S.length wire) in
        state_matches_model after suite client hello messages wire encrypted alpn chain key
          (S.slice random 0 96) m.shared_secret m.keyed;
        FStar.Classical.exists_intro matching (make_model suite client hello messages wire m.shared_secret)));
  let Some model = server_model_from_state after messages wire in
  model

(* The peer's key schedule reads the wire ServerHello and the transcript it
   opens and checks using the resulting server handshake traffic secret. *)
noextract let derive_peer_model (scalar:Hybrid.bytes 32) (decapsulate:decapsulation)
    (suite:Trace.negotiated_suite) (client:client_hello) (wire:Spec.bytes)
  : GTot (option Trace.handshake_model) =
  match Wire.read_emitted_hello wire with
  | None -> None
  | Some server ->
      let shared = peer_shared_secret scalar decapsulate server.Wire.share in
      let encrypted = S.slice wire server.Wire.protected_at (S.length wire) in
      match open_server_transcript suite client server.Wire.hello shared encrypted with
      | None -> None
      | Some messages -> Some (make_model suite client server.Wire.hello messages wire shared)

noextract let offered_client_share (client:client_hello) (share:Hybrid.bytes 1216) : prop =
  let body = S.slice client 4 (S.length client) in
  let at = (Hello.client_extensions body).Hello.hybrid_share in
  at + 1216 <= S.length body /\ S.slice body at (at + 1216) == share

private noextract let verified_peer_model (after:state_bytes) (client:client_hello)
    (messages:transcript) (wire:Spec.bytes) (scalar:Hybrid.bytes 32) (decapsulate:decapsulation)
    (model:Trace.handshake_model) : prop =
  derive_peer_model scalar decapsulate model.Trace.suite client wire == Some model /\
  model.Trace.server_transcript == messages /\ Trace.waiting_for_finished after model

private let honest_flight_matches_model (after:state_bytes) (aes alpn:bool) (client:client_hello)
    (random:Hybrid.bytes 128) (chain:certificate_chain) (key:Hybrid.bytes 32)
    (messages:transcript) (wire:Spec.bytes) (m:Pqc.flight_material)
    (scalar:Hybrid.bytes 32) (kem_key:encapsulation_key) (decapsulate:decapsulation)
  : Lemma
      (requires Pqc.flight_matches after aes alpn client random chain key messages wire m /\
        offered_client_share client (Hybrid.client_share kem_key (Spec.x25519_public scalar)) /\
        kem_agreement kem_key decapsulate)
      (ensures exists (model:Trace.handshake_model).
        verified_peer_model after client messages wire scalar decapsulate model) =
  let suite = S.index m.keyed (U32.v o_suite) in
  let body = S.slice client 4 (S.length client) in
  assert (U8.v suite == Tls.Hello.client_suite body aes /\ U8.v suite <> 0);
  assert (suite == 1uy \/ suite == 3uy);
  let hello = Spec.server_hello_for_group (S.slice random 0 32) m.session_id (4864 + U8.v suite) 4588 m.server_share in
  let prefix = Spec.server_hello_records hello (S.length m.session_id > 0) in
  let encrypted = S.slice wire (S.length prefix) (S.length wire) in
  assert (m.client_share == Hybrid.client_share kem_key (Spec.x25519_public scalar));
  honest_exchange scalar kem_key decapsulate random m;
  state_matches_model after suite client hello messages wire encrypted alpn chain key
    (S.slice random 0 96) m.shared_secret m.keyed;
  S.lemma_split wire (S.length prefix);
  assert (wire == S.append prefix encrypted);
  Wire.reads_emitted_server_hello (S.slice random 0 32) m.session_id (4864 + U8.v suite) m.server_share encrypted;
  let model = make_model suite client hello messages wire m.shared_secret in
  assert (derive_peer_model scalar decapsulate suite client wire == Some model);
  FStar.Classical.exists_intro
    (verified_peer_model after client messages wire scalar decapsulate) model

let honest_completed_flight (after:state_bytes) (aes:bool) (client:client_hello)
    (random:Hybrid.bytes 128) (chain:certificate_chain) (key:Hybrid.bytes 32) (messages:transcript)
    (wire:Spec.bytes) (scalar:Hybrid.bytes 32) (kem_key:encapsulation_key) (decapsulate:decapsulation)
  : Lemma
      (requires Pqc.completed_hybrid_flight after aes client random chain key messages wire /\
        offered_client_share client (Hybrid.client_share kem_key (Spec.x25519_public scalar)) /\
        kem_agreement kem_key decapsulate)
      (ensures exists (model:Trace.handshake_model).
        derive_peer_model scalar decapsulate model.Trace.suite client wire == Some model /\
        model.Trace.server_transcript == messages /\ Trace.waiting_for_finished after model) =
  let goal = exists (model:Trace.handshake_model).
    verified_peer_model after client messages wire scalar decapsulate model in
  reveal_opaque (`%Pqc.completed_hybrid_flight)
    (Pqc.completed_hybrid_flight after aes client random chain key messages wire);
  FStar.Classical.exists_elim goal #Pqc.flight_material
    #(fun m -> exists (alpn:bool). Pqc.flight_matches after aes alpn client random chain key messages wire m) ()
    (fun m -> FStar.Classical.exists_elim goal #bool
      #(fun alpn -> Pqc.flight_matches after aes alpn client random chain key messages wire m) ()
      (fun alpn -> honest_flight_matches_model after aes alpn client random chain key messages wire m scalar kem_key decapsulate))

private let ready_to_finish (h:HS.mem) (st:stb) (model:Trace.handshake_model)
  : Lemma
      (requires Trace.waiting_for_finished (B.as_seq h st) model /\ Crypto.record_backend_available model.Trace.suite)
      (ensures
        (let wire = Trace.peer_finished_wire model.Trace.suite model.Trace.client_handshake model.Trace.server_transcript in
         S.index wire 0 == 23uy /\ read_be16 wire 3 == 53 /\ Conn.client_finished_ready h st wire 53)) =
  let wire = Trace.peer_finished_wire model.Trace.suite model.Trace.client_handshake model.Trace.server_transcript in
  Trace.generated_client_finished model;
  assert (read_be16 wire 3 == 53);
  Trace.ready_for_modeled_finished h st model wire

(* The shared receive routine authenticates the client's exact record and
   installs the two application epochs from the peer's derived secrets. *)
private noextract let receive_peer_finished (st:stb) (input:ibuf{B.length input == 58})
    (out:ibuf{B.length out == 20480}) (res:Conn.resb) (model:Trace.handshake_model)
  : Stack unit
    (requires fun h -> B.live h st /\ B.live h input /\ B.live h out /\ B.live h res /\
       B.disjoint st input /\ B.disjoint st out /\ B.disjoint st res /\
       B.disjoint input out /\ B.disjoint input res /\ B.disjoint out res /\
       Trace.waiting_for_finished (B.as_seq h st) model /\ Crypto.record_backend_available model.Trace.suite /\
       B.as_seq h input == Trace.peer_finished_wire model.Trace.suite model.Trace.client_handshake model.Trace.server_transcript)
    (ensures fun before _ after ->
      B.modifies (B.loc_union (B.loc_buffer st) (B.loc_union (B.loc_buffer out) (B.loc_buffer res))) before after /\
      Conn.client_finished_result (B.as_seq before st) (B.as_seq after st) (B.as_seq after res) 58 /\
      Trace.application_epochs (B.as_seq after st) model Seq.sequence_zero Seq.sequence_zero) =
  let before = get () in
  ready_to_finish before st model;
  Conn.phase1 st input 23uy 53ul out res;
  let after = get () in
  Trace.accepted_finished_matches_model before after st model (B.as_seq before input) res;
  Trace.initial_application_epochs (B.as_seq after st) model

private let waiting_for_honest_peer (state:state_bytes) (aes:bool) (client:client_hello)
    (random:Hybrid.bytes 128) (chain:certificate_chain) (key:Hybrid.bytes 32) (messages:transcript)
    (wire:Spec.bytes) (scalar:Hybrid.bytes 32) (kem_key:encapsulation_key) (decapsulate:decapsulation)
    (model:Trace.handshake_model)
  : Lemma
      (requires Pqc.completed_hybrid_flight state aes client random chain key messages wire /\
        offered_client_share client (Hybrid.client_share kem_key (Spec.x25519_public scalar)) /\
        kem_agreement kem_key decapsulate /\ S.index state (U32.v o_suite) == model.Trace.suite /\
        derive_peer_model scalar decapsulate model.Trace.suite client wire == Some model)
      (ensures Trace.waiting_for_finished state model /\ model.Trace.server_transcript == messages) =
  let goal = Trace.waiting_for_finished state model /\ model.Trace.server_transcript == messages in
  honest_completed_flight state aes client random chain key messages wire scalar kem_key decapsulate;
  FStar.Classical.exists_elim goal #Trace.handshake_model
    #(verified_peer_model state client messages wire scalar decapsulate) ()
    (fun witness -> assert (witness.Trace.suite == model.Trace.suite); assert (witness == model))

(* Compose the successful native hybrid flight with the ordinary Finished
   receive path. The result describes the actual state and result buffers. *)
noextract let receive_hybrid_finished (st:stb) (input:ibuf{B.length input == 58})
    (out:ibuf{B.length out == 20480}) (res:Conn.resb) (aes:bool) (client:client_hello)
    (random:Hybrid.bytes 128) (chain:certificate_chain) (key:Hybrid.bytes 32) (messages:transcript)
    (wire:Spec.bytes) (scalar:Hybrid.bytes 32) (kem_key:encapsulation_key) (decapsulate:decapsulation)
    (model:Trace.handshake_model)
  : Stack unit
    (requires fun h -> B.live h st /\ B.live h input /\ B.live h out /\ B.live h res /\
      B.disjoint st input /\ B.disjoint st out /\ B.disjoint st res /\
      B.disjoint input out /\ B.disjoint input res /\ B.disjoint out res /\
      Pqc.completed_hybrid_flight (B.as_seq h st) aes client random chain key messages wire /\
      offered_client_share client (Hybrid.client_share kem_key (Spec.x25519_public scalar)) /\
      kem_agreement kem_key decapsulate /\ S.index (B.as_seq h st) (U32.v o_suite) == model.Trace.suite /\
      derive_peer_model scalar decapsulate model.Trace.suite client wire == Some model /\
      Crypto.record_backend_available model.Trace.suite /\
      B.as_seq h input == Trace.peer_finished_wire model.Trace.suite model.Trace.client_handshake model.Trace.server_transcript)
    (ensures fun before _ after ->
      B.modifies (B.loc_union (B.loc_buffer st) (B.loc_union (B.loc_buffer out) (B.loc_buffer res))) before after /\
      model.Trace.server_transcript == messages /\
      Conn.client_finished_result (B.as_seq before st) (B.as_seq after st) (B.as_seq after res) 58 /\
      Trace.application_epochs (B.as_seq after st) model Seq.sequence_zero Seq.sequence_zero) =
  let before = get () in
  waiting_for_honest_peer (B.as_seq before st) aes client random chain key messages wire scalar kem_key decapsulate model;
  receive_peer_finished st input out res model
