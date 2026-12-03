module Tls.Trace

(* A proof-only handshake and initial application-data trace through the
   public F* entry points. It inherits the framing and crypto bindings
   listed in docs/PROOFS.md. The selected backend must be available.

   Credentials are a caller-supplied CertificateEntry vector and a P-256
   signing key. Progress requires a successful modeled signature, with
   the ephemeral scalar and signing nonce taken from the supplied randomness.
   Credential validation, key custody, and the source of entropy are outside
   the core contract.

   The peer premise is a complete record that opens under the client
   handshake key and authenticates the exact modeled transcript. The trace
   models this byte-level condition and derives honest peer key agreement
   from the pinned X25519 specification. Socket transport is outside the trace. *)
open FStar.HyperStack.ST
module B = LowStar.Buffer
module HS = FStar.HyperStack
module U32 = FStar.UInt32
module U8 = FStar.UInt8
module S = FStar.Seq
module Spec = Tls.Spec
module H = Tls.Hello
module P256 = Spec.P256
open Tls.Util
open Tls.Crypto
open Tls.State
open Tls.Kdf
open Tls.Server
open Tls.Conn
open Tls.Sequence

#set-options "--z3rlimit 300 --fuel 1 --ifuel 1"

type traffic_secret = secret:Spec.bytes{S.length secret = 32}
type negotiated_suite = suite:U8.t{suite == 1uy \/ suite == 3uy}

type handshake_model = {
  suite: negotiated_suite;
  server_wire: Spec.bytes;
  server_transcript: (messages:Spec.bytes{S.length messages <= 20480});
  client_handshake: traffic_secret;
  client_application: traffic_secret;
  server_application: traffic_secret;
}

noextract let epoch_key (suite:U8.t) (secret:traffic_secret)
    : key:Spec.bytes{S.length key = Spec.record_key_len (Spec.record_alg_for suite)} =
  Spec.traffic_key secret (Spec.record_key_len (Spec.record_alg_for suite))

(* The concrete key slot is 32 bytes. AES-GCM consumes just the 16-byte
   prefix, derived with a 16-byte TLS HKDF label. *)
private let installed_epoch_key (state:state_bytes) (ko vo so:nat) (suite:U8.t) (secret:traffic_secret)
  : Lemma
      (requires ko + 32 <= 512 /\ vo + 12 <= 512 /\ so + 8 <= 512 /\
        keys_installed state ko vo so suite secret)
      (ensures Spec.record_key suite (S.slice state ko (ko + 32)) == epoch_key suite secret) =
  if suite = 1uy then S.slice_slice state ko (ko + 32) 0 16

private let bound_server_flight (hello:Spec.bytes{S.length hello <= 20480}) (secret:traffic_secret)
    (alpn:bool) (chain:Spec.bytes{S.length chain <= 12000})
    (signature:Spec.bytes{0 < S.length signature /\ S.length signature <= 74})
  : Lemma (S.length (Spec.server_flight hello secret alpn chain signature) <= 12147) =
  reveal_opaque (`%Spec.server_flight) (Spec.server_flight hello secret alpn chain signature)

private let model_flight (client:Spec.bytes{S.length client <= 4100}) (rnd:Spec.bytes{S.length rnd = 96})
    (alpn:bool) (chain:Spec.bytes{S.length chain <= 12000}) (key:traffic_secret)
    (m:hello_material) (suite:negotiated_suite)
  : GTot (result:option handshake_model{match result with | Some model -> model.suite == suite | None -> True}) =
  let server = Spec.server_hello (S.slice rnd 0 32) m.session_id m.cipher_suite m.public_share in
  let hello = S.append client server in
  let hs = Spec.handshake_secret m.shared_secret in
  let th = Spec.sha256 hello in
  let chs = Spec.derive_secret hs (Spec.lit_bytes "c hs traffic") th in
  let shs = Spec.derive_secret hs (Spec.lit_bytes "s hs traffic") th in
  match Spec.flight_signature hello alpn chain key rnd with
  | None -> None
  | Some signature ->
      bound_server_flight hello shs alpn chain signature;
      let plain = Spec.server_flight hello shs alpn chain signature in
      let transcript = S.append hello plain in
      let ms = Spec.master_secret hs in
      let header = Spec.record_header (S.length plain + 17) in
      let encrypted =
        Spec.record_encrypt (Spec.record_alg_for suite) (epoch_key suite shs)
          (Spec.record_nonce (Spec.traffic_iv shs) (S.create 8 0uy)) header
          (S.append plain (S.create 1 22uy)) in
      Some {
        suite;
        server_wire = S.append (Spec.server_hello_records server (S.length m.session_id > 0))
          (S.append header encrypted);
        server_transcript = transcript;
        client_handshake = chs;
        client_application = Spec.derive_secret ms (Spec.lit_bytes "c ap traffic") (Spec.sha256 transcript);
        server_application = Spec.derive_secret ms (Spec.lit_bytes "s ap traffic") (Spec.sha256 transcript);
      }

noextract let modeled_handshake (client:Spec.bytes{4 <= S.length client /\ S.length client <= 4100})
    (aes:bool) (chain:Spec.bytes{S.length chain <= 12000}) (key:traffic_secret)
    (rnd:Spec.bytes{S.length rnd = 96})
  : GTot (result:option handshake_model{
      match result with
      | Some model -> U8.v model.suite == H.client_suite (S.slice client 4 (S.length client)) aes
      | None -> True}) =
  let body = S.slice client 4 (S.length client) in
  let suite = H.client_suite body aes in
  if S.length body < 35 || suite = 0 then None
  else
    let sid_len = U8.v (S.index body 34) in
    if sid_len > 32 || S.length body < 35 + sid_len then None
    else match selected_peer_share body with
    | None -> None
    | Some peer ->
        let scalar = ephemeral_scalar rnd in
        let material = {
          session_id = S.slice body 35 (35 + sid_len);
          cipher_suite = 4864 + suite;
          public_share = Spec.x25519_public scalar;
          shared_secret = Spec.x25519_shared scalar peer;
        } in
        model_flight client rnd (H.client_extensions body).http11 chain key material (U8.uint_to_t suite)

#push-options "--fuel 4 --split_queries always --z3rlimit 350"
private let signed_flight_has_signer (hello:Spec.bytes{S.length hello <= 20480})
    (alpn:bool) (chain:Spec.bytes{S.length chain <= 12000}) (key:traffic_secret)
    (rnd:Spec.bytes{S.length rnd = 96})
  : Lemma (requires Some? (Spec.flight_signature hello alpn chain key rnd))
          (ensures Some? (P256.secret_to_public (Spec.lift key))) =
  let transcript = S.append hello (S.append (Spec.encrypted_extensions alpn) (Spec.certificate_message chain)) in
  let message = Spec.server_cv_input (Spec.sha256 transcript) in
  let nonce = Spec.certificate_signing_nonce rnd in
  reveal_opaque (`%Spec.p256_sign_sha256) (Spec.p256_sign_sha256 message key nonce)

private let model_flight_has_signer (client:Spec.bytes{S.length client <= 4100})
    (rnd:Spec.bytes{S.length rnd = 96}) (alpn:bool) (chain:Spec.bytes{S.length chain <= 12000})
    (key:traffic_secret) (material:hello_material) (suite:negotiated_suite)
  : Lemma (requires Some? (model_flight client rnd alpn chain key material suite))
          (ensures Some? (P256.secret_to_public (Spec.lift key))) =
  let server = Spec.server_hello (S.slice rnd 0 32) material.session_id material.cipher_suite material.public_share in
  signed_flight_has_signer (S.append client server) alpn chain key rnd

let modeled_handshake_has_signer (client:Spec.bytes{4 <= S.length client /\ S.length client <= 4100})
    (aes:bool) (chain:Spec.bytes{S.length chain <= 12000}) (key:traffic_secret)
    (rnd:Spec.bytes{S.length rnd = 96})
  : Lemma (requires Some? (modeled_handshake client aes chain key rnd))
          (ensures Some? (P256.secret_to_public (Spec.lift key))) =
  let body = S.slice client 4 (S.length client) in
  let suite = H.client_suite body aes in
  if S.length body < 35 || suite = 0 then ()
  else
    let sid_len = U8.v (S.index body 34) in
    if sid_len > 32 || S.length body < 35 + sid_len then ()
    else match selected_peer_share body with
    | None -> ()
    | Some peer ->
        let scalar = ephemeral_scalar rnd in
        let material = {
          session_id = S.slice body 35 (35 + sid_len);
          cipher_suite = 4864 + suite;
          public_share = Spec.x25519_public scalar;
          shared_secret = Spec.x25519_shared scalar peer;
        } in
        model_flight_has_signer client rnd (H.client_extensions body).http11 chain key material (U8.uint_to_t suite)
#pop-options

(* The credential flag needs only to imply AES availability. With the
   flag unset, the negotiated suite always has a backend. *)
let modeled_handshake_uses_configured_backend (client:Spec.bytes{4 <= S.length client /\ S.length client <= 4100})
    (aes:bool) (chain:Spec.bytes{S.length chain <= 12000}) (key:traffic_secret)
    (rnd:Spec.bytes{S.length rnd = 96}) (model:handshake_model)
  : Lemma
      (requires modeled_handshake client aes chain key rnd == Some model /\
        (aes ==> EverCrypt.AEAD.aes128gcm_available ()))
      (ensures record_backend_available model.suite) =
  H.select_enabled_suite (S.slice client 4 (S.length client)) aes

noextract let waiting_for_finished (state:state_bytes) (model:handshake_model) : prop =
  S.index state (U32.v o_phase) == 1uy /\ S.index state (U32.v o_suite) == model.suite /\
  S.slice state 8 40 == model.client_handshake /\
  S.slice state 104 136 == Spec.sha256 model.server_transcript /\
  S.slice state 248 280 == model.client_application /\
  keys_installed state 136 168 180 model.suite model.client_handshake /\
  keys_installed state 188 220 232 model.suite model.server_application

noextract let connected (state:state_bytes) (model:handshake_model) : prop =
  S.index state (U32.v o_phase) == 2uy /\ S.index state (U32.v o_suite) == model.suite /\
  keys_installed state 136 168 180 model.suite model.client_application /\
  keys_installed state 188 220 232 model.suite model.server_application

#push-options "--split_queries always --z3rlimit 500"
private let flight_refines_model (state:state_bytes) (aes alpn:bool)
    (client:Spec.bytes{4 <= S.length client /\ S.length client <= 4100})
    (rnd:Spec.bytes{S.length rnd = 96}) (messages:Spec.bytes{S.length messages <= 20480})
    (chain:Spec.bytes{S.length chain <= 12000}) (key:traffic_secret) (wire:Spec.bytes)
    (checkpoint:hello_checkpoint) (material:hello_material)
    (plain:Spec.bytes{S.length plain <= 12300}) (model:handshake_model)
  : Lemma
      (requires hello_matches checkpoint.hello_state aes alpn client rnd
          checkpoint.hello_messages checkpoint.hello_wire material /\
        flight_result checkpoint.hello_state state checkpoint.hello_messages messages
          alpn chain key rnd plain checkpoint.protected_wire /\
        wire == S.append checkpoint.hello_wire checkpoint.protected_wire /\
        modeled_handshake client aes chain key rnd == Some model)
      (ensures wire == model.server_wire /\ messages == model.server_transcript /\
        waiting_for_finished state model) =
  let hello_state = checkpoint.hello_state in
  let hello = checkpoint.hello_messages in
  let suite = S.index hello_state (U32.v o_suite) in
  let body = S.slice client 4 (S.length client) in
  assert (U8.v suite == H.client_suite body aes /\ U8.v suite <> 0);
  assert (suite == 1uy \/ suite == 3uy);
  let server_hs = S.slice hello_state 40 72 in
  reveal_opaque (`%handshake_schedule) (handshake_schedule hello_state material.shared_secret hello);
  reveal_opaque (`%Spec.matches_server_flight) (Spec.matches_server_flight hello server_hs alpn chain key rnd plain);
  installed_epoch_key hello_state 188 220 232 suite server_hs;
  S.slice_slice hello_state 8 104 0 32;
  S.slice_slice state 8 104 0 32;
  S.slice_slice hello_state 136 188 0 (if suite = 1uy then 16 else 32);
  S.slice_slice state 136 188 0 (if suite = 1uy then 16 else 32);
  S.slice_slice hello_state 136 188 32 44;
  S.slice_slice state 136 188 32 44;
  S.slice_slice hello_state 136 188 44 52;
  S.slice_slice state 136 188 44 52;
  assert (model_flight client rnd alpn chain key material suite == Some model)
#pop-options

#push-options "--split_queries always --z3rlimit 500"
private let completed_flight_has_model (state:state_bytes) (aes alpn:bool)
    (client:Spec.bytes{4 <= S.length client /\ S.length client <= 4100})
    (rnd:Spec.bytes{S.length rnd = 96}) (messages:Spec.bytes{S.length messages <= 20480})
    (chain:Spec.bytes{S.length chain <= 12000}) (key:traffic_secret)
    (checkpoint:hello_checkpoint) (material:hello_material)
    (plain:Spec.bytes{S.length plain <= 12300})
  : Lemma
      (requires hello_matches checkpoint.hello_state aes alpn client rnd
          checkpoint.hello_messages checkpoint.hello_wire material /\
        flight_result checkpoint.hello_state state checkpoint.hello_messages messages
          alpn chain key rnd plain checkpoint.protected_wire)
      (ensures Some? (modeled_handshake client aes chain key rnd)) =
  let hello_state = checkpoint.hello_state in
  let hello = checkpoint.hello_messages in
  let body = S.slice client 4 (S.length client) in
  let suite = S.index hello_state (U32.v o_suite) in
  assert (hello_negotiation client aes alpn material.session_id (U8.v suite));
  assert (hello_key_exchange client rnd material.public_share material.shared_secret);
  assert (suite == 1uy \/ suite == 3uy);
  reveal_opaque (`%Spec.matches_server_flight)
    (Spec.matches_server_flight hello (S.slice hello_state 40 72) alpn chain key rnd plain);
  assert (Some? (Spec.flight_signature hello alpn chain key rnd));
  match selected_peer_share body with
  | None -> assert False
  | Some _ ->
      assert (modeled_handshake client aes chain key rnd == model_flight client rnd alpn chain key material suite);
      assert (Some? (model_flight client rnd alpn chain key material suite))
#pop-options

(* A successful native flight supplies its own model witness. *)
let established_flight_has_model (state:state_bytes) (aes alpn:bool)
    (client:Spec.bytes{4 <= S.length client /\ S.length client <= 4100})
    (rnd:Spec.bytes{S.length rnd = 96}) (messages:Spec.bytes{S.length messages <= 20480})
    (chain:Spec.bytes{S.length chain <= 12000}) (key:traffic_secret)
    (wire:Spec.bytes)
  : Lemma
      (requires established_handshake state aes client rnd messages alpn chain key wire)
      (ensures
        (match modeled_handshake client aes chain key rnd with
         | None -> False
         | Some model ->
             wire == model.server_wire /\ messages == model.server_transcript /\
             waiting_for_finished state model)) =
  let conclusion =
    match modeled_handshake client aes chain key rnd with
    | None -> False
    | Some model ->
        wire == model.server_wire /\ messages == model.server_transcript /\
        waiting_for_finished state model in
  reveal_opaque (`%established_handshake) (established_handshake state aes client rnd messages alpn chain key wire);
  FStar.Classical.exists_elim conclusion
    #hello_checkpoint #(handshake_matches state aes client rnd messages alpn chain key wire) ()
    (fun checkpoint ->
      let h = checkpoint.hello_state in
      let hm = checkpoint.hello_messages in
      let hw = checkpoint.hello_wire in
      let pw = checkpoint.protected_wire in
      reveal_opaque (`%established_hello) (established_hello h aes alpn client rnd hm hw);
      reveal_opaque (`%completed_flight) (completed_flight h state hm messages alpn chain key rnd pw);
      FStar.Classical.exists_elim conclusion #hello_material #(hello_matches h aes alpn client rnd hm hw) ()
        (fun material ->
          FStar.Classical.exists_elim conclusion
            #(p:Spec.bytes{S.length p <= 12300})
            #(fun p -> flight_result h state hm messages alpn chain key rnd p pw) ()
            (fun p ->
              completed_flight_has_model state aes alpn client rnd messages chain key checkpoint material p;
              match modeled_handshake client aes chain key rnd with
              | None -> assert False
              | Some model ->
                  flight_refines_model state aes alpn client rnd messages chain key wire checkpoint material p model)))

noextract let open_at_sequence (suite:U8.t) (secret:traffic_secret) (sequence:record_sequence) (wire:Spec.bytes)
    (len:nat{17 <= len /\ len <= 16640 /\ 5 + len <= S.length wire})
  : GTot (option (p:Spec.bytes{S.length p = len - 16})) =
  Spec.record_decrypt (Spec.record_alg_for suite) (epoch_key suite secret)
    (Spec.record_nonce (Spec.traffic_iv secret) sequence)
    (S.slice wire 0 5) (S.slice wire 5 (5 + len))

(* A peer supplies one complete protected Finished record, possibly followed
   by a suffix. The record opens under the modeled client handshake epoch. *)
noextract let modeled_client_finished (model:handshake_model) (wire:Spec.bytes) : prop =
  5 <= S.length wire /\ S.index wire 0 == 23uy /\
  (let len = read_be16 wire 3 in
   53 <= len /\ len <= 16640 /\ 5 + len <= S.length wire /\
   (match open_at_sequence model.suite model.client_handshake sequence_zero wire len with
    | None -> False
    | Some p ->
        S.index p 0 == 20uy /\ read_be24 p 1 == 32 /\
        S.slice p 4 36 == Spec.finished_verify model.client_handshake (Spec.sha256 model.server_transcript) /\
        inner_type p 36 22uy))

private let ready_for_modeled_finished (h:HS.mem) (st:stb) (model:handshake_model)
    (wire:Spec.bytes{S.length wire >= 5})
  : Lemma
      (requires waiting_for_finished (B.as_seq h st) model /\ record_backend_available model.suite /\
        modeled_client_finished model wire)
      (ensures phase_at h st == 1uy /\ S.index wire 0 == 23uy /\
        (let len = read_be16 wire 3 in
         len <= 16640 /\ 5 + len <= S.length wire /\ client_finished_ready h st wire len)) =
  let state = B.as_seq h st in
  let len = read_be16 wire 3 in
  installed_epoch_key state 136 168 180 model.suite model.client_handshake;
  S.lemma_index_slice state 180 188 0;
  S.lemma_index_slice state 180 188 1;
  assert (read_record_ready h st);
  assert (incoming_plaintext h st wire len ==
    open_at_sequence model.suite model.client_handshake sequence_zero wire len);
  reveal_opaque (`%authenticated_client_finished) (authenticated_client_finished h st wire len)

private let finished_installs_model_keys (before after:state_bytes) (model:handshake_model)
    (result:S.seq U32.t{S.length result = 4}) (consumed:nat)
  : Lemma
      (requires waiting_for_finished before model /\ client_finished_result before after result consumed)
      (ensures connected after model) =
  S.slice_slice before 188 240 0 (if model.suite = 1uy then 16 else 32);
  S.slice_slice after 188 240 0 (if model.suite = 1uy then 16 else 32);
  S.slice_slice before 188 240 32 44;
  S.slice_slice after 188 240 32 44;
  S.slice_slice before 188 240 44 52;
  S.slice_slice after 188 240 44 52

let accepted_finished_matches_model (before after:HS.mem) (st:stb)
    (model:handshake_model) (wire:Spec.bytes{5 <= S.length wire}) (res:resb)
  : Lemma
      (requires waiting_for_finished (B.as_seq before st) model /\ S.index wire 0 == 23uy /\
        (let len = read_be16 wire 3 in
         len <= 16640 /\ 5 + len <= S.length wire /\
         authenticated_client_finished before st wire len /\
         client_finished_result (B.as_seq before st) (B.as_seq after st) (B.as_seq after res) (5 + len)))
      (ensures modeled_client_finished model wire /\ connected (B.as_seq after st) model) =
  let state = B.as_seq before st in
  let len = read_be16 wire 3 in
  installed_epoch_key state 136 168 180 model.suite model.client_handshake;
  reveal_opaque (`%authenticated_client_finished) (authenticated_client_finished before st wire len);
  assert (incoming_plaintext before st wire len ==
    open_at_sequence model.suite model.client_handshake sequence_zero wire len);
  assert (modeled_client_finished model wire);
  finished_installs_model_keys state (B.as_seq after st) model (B.as_seq after res) (5 + len)

noextract let supported_client_record (aes:bool) (wire:Spec.bytes) (chain:Spec.bytes{S.length chain <= 12000})
    (key:traffic_secret) (rnd:Spec.bytes{S.length rnd = 96}) (model:handshake_model) : prop =
  5 <= S.length wire /\
  (let len = read_be16 wire 3 in
   5 + len <= S.length wire /\
   client_hello_record_ready aes wire (S.index wire 0) len chain key rnd /\
   modeled_handshake (S.slice wire 5 (5 + len)) aes chain key rnd == Some model)

let supported_record_selects_available_backend (aes:bool) (wire:Spec.bytes)
    (chain:Spec.bytes{S.length chain <= 12000}) (key:traffic_secret)
    (rnd:Spec.bytes{S.length rnd = 96}) (model:handshake_model)
  : Lemma
      (requires supported_client_record aes wire chain key rnd model)
      (ensures record_backend_available model.suite) =
  let len = read_be16 wire 3 in
  let client = S.slice wire 5 (5 + len) in
  assert (server_flight_ready client aes chain key rnd);
  assert (modeled_handshake client aes chain key rnd == Some model)

noextract let observed_flight (h:HS.mem) (st:stb) (tr:trb) (out:ibuf{B.length out = 20480})
    (res:resb) (model:handshake_model) (consumed:nat) : prop =
  let fields = B.as_seq h res in
  let sent = U32.v (S.index fields 1) in
  U32.v (S.index fields 0) == consumed /\
  0 < sent /\ sent <= 20480 /\ S.index fields 2 == 0ul /\ S.index fields 3 == 0ul /\
  S.slice (B.as_seq h out) 0 sent == model.server_wire /\
  transcript h st tr == model.server_transcript /\ waiting_for_finished (B.as_seq h st) model

private let observe_flight (h0 h1:HS.mem) (st:stb) (tr:trb)
    (chain:ibuf{B.length chain <= 12000}) (key:ibuf{B.length key = 32}) (rnd:ibuf{B.length rnd = 96})
    (hello:ibuf) (out:ibuf{B.length out = 20480}) (res:resb)
    (len:nat{5 + len <= B.length hello}) (model:handshake_model)
  : Lemma
      (requires reported_server_flight h0 h1 st tr chain key rnd hello out res len /\
        (let client = S.slice (B.as_seq h0 hello) 5 (5 + len) in
         4 <= len /\ len <= 4100 /\ modeled_handshake client
           (B.get h0 st (U32.v o_aesok) = 1uy) (B.as_seq h0 chain) (B.as_seq h0 key) (B.as_seq h0 rnd)
           == Some model))
      (ensures observed_flight h1 st tr out res model (5 + len)) =
  let sent = U32.v (S.index (B.as_seq h1 res) 1) in
  let client = S.slice (B.as_seq h0 hello) 5 (5 + len) in
  let aes = B.get h0 st (U32.v o_aesok) = 1uy in
  let wire = S.slice (B.as_seq h1 out) 0 sent in
  FStar.Classical.exists_elim (observed_flight h1 st tr out res model (5 + len))
    #bool #(fun alpn -> established_handshake (B.as_seq h1 st) aes client (B.as_seq h0 rnd)
      (transcript h1 st tr) alpn (B.as_seq h0 chain) (B.as_seq h0 key) wire) ()
    (fun alpn -> established_flight_has_model (B.as_seq h1 st) aes alpn client (B.as_seq h0 rnd)
      (transcript h1 st tr) (B.as_seq h0 chain) (B.as_seq h0 key) wire)

noextract let reconstruct_reported_flight (before after:HS.mem) (st:stb) (tr:trb)
    (chain:ibuf{B.length chain <= 12000}) (key:ibuf{B.length key == 32}) (rnd:ibuf{B.length rnd == 96})
    (wire:ibuf) (out:ibuf{B.length out == 20480}) (res:resb)
    (length:nat{reported_server_flight before after st tr chain key rnd wire out res length})
  : GTot (model:handshake_model{
      modeled_handshake (S.slice (B.as_seq before wire) 5 (5 + length))
        (B.get before st (U32.v o_aesok) = 1uy)
        (B.as_seq before chain) (B.as_seq before key) (B.as_seq before rnd) == Some model /\
      observed_flight after st tr out res model (5 + length)}) =
  let client = S.slice (B.as_seq before wire) 5 (5 + length) in
  let aes = B.get before st (U32.v o_aesok) = 1uy in
  let data = S.slice (B.as_seq after out) 0 (U32.v (B.get after res 1)) in
  let certify () : Lemma
    (Some? (modeled_handshake client aes (B.as_seq before chain) (B.as_seq before key) (B.as_seq before rnd))) =
    FStar.Classical.exists_elim
      (Some? (modeled_handshake client aes (B.as_seq before chain) (B.as_seq before key) (B.as_seq before rnd)))
      #bool #(fun alpn -> established_handshake (B.as_seq after st) aes client (B.as_seq before rnd)
        (transcript after st tr) alpn (B.as_seq before chain) (B.as_seq before key) data) ()
      (fun alpn -> established_flight_has_model (B.as_seq after st) aes alpn client (B.as_seq before rnd)
        (transcript after st tr) (B.as_seq before chain) (B.as_seq before key) data) in
  certify ();
  match modeled_handshake client aes (B.as_seq before chain) (B.as_seq before key) (B.as_seq before rnd) with
  | None -> assert False; FStar.Pervasives.false_elim ()
  | Some model -> observe_flight before after st tr chain key rnd wire out res length model; model

private let input_writes (st:stb) (tr:trb) (out app:ibuf) (res:resb) =
  B.loc_union (B.loc_union (B.loc_buffer st) (B.loc_buffer tr))
    (B.loc_union (B.loc_union (B.loc_buffer app) (B.loc_buffer out)) (B.loc_buffer res))

noextract let completed_handshake_trace (before after:HS.mem) (st:stb) (tr:trb)
    (hello fin:ibuf) (out:ibuf{B.length out = 20480}) (res:resb) (model:handshake_model) : prop =
  connected (B.as_seq after st) model /\
  (let client = B.as_seq before hello in
   let finished = B.as_seq before fin in
   S.length client >= 5 /\ S.length finished >= 5 /\
   (let fin_len = read_be16 finished 3 in
    fin_len <= 16640 /\ 5 + fin_len <= S.length finished /\
    (exists (flight:HS.mem).
      observed_flight flight st tr out res model (5 + read_be16 client 3) /\
      authenticated_client_finished flight st finished fin_len /\
      client_finished_result (B.as_seq flight st) (B.as_seq after st)
        (B.as_seq after res) (5 + fin_len))))

(* The buffers satisfy the public ABI's size, liveness and disjointness
   premises. The two input calls use the same credentials and random material.
   Their complete first records may have suffix bytes. The second record is
   supplied by the caller after independently computing the modeled flight. *)
noextract
val complete_handshake :
     st:stb -> tr:trb -> aes_ok:U8.t
  -> chain:ibuf -> clen:U32.t{U32.v clen = B.length chain /\ U32.v clen <= 12000}
  -> pkey:ibuf{B.length pkey = 32} -> rnd:ibuf{B.length rnd = 96}
  -> hello:ibuf -> hello_len:U32.t{U32.v hello_len = B.length hello}
  -> fin:ibuf -> fin_len:U32.t{U32.v fin_len = B.length fin}
  -> out:ibuf{B.length out = 20480} -> app:ibuf -> appcap:U32.t{U32.v appcap = B.length app}
  -> res:resb -> model:handshake_model
  -> Stack unit
     (requires fun h ->
       input_buffers h st tr chain pkey rnd hello out app res /\
       input_buffers h st tr chain pkey rnd fin out app res /\
       supported_client_record (aes_ok = 1uy) (B.as_seq h hello)
         (B.as_seq h chain) (B.as_seq h pkey) (B.as_seq h rnd) model /\
       modeled_client_finished model (B.as_seq h fin))
     (ensures fun h0 _ h1 ->
       B.modifies (input_writes st tr out app res) h0 h1 /\
       completed_handshake_trace h0 h1 st tr hello fin out res model)

#push-options "--split_queries always --z3rlimit 500"
let complete_handshake st tr aes_ok chain clen pkey rnd hello hello_len fin fin_len out app appcap res model =
  let before = get () in
  supported_record_selects_available_backend (aes_ok = 1uy) (B.as_seq before hello)
    (B.as_seq before chain) (B.as_seq before pkey) (B.as_seq before rnd) model;
  init st aes_ok;
  let initialized = get () in
  let initial_writes = B.loc_buffer st in
  B.modifies_buffer_elim chain initial_writes before initialized;
  B.modifies_buffer_elim pkey initial_writes before initialized;
  B.modifies_buffer_elim rnd initial_writes before initialized;
  B.modifies_buffer_elim hello initial_writes before initialized;
  B.modifies_buffer_elim fin initial_writes before initialized;
  input st tr chain clen pkey rnd hello hello_len out app appcap res;
  let flight = get () in
  let observe () : Lemma
    (observed_flight flight st tr out res model (5 + read_be16 (B.as_seq before hello) 3)) =
    let len = read_be16 (B.as_seq initialized hello) 3 in
    observe_flight initialized flight st tr chain pkey rnd hello out res len model in
  observe ();
  let writes = input_writes st tr out app res in
  B.modifies_buffer_elim fin writes initialized flight;
  ready_for_modeled_finished flight st model (B.as_seq flight fin);
  input st tr chain clen pkey rnd fin fin_len out app appcap res;
  let after = get () in
  assert (phase_at after st == 2uy);
  let close_trace () : Lemma
    (completed_handshake_trace before after st tr hello fin out res model) =
    let len = read_be16 (B.as_seq before hello) 3 in
    let finished = B.as_seq flight fin in
    let finished_len = read_be16 finished 3 in
    let consumed = 5 + finished_len in
    assert (authenticated_client_finished flight st finished finished_len);
    assert (client_finished_result (B.as_seq flight st) (B.as_seq after st) (B.as_seq after res) consumed);
    finished_installs_model_keys (B.as_seq flight st) (B.as_seq after st) model (B.as_seq after res) consumed;
    FStar.Classical.exists_intro (fun middle ->
      observed_flight middle st tr out res model (5 + len) /\
      authenticated_client_finished middle st finished finished_len /\
      client_finished_result (B.as_seq middle st) (B.as_seq after st) (B.as_seq after res) consumed) flight in
  close_trace ();
  B.modifies_trans_linear initial_writes writes before initialized flight;
  B.modifies_trans_linear writes writes before flight after
#pop-options

private let advance_from_zero (after:record_sequence)
  : Lemma (requires incremented_prefix sequence_zero after 8)
          (ensures after == sequence_one) =
  reveal_opaque (`%incremented_prefix) (incremented_prefix sequence_zero after 8);
  let equal_at (i:nat) : Lemma (i < 8 ==> S.index after i == S.index sequence_one i) =
    if i < 7 then begin
      assert (S.index sequence_zero 7 == 0uy);
      S.lemma_index_app1 (S.create 7 0uy) (S.create 1 1uy) i
    end else if i = 7 then
      S.lemma_index_app2 (S.create 7 0uy) (S.create 1 1uy) i in
  FStar.Classical.forall_intro equal_at;
  S.lemma_eq_intro after sequence_one

noextract let application_epochs (state:state_bytes) (model:handshake_model)
    (read_seq write_seq:record_sequence) : prop =
  S.index state (U32.v o_phase) == 2uy /\ S.index state (U32.v o_suite) == model.suite /\
  Spec.record_key model.suite (S.slice state 136 168) == epoch_key model.suite model.client_application /\
  S.slice state 168 180 == Spec.traffic_iv model.client_application /\
  S.slice state 180 188 == read_seq /\
  Spec.record_key model.suite (S.slice state 188 220) == epoch_key model.suite model.server_application /\
  S.slice state 220 232 == Spec.traffic_iv model.server_application /\
  S.slice state 232 240 == write_seq

noextract let client_sequence (state:state_bytes) : record_sequence = S.slice state 180 188
noextract let server_sequence (state:state_bytes) : record_sequence = S.slice state 232 240

noextract let application_state (state:state_bytes) (model:handshake_model) : prop =
  application_epochs state model (client_sequence state) (server_sequence state)

private let initial_application_epochs (state:state_bytes) (model:handshake_model)
  : Lemma (requires connected state model)
          (ensures application_epochs state model sequence_zero sequence_zero) =
  installed_epoch_key state 136 168 180 model.suite model.client_application;
  installed_epoch_key state 188 220 232 model.suite model.server_application

type application_direction = | ClientToServer | ServerToClient

noextract let advances_record_sequence (old next:record_sequence) : prop =
  sequence_in_range old /\ incremented_prefix old next 8 /\
  sequence_value next == sequence_value old + 1 /\ sequence_value next <= sequence_limit

noextract let application_record_step (model:handshake_model) (before after:state_bytes)
    (direction:application_direction) : prop =
  application_state before model /\ application_state after model /\
  (match direction with
   | ClientToServer ->
       advances_record_sequence (client_sequence before) (client_sequence after) /\
       server_sequence after == server_sequence before
   | ServerToClient ->
       write_sequence_in_range model.suite (server_sequence before) /\
       incremented_prefix (server_sequence before) (server_sequence after) 8 /\
       sequence_value (server_sequence after) == sequence_value (server_sequence before) + 1 /\
       sequence_value (server_sequence after) <= write_sequence_limit model.suite /\
       client_sequence after == client_sequence before)

noextract let modeled_client_application_at (model:handshake_model) (sequence:record_sequence)
    (wire payload:Spec.bytes) : prop =
  5 <= S.length wire /\ S.index wire 0 == 23uy /\
  (let len = read_be16 wire 3 in
   17 <= len /\ len <= 16640 /\ 5 + len <= S.length wire /\
   (match open_at_sequence model.suite model.client_application sequence wire len with
    | None -> False
    | Some plain ->
        inner_type plain (S.length payload) 23uy /\ S.slice plain 0 (S.length payload) == payload))

noextract let modeled_client_application (model:handshake_model) (wire payload:Spec.bytes) : prop =
  modeled_client_application_at model sequence_zero wire payload

noextract let modeled_server_application_at (model:handshake_model) (sequence:record_sequence)
    (plain:Spec.bytes{S.length plain <= 16384}) : wire:Spec.bytes{S.length wire = S.length plain + 22} =
  let header = Spec.record_header (S.length plain + 17) in
  S.append header
    (Spec.record_encrypt (Spec.record_alg_for model.suite) (epoch_key model.suite model.server_application)
      (Spec.record_nonce (Spec.traffic_iv model.server_application) sequence)
      header (S.append plain (S.create 1 23uy)))

private let ready_for_application (h:HS.mem) (st:stb) (model:handshake_model)
    (wire:Spec.bytes{S.length wire >= 5}) (payload:Spec.bytes) (capacity:nat)
  : Lemma
      (requires
        (let state = B.as_seq h st in
         application_state state model /\ sequence_in_range (client_sequence state) /\
         record_backend_available model.suite /\ S.length payload <= capacity /\
         modeled_client_application_at model (client_sequence state) wire payload))
      (ensures (let len = read_be16 wire 3 in
        let sequence = client_sequence (B.as_seq h st) in
        17 <= len /\ len <= 16640 /\ 5 + len <= S.length wire /\
        incoming_plaintext h st wire len == open_at_sequence model.suite model.client_application sequence wire len /\
        application_record_ready h st wire (S.index wire 0) len capacity)) =
  let state = B.as_seq h st in
  let len = read_be16 wire 3 in
  S.lemma_index_slice state 180 188 0;
  S.lemma_index_slice state 180 188 1;
  assert (read_record_ready h st);
  match open_at_sequence model.suite model.client_application (client_sequence state) wire len with
  | None -> ()
  | Some plain ->
      FStar.Classical.exists_intro
        (fun n -> n <= capacity /\ inner_type plain n 23uy) (S.length payload)

noextract let received_application (before after:HS.mem) (st:stb) (tr:trb)
    (inp out app:ibuf) (res:resb) (model:handshake_model) (payload:Spec.bytes) : prop =
  let wire = B.as_seq before inp in
  let n = S.length payload in
  let result = B.as_seq after res in
  5 <= S.length wire /\ n <= B.length app /\
  U32.v (S.index result 0) == 5 + read_be16 wire 3 /\ S.index result 1 == 0ul /\
  U32.v (S.index result 2) == n /\ S.index result 3 == 0ul /\
  S.slice (B.as_seq after app) 0 n == payload /\
  S.slice (B.as_seq after app) n (B.length app) == S.slice (B.as_seq before app) n (B.length app) /\
  B.as_seq after inp == wire /\ B.as_seq after out == B.as_seq before out /\
  B.as_seq after tr == B.as_seq before tr /\
  application_record_step model (B.as_seq before st) (B.as_seq after st) ClientToServer

let received_record_advances_epoch (old state:state_bytes) (model:handshake_model)
  : Lemma
      (requires application_state old model /\ sequence_in_range (client_sequence old) /\
        incremented_prefix (client_sequence old) (client_sequence state) 8 /\
        state_preserved_except old state 180 188)
      (ensures application_record_step model old state ClientToServer) =
  preserved_state_slice old state 180 188 136 168;
  preserved_state_slice old state 180 188 168 180;
  preserved_state_slice old state 180 188 188 220;
  preserved_state_slice old state 180 188 220 232;
  preserved_state_slice old state 180 188 232 240;
  advance_sequence (client_sequence old) (client_sequence state)

let sent_record_advances_epoch (old state:state_bytes) (model:handshake_model)
  : Lemma
      (requires application_state old model /\ write_sequence_in_range model.suite (server_sequence old) /\
        incremented_prefix (server_sequence old) (server_sequence state) 8 /\
        state_preserved_except old state 232 240)
      (ensures application_record_step model old state ServerToClient) =
  preserved_state_slice old state 232 240 136 168;
  preserved_state_slice old state 232 240 168 180;
  preserved_state_slice old state 232 240 180 188;
  preserved_state_slice old state 232 240 188 220;
  preserved_state_slice old state 232 240 220 232;
  advance_write_sequence model.suite (server_sequence old) (server_sequence state)

#push-options "--split_queries always --z3rlimit 500"
let accepted_application_matches_model (before after:HS.mem) (st:stb)
    (wire:ibuf) (out:ibuf{B.length out >= 24}) (app:ibuf) (res:resb)
    (model:handshake_model)
  : Lemma
      (requires application_state (B.as_seq before st) model /\
        application_input_result before after st wire out app res /\
        B.get after res 3 == 0ul /\ B.get after res 0 <> 0ul)
      (ensures
        (let old = B.as_seq before st in
         let input = B.as_seq before wire in
         let delivered = U32.v (B.get after res 2) in
         delivered <= B.length app /\
         5 <= S.length input /\ U32.v (B.get after res 0) == 5 + read_be16 input 3 /\
         record_backend_available model.suite /\
         modeled_client_application_at model (client_sequence old) input (S.slice (B.as_seq after app) 0 delivered) /\
         application_record_step model old (B.as_seq after st) ClientToServer)) =
  let old = B.as_seq before st in
  let input = B.as_seq before wire in
  let delivered = U32.v (B.get after res 2) in
  assert (5 <= S.length input);
  let length = read_be16 input 3 in
  assert (length <= 16640 /\ 5 + length <= S.length input);
  assert (application_record_result before after st input (S.index input 0) length out app res);
  assert (17 <= length /\ delivered <= B.length app /\ read_record_ready before st);
  S.lemma_index_slice old 180 188 0;
  S.lemma_index_slice old 180 188 1;
  assert (incoming_plaintext before st input length ==
    open_at_sequence model.suite model.client_application (client_sequence old) input length);
  S.lemma_len_slice (B.as_seq after app) 0 delivered;
  received_record_advances_epoch old (B.as_seq after st) model
#pop-options

#push-options "--split_queries always --z3rlimit 500"
private let delivered_application (before after:HS.mem) (st:stb) (tr:trb)
    (inp:ibuf) (out:ibuf{B.length out >= 24}) (app:ibuf) (res:resb) (model:handshake_model) (payload:Spec.bytes)
  : Lemma
      (requires
        (let state = B.as_seq before st in
         application_state state model /\ sequence_in_range (client_sequence state) /\
         record_backend_available model.suite /\ S.length payload <= B.length app /\
         modeled_client_application_at model (client_sequence state) (B.as_seq before inp) payload) /\
        application_input_result before after st inp out app res /\ S.index (B.as_seq after res) 3 == 0ul /\
        B.as_seq after inp == B.as_seq before inp /\ B.as_seq after tr == B.as_seq before tr)
      (ensures received_application before after st tr inp out app res model payload) =
  let old = B.as_seq before st in
  let state = B.as_seq after st in
  let wire = B.as_seq before inp in
  let len = read_be16 wire 3 in
  let n = U32.v (S.index (B.as_seq after res) 2) in
  ready_for_application before st model wire payload (B.length app);
  (match open_at_sequence model.suite model.client_application (client_sequence old) wire len with
   | None -> ()
   | Some plain -> unique_inner_type plain n (S.length payload) 23uy 23uy);
  assert (n == S.length payload);
  received_record_advances_epoch old state model
#pop-options

noextract
val receive_application :
     st:stb -> tr:trb
  -> chain:ibuf -> clen:U32.t{U32.v clen = B.length chain /\ U32.v clen <= 12000}
  -> pkey:ibuf{B.length pkey = 32} -> rnd:ibuf{B.length rnd = 96}
  -> inp:ibuf -> inlen:U32.t{U32.v inlen = B.length inp}
  -> out:ibuf{B.length out = 20480} -> app:ibuf -> appcap:U32.t{U32.v appcap = B.length app}
  -> res:resb -> model:handshake_model -> payload:Spec.bytes{S.length payload <= B.length app}
  -> Stack unit
     (requires fun h -> input_buffers h st tr chain pkey rnd inp out app res /\
       (let state = B.as_seq h st in
        application_state state model /\ sequence_in_range (client_sequence state) /\
        record_backend_available model.suite /\
        modeled_client_application_at model (client_sequence state) (B.as_seq h inp) payload))
     (ensures fun h0 _ h1 -> B.modifies (input_writes st tr out app res) h0 h1 /\
       received_application h0 h1 st tr inp out app res model payload)

#push-options "--split_queries always --z3rlimit 500"
let receive_application st tr chain clen pkey rnd inp inlen out app appcap res model payload =
  let before = get () in
  ready_for_application before st model (B.as_seq before inp) payload (B.length app);
  input st tr chain clen pkey rnd inp inlen out app appcap res;
  let after = get () in
  delivered_application before after st tr inp out app res model payload
#pop-options

noextract let sent_application (before after:HS.mem) (st:stb)
    (reply:ibuf{B.length reply <= 16384}) (out:ibuf{B.length out >= B.length reply + 22})
    (model:handshake_model) (written:nat) : prop =
  let old = B.as_seq before st in
  written == B.length reply + 22 /\
  S.slice (B.as_seq after out) 0 written ==
    modeled_server_application_at model (server_sequence old) (B.as_seq before reply) /\
  application_record_step model old (B.as_seq after st) ServerToClient

noextract let successful_application_seal (before after:HS.mem) (st:stb)
    (reply:ibuf{B.length reply <= 16384}) (out:ibuf{B.length out >= B.length reply + 22})
    (written:nat) : prop =
  let old = B.as_seq before st in
  let state = B.as_seq after st in
  written == B.length reply + 22 /\ write_record_ready old /\
  state_preserved_except old state 232 240 /\
  incremented_prefix (server_sequence old) (server_sequence state) 8 /\
  S.slice (B.as_seq after out) 0 written == outgoing_record before st 23uy (B.as_seq before reply)

#push-options "--split_queries always --z3rlimit 500"
let accepted_application_seal_matches_model (before after:HS.mem) (st:stb)
    (reply:ibuf{B.length reply <= 16384}) (out:ibuf{B.length out >= B.length reply + 22})
    (model:handshake_model) (written:nat)
  : Lemma
      (requires application_state (B.as_seq before st) model /\
        successful_application_seal before after st reply out written)
      (ensures sent_application before after st reply out model written) =
  let old = B.as_seq before st in
  let state = B.as_seq after st in
  assert (outgoing_record before st 23uy (B.as_seq before reply) ==
    modeled_server_application_at model (server_sequence old) (B.as_seq before reply));
  sent_record_advances_epoch old state model
#pop-options

noextract
val seal_application :
     st:stb -> reply:ibuf -> len:U32.t{U32.v len = B.length reply /\ U32.v len <= 16384}
  -> out:ibuf{B.length out >= B.length reply + 22}
  -> model:handshake_model
  -> Stack U32.t
     (requires fun h -> B.live h st /\ B.live h reply /\ B.live h out /\
       B.disjoint st reply /\ B.disjoint st out /\ B.disjoint reply out /\
       application_state (B.as_seq h st) model /\ write_sequence_in_range model.suite (server_sequence (B.as_seq h st)) /\
       record_backend_available model.suite)
     (ensures fun h0 n h1 -> B.modifies (B.loc_union (B.loc_buffer out) (B.loc_buffer st)) h0 h1 /\
       sent_application h0 h1 st reply out model (U32.v n))

#push-options "--split_queries always --z3rlimit 500"
let seal_application st reply len out model =
  let before = get () in
  assert (write_record_ready (B.as_seq before st));
  let n = seal_app st reply len out in
  let after = get () in
  accepted_application_seal_matches_model before after st reply out model (U32.v n);
  n
#pop-options

noextract
val seal_application_at_write_limit :
     st:stb -> plain:ibuf -> len:U32.t{U32.v len = B.length plain /\ U32.v len <= 16384}
  -> out:ibuf{B.length out >= U32.v len + 22}
  -> Stack U32.t
     (requires fun h -> B.live h st /\ B.live h plain /\ B.live h out /\
       B.disjoint st plain /\ B.disjoint st out /\ B.disjoint plain out /\
       write_sequence_limit (B.get h st (U32.v o_suite)) <= sequence_value (server_sequence (B.as_seq h st)))
     (ensures fun h0 n h1 -> n == 0ul /\ B.modifies (B.loc_union (B.loc_buffer out) (B.loc_buffer st)) h0 h1 /\
       B.as_seq h1 st == B.as_seq h0 st /\ B.as_seq h1 out == B.as_seq h0 out)

let seal_application_at_write_limit st plain len out =
  let before = get () in
  write_sequence_guard (B.get before st (U32.v o_suite)) (server_sequence (B.as_seq before st));
  seal_app st plain len out

noextract let received_first_application (before after:HS.mem) (st:stb) (tr:trb)
    (inp out app:ibuf) (res:resb) (model:handshake_model) (payload:Spec.bytes) : prop =
  received_application before after st tr inp out app res model payload /\
  application_epochs (B.as_seq after st) model sequence_one sequence_zero

noextract let sent_first_application (before after:HS.mem) (st:stb)
    (reply:ibuf{B.length reply <= 16384}) (out:ibuf{B.length out >= B.length reply + 22})
    (model:handshake_model) (read_seq:record_sequence) (written:nat) : prop =
  sent_application before after st reply out model written /\
  server_sequence (B.as_seq before st) == sequence_zero /\
  application_epochs (B.as_seq after st) model read_seq sequence_one

(* The two snapshots retain the exact wire flight and receive result even
   though the caller reuses the output and result buffers. *)
noextract let completed_first_exchange (before after:HS.mem) (st:stb) (tr:trb)
    (hello fin incoming:ibuf) (reply:ibuf{B.length reply <= 16384})
    (out:ibuf{B.length out = 20480}) (app:ibuf) (res:resb)
    (model:handshake_model) (payload:Spec.bytes) (written:nat) : prop =
  exists (checkpoints:HS.mem & HS.mem).
    (let authenticated, received = checkpoints in
     completed_handshake_trace before authenticated st tr hello fin out res model /\
     B.as_seq authenticated incoming == B.as_seq before incoming /\
     received_first_application authenticated received st tr incoming out app res model payload /\
     B.as_seq received reply == B.as_seq before reply /\
     sent_first_application received after st reply out model sequence_one written /\
     B.as_seq after app == B.as_seq received app /\ B.as_seq after res == B.as_seq received res /\
     B.as_seq after tr == B.as_seq received tr)

noextract
val complete_first_exchange :
     st:stb -> tr:trb -> aes_ok:U8.t
  -> chain:ibuf -> clen:U32.t{U32.v clen = B.length chain /\ U32.v clen <= 12000}
  -> pkey:ibuf{B.length pkey = 32} -> rnd:ibuf{B.length rnd = 96}
  -> hello:ibuf -> hello_len:U32.t{U32.v hello_len = B.length hello}
  -> fin:ibuf -> fin_len:U32.t{U32.v fin_len = B.length fin}
  -> incoming:ibuf -> incoming_len:U32.t{U32.v incoming_len = B.length incoming}
  -> reply:ibuf -> reply_len:U32.t{U32.v reply_len = B.length reply /\ U32.v reply_len <= 16384}
  -> out:ibuf{B.length out = 20480} -> app:ibuf -> appcap:U32.t{U32.v appcap = B.length app}
  -> res:resb -> model:handshake_model -> payload:Spec.bytes{S.length payload <= B.length app}
  -> Stack U32.t
     (requires fun h ->
       input_buffers h st tr chain pkey rnd hello out app res /\
       input_buffers h st tr chain pkey rnd fin out app res /\
       input_buffers h st tr chain pkey rnd incoming out app res /\
       B.live h reply /\ B.disjoint reply st /\ B.disjoint reply tr /\
       B.disjoint reply out /\ B.disjoint reply app /\ B.disjoint reply res /\
       supported_client_record (aes_ok = 1uy) (B.as_seq h hello)
         (B.as_seq h chain) (B.as_seq h pkey) (B.as_seq h rnd) model /\
       modeled_client_finished model (B.as_seq h fin) /\
       modeled_client_application model (B.as_seq h incoming) payload)
     (ensures fun h0 n h1 ->
       B.modifies (input_writes st tr out app res) h0 h1 /\
       completed_first_exchange h0 h1 st tr hello fin incoming reply out app res model payload (U32.v n))

#push-options "--split_queries always --z3rlimit 500"
let complete_first_exchange st tr aes_ok chain clen pkey rnd hello hello_len fin fin_len
    incoming incoming_len reply reply_len out app appcap res model payload =
  let before = get () in
  supported_record_selects_available_backend (aes_ok = 1uy) (B.as_seq before hello)
    (B.as_seq before chain) (B.as_seq before pkey) (B.as_seq before rnd) model;
  complete_handshake st tr aes_ok chain clen pkey rnd hello hello_len fin fin_len out app appcap res model;
  let authenticated = get () in
  let writes = input_writes st tr out app res in
  B.modifies_buffer_elim chain writes before authenticated;
  B.modifies_buffer_elim pkey writes before authenticated;
  B.modifies_buffer_elim rnd writes before authenticated;
  B.modifies_buffer_elim incoming writes before authenticated;
  B.modifies_buffer_elim reply writes before authenticated;
  initial_application_epochs (B.as_seq authenticated st) model;
  receive_application st tr chain clen pkey rnd incoming incoming_len out app appcap res model payload;
  let received = get () in
  B.modifies_buffer_elim reply writes authenticated received;
  advance_from_zero (client_sequence (B.as_seq received st));
  write_sequence_starts_at_zero model.suite;
  let n = seal_application st reply reply_len out model in
  let after = get () in
  advance_from_zero (server_sequence (B.as_seq after st));
  let seal_writes = B.loc_union (B.loc_buffer out) (B.loc_buffer st) in
  B.modifies_buffer_elim app seal_writes received after;
  B.modifies_buffer_elim res seal_writes received after;
  B.modifies_buffer_elim tr seal_writes received after;
  B.modifies_loc_includes writes received after seal_writes;
  B.modifies_trans_linear writes writes before authenticated received;
  B.modifies_trans_linear writes writes before received after;
  let report () : Lemma (completed_first_exchange before after st tr hello fin incoming reply out app res model payload (U32.v n)) =
    FStar.Classical.exists_intro
      (fun (checkpoints:HS.mem & HS.mem) ->
        let authenticated, received = checkpoints in
        completed_handshake_trace before authenticated st tr hello fin out res model /\
        B.as_seq authenticated incoming == B.as_seq before incoming /\
        received_first_application authenticated received st tr incoming out app res model payload /\
        B.as_seq received reply == B.as_seq before reply /\
        sent_first_application received after st reply out model sequence_one (U32.v n) /\
        B.as_seq after app == B.as_seq received app /\ B.as_seq after res == B.as_seq received res /\
        B.as_seq after tr == B.as_seq received tr)
      (authenticated, received) in
  report ();
  n
#pop-options

(* Each successor is justified by a public receive or seal proof. The indices
   count records independently, regardless of how their directions interleave. *)
noextract
type application_history (model:handshake_model) : state_bytes -> nat -> nat -> Type0 =
  | ApplicationStart :
      state:state_bytes{connected state model} -> application_history model state 0 0
  | ApplicationReceive :
      #before:state_bytes -> #reads:nat -> #writes:nat ->
      prior:application_history model before reads writes ->
      after:state_bytes{application_record_step model before after ClientToServer} ->
      application_history model after (reads + 1) writes
  | ApplicationSeal :
      #before:state_bytes -> #reads:nat -> #writes:nat ->
      prior:application_history model before reads writes ->
      after:state_bytes{application_record_step model before after ServerToClient} ->
      application_history model after reads (writes + 1)

let rec application_history_counts (model:handshake_model) (#state:state_bytes)
    (#reads #writes:nat) (history:application_history model state reads writes)
  : Lemma
      (ensures application_state state model /\
        sequence_value (client_sequence state) == reads /\ reads <= sequence_limit /\
        sequence_value (server_sequence state) == writes /\ writes <= write_sequence_limit model.suite)
      (decreases history) =
  match history with
  | ApplicationStart initial ->
      initial_application_epochs initial model;
      write_sequence_starts_at_zero model.suite;
      sequence_starts_at_zero ()
  | ApplicationReceive prior _ -> application_history_counts model prior
  | ApplicationSeal prior _ -> application_history_counts model prior

noextract let application_nonce (model:handshake_model) (state:state_bytes)
    (direction:application_direction) : nonce:Spec.bytes{S.length nonce = 12} =
  match direction with
  | ClientToServer -> Spec.record_nonce (Spec.traffic_iv model.client_application) (client_sequence state)
  | ServerToClient -> Spec.record_nonce (Spec.traffic_iv model.server_application) (server_sequence state)

let distinct_application_nonces (model:handshake_model) (direction:application_direction)
    (#left #right:state_bytes) (#left_reads #left_writes #right_reads #right_writes:nat)
    (prior:application_history model left left_reads left_writes)
    (later:application_history model right right_reads right_writes)
  : Lemma
      (requires (match direction with
        | ClientToServer -> left_reads <> right_reads
        | ServerToClient -> left_writes <> right_writes))
      (ensures ~(application_nonce model left direction == application_nonce model right direction)) =
  application_history_counts model prior;
  application_history_counts model later;
  let same_nonce () : Lemma
      (requires application_nonce model left direction == application_nonce model right direction)
      (ensures False) =
    match direction with
    | ClientToServer ->
        record_nonce_injective (Spec.traffic_iv model.client_application) (client_sequence left) (client_sequence right)
    | ServerToClient ->
        record_nonce_injective (Spec.traffic_iv model.server_application) (server_sequence left) (server_sequence right) in
  FStar.Classical.move_requires same_nonce ()

noextract let close_notify_payload : payload:Spec.bytes{S.length payload = 2} =
  S.seq_of_list [1uy; 0uy]

noextract let modeled_peer_close (model:handshake_model) (sequence:record_sequence) (wire:Spec.bytes) : prop =
  5 <= S.length wire /\ S.index wire 0 == 23uy /\
  (let len = read_be16 wire 3 in
   17 <= len /\ len <= 16640 /\ 5 + len <= S.length wire /\
   (match open_at_sequence model.suite model.client_application sequence wire len with
    | None -> False
    | Some plain -> inner_type plain 2 21uy /\ S.slice plain 0 2 == close_notify_payload))

private let inner_alert_excludes_rejection (plain:Spec.bytes) (n capacity:nat)
    (reason:application_rejection_reason)
  : Lemma (requires inner_type plain n 21uy /\ rejected_opened_content reason plain capacity)
          (ensures False) =
  match reason with
  | EmptyInnerPlaintext -> assert (S.index plain n == 0uy)
  | ApplicationBufferTooSmall ->
      FStar.Classical.exists_elim False #nat #(fun k -> k > capacity /\ inner_type plain k 23uy) ()
        (fun k -> unique_inner_type plain n k 21uy 23uy)
  | UnexpectedInnerContentType ->
      let unexpected (k:nat) (t:U8.t) = t <> 21uy /\ t <> 23uy /\ inner_type plain k t in
      FStar.Classical.exists_elim False #nat #(fun k -> exists (t:U8.t). unexpected k t) ()
        (fun k -> FStar.Classical.exists_elim False #U8.t #(unexpected k) ()
          (fun t -> unique_inner_type plain n k 21uy t))
  | _ -> ()

#push-options "--split_queries always --z3rlimit 500"
private let classified_inner_alert (before after:HS.mem) (st:stb) (wire:Spec.bytes)
    (len:nat{17 <= len /\ len <= 16640 /\ 5 + len <= S.length wire})
    (plain:Spec.bytes{S.length plain = len - 16})
    (out:ibuf{B.length out >= 24}) (app:ibuf) (res:resb)
  : Lemma
      (requires read_record_ready before st /\ incoming_plaintext before st wire len == Some plain /\
        inner_type plain 2 21uy /\ application_record_result before after st wire 23uy len out app res /\
        U32.v (B.get after res 3) <= 2)
      (ensures B.get after res 3 == 2ul) =
  let no_delivery () : Lemma (requires B.get after res 3 == 0ul) (ensures False) =
    unique_inner_type plain 2 (U32.v (B.get after res 2)) 21uy 23uy in
  FStar.Classical.move_requires no_delivery ();
  let no_rejection () : Lemma (requires B.get after res 3 == 1ul) (ensures False) =
    let written = U32.v (B.get after res 1) in
    let cap = B.length app in
    let before_state = B.as_seq before st in
    let after_state = B.as_seq after st in
    let output = B.as_seq after out in
    let rejected = rejected_application_record before st after_state wire 23uy len cap output written in
    reveal_opaque (`%rejected_application_record) rejected;
    let cause (reason:application_rejection_reason) =
      exists (opened:state_bytes). application_rejection_cause before st wire 23uy len cap reason /\
        application_rejection_effect before_state opened after_state output written reason in
    FStar.Classical.exists_elim False #application_rejection_reason #cause ()
      (fun reason ->
        FStar.Classical.exists_elim False #state_bytes
          #(fun opened -> application_rejection_cause before st wire 23uy len cap reason /\
            application_rejection_effect before_state opened after_state output written reason) ()
          (fun _ -> inner_alert_excludes_rejection plain 2 cap reason)) in
  FStar.Classical.move_requires no_rejection ()
#pop-options

#push-options "--split_queries always --z3rlimit 500"
private let observe_peer_close (before after:HS.mem) (st:stb)
    (inp:ibuf) (out:ibuf{B.length out >= 24}) (app:ibuf) (res:resb) (model:handshake_model)
  : Lemma
      (requires
        (let state = B.as_seq before st in
         application_state state model /\ sequence_in_range (client_sequence state) /\
         record_backend_available model.suite /\ modeled_peer_close model (client_sequence state) (B.as_seq before inp)) /\
        application_input_result before after st inp out app res /\ U32.v (B.get after res 3) <= 2)
      (ensures
        (let wire = B.as_seq before inp in
         5 <= S.length wire /\ U32.v (B.get after res 0) == 5 + read_be16 wire 3) /\
        B.get after res 3 == 2ul /\ B.get after res 1 == 0ul /\ B.get after res 2 == 0ul /\
        B.as_seq after app == B.as_seq before app /\
        application_record_step model (B.as_seq before st) (B.as_seq after st) ClientToServer) =
  let old = B.as_seq before st in
  let state = B.as_seq after st in
  let wire = B.as_seq before inp in
  let len = read_be16 wire 3 in
  let seq = client_sequence old in
  S.lemma_index_slice old 180 188 0;
  S.lemma_index_slice old 180 188 1;
  assert (read_record_ready before st);
  assert (incoming_plaintext before st wire len == open_at_sequence model.suite model.client_application seq wire len);
  (match open_at_sequence model.suite model.client_application seq wire len with
   | None -> ()
   | Some plain -> classified_inner_alert before after st wire len plain out app res);
  preserved_state_slice old state 180 188 136 168;
  preserved_state_slice old state 180 188 168 180;
  preserved_state_slice old state 180 188 188 220;
  preserved_state_slice old state 180 188 220 232;
  preserved_state_slice old state 180 188 232 240;
  advance_sequence seq (client_sequence state)
#pop-options

noextract let protected_application_alert (model:handshake_model) (sequence:record_sequence) (level desc:U8.t)
    : wire:Spec.bytes{S.length wire = 24} =
  let header = Spec.record_header 19 in
  S.append header (Spec.record_encrypt (Spec.record_alg_for model.suite) (epoch_key model.suite model.server_application)
    (Spec.record_nonce (Spec.traffic_iv model.server_application) sequence) header
    (S.append (S.seq_of_list [level; desc]) (S.create 1 21uy)))

noextract let protected_close_reply (model:handshake_model) (sequence:record_sequence)
    : wire:Spec.bytes{S.length wire = 24} =
  protected_application_alert model sequence 1uy 0uy

(* A protected alert uses the next server application sequence. *)
noextract let application_alert_step (model:handshake_model) (before after:state_bytes)
    (level desc:U8.t) (alert:Spec.bytes) : prop =
  let sequence = server_sequence before in
  application_state before model /\ application_state after model /\
  (S.length alert == 24 <==>
    write_sequence_in_range model.suite sequence /\ record_backend_available model.suite) /\
  (if S.length alert = 0 then alert == S.empty /\ after == before
   else alert == protected_application_alert model sequence level desc /\
     application_record_step model before after ServerToClient)

noextract let close_notify_step (model:handshake_model) (before after:state_bytes)
    (alert:Spec.bytes) : prop =
  application_alert_step model before after 1uy 0uy alert

#push-options "--split_queries always --z3rlimit 400"
let certify_application_alert (model:handshake_model) (before after:state_bytes) (level desc:U8.t)
    (out:Spec.bytes{S.length out >= 24}) (written:nat{written <= 24})
  : Lemma
      (requires application_state before model /\ alert_state_output before after level desc out written)
      (ensures application_alert_step model before after level desc (S.slice out 0 written)) =
  S.lemma_len_slice out 0 written;
  if written = 0 then S.slice_is_empty out 0
  else begin
    assert (outgoing_state_record before 21uy (S.seq_of_list [level; desc]) ==
      protected_application_alert model (server_sequence before) level desc);
    sent_record_advances_epoch before after model
  end
#pop-options

noextract
val send_close_notify :
  st:stb -> out:ibuf{B.length out >= 24} -> model:handshake_model ->
  Stack (written:U32.t{U32.v written <= 24})
    (requires fun h ->
      B.live h st /\ B.live h out /\ B.disjoint st out /\
      application_state (B.as_seq h st) model)
    (ensures fun before written after ->
      B.modifies (B.loc_union (B.loc_buffer out) (B.loc_buffer st)) before after /\
      close_notify_step model (B.as_seq before st) (B.as_seq after st)
        (S.slice (B.as_seq after out) 0 (U32.v written)))
let send_close_notify st out model =
  let before = get () in
  let written = close_notify st out in
  let after = get () in
  certify_application_alert model (B.as_seq before st) (B.as_seq after st) 1uy 0uy
    (B.as_seq after out) (U32.v written);
  written

private let close_reply_from_step (model:handshake_model) (before after:state_bytes)
    (output:Spec.bytes{S.length output >= 24}) (written:nat{written <= 24})
  : Lemma
      (requires record_backend_available model.suite /\
        close_notify_step model before after (S.slice output 0 written))
      (ensures
        (let sequence = server_sequence before in
         (written == 24 <==> write_sequence_in_range model.suite sequence) /\
         (if written = 0 then after == before
          else written == 24 /\ S.slice output 0 24 == protected_close_reply model sequence /\
            application_record_step model before after ServerToClient))) =
  let alert = S.slice output 0 written in
  S.lemma_len_slice output 0 written;
  if written <> 0 then assert (alert == protected_close_reply model (server_sequence before))

noextract let completed_close_exchange (before after:HS.mem) (st:stb) (tr:trb)
    (inp out app:ibuf) (res:resb) (model:handshake_model) (written:nat) : prop =
  (let wire = B.as_seq before inp in
   5 <= S.length wire /\ U32.v (B.get after res 0) == 5 + read_be16 wire 3) /\
  B.get after res 3 == 2ul /\ B.get after res 1 == 0ul /\ B.get after res 2 == 0ul /\
  B.as_seq after app == B.as_seq before app /\ B.as_seq after tr == B.as_seq before tr /\
  (exists (received:HS.mem).
    application_record_step model (B.as_seq before st) (B.as_seq received st) ClientToServer /\
    (let receive_state = B.as_seq received st in
     let sequence = server_sequence receive_state in
     (written == 24 <==> write_sequence_in_range model.suite sequence) /\
     (if written = 0 then B.as_seq after st == receive_state
      else written == 24 /\ 24 <= B.length out /\
        S.slice (B.as_seq after out) 0 24 == protected_close_reply model sequence /\
        application_record_step model receive_state (B.as_seq after st) ServerToClient)))

noextract
val close_application :
     st:stb -> tr:trb
  -> chain:ibuf -> clen:U32.t{U32.v clen = B.length chain /\ U32.v clen <= 12000}
  -> pkey:ibuf{B.length pkey = 32} -> rnd:ibuf{B.length rnd = 96}
  -> inp:ibuf -> inlen:U32.t{U32.v inlen = B.length inp}
  -> out:ibuf{B.length out = 20480} -> app:ibuf -> appcap:U32.t{U32.v appcap = B.length app}
  -> res:resb -> model:handshake_model
  -> Stack U32.t
     (requires fun h -> input_buffers h st tr chain pkey rnd inp out app res /\
       (let state = B.as_seq h st in
        application_state state model /\ sequence_in_range (client_sequence state) /\
        record_backend_available model.suite /\ modeled_peer_close model (client_sequence state) (B.as_seq h inp)))
     (ensures fun h0 n h1 -> B.modifies (input_writes st tr out app res) h0 h1 /\
       completed_close_exchange h0 h1 st tr inp out app res model (U32.v n))

#push-options "--split_queries always --z3rlimit 500"
let close_application st tr chain clen pkey rnd inp inlen out app appcap res model =
  let before = get () in
  input st tr chain clen pkey rnd inp inlen out app appcap res;
  let received = get () in
  observe_peer_close before received st inp out app res model;
  let n = send_close_notify st out model in
  let after = get () in
  let writes = input_writes st tr out app res in
  let seal_writes = B.loc_union (B.loc_buffer out) (B.loc_buffer st) in
  B.modifies_buffer_elim app seal_writes received after;
  B.modifies_buffer_elim res seal_writes received after;
  B.modifies_buffer_elim tr seal_writes received after;
  B.modifies_loc_includes writes received after seal_writes;
  B.modifies_trans_linear writes writes before received after;
  let report () : Lemma (completed_close_exchange before after st tr inp out app res model (U32.v n)) =
    close_reply_from_step model (B.as_seq received st) (B.as_seq after st) (B.as_seq after out) (U32.v n);
    FStar.Classical.exists_intro
      (fun h ->
        application_record_step model (B.as_seq before st) (B.as_seq h st) ClientToServer /\
        (let receive_state = B.as_seq h st in
         let sequence = server_sequence receive_state in
         (U32.v n == 24 <==> write_sequence_in_range model.suite sequence) /\
         (if n = 0ul then B.as_seq after st == receive_state
          else U32.v n == 24 /\ 24 <= B.length out /\
            S.slice (B.as_seq after out) 0 24 == protected_close_reply model sequence /\
            application_record_step model receive_state (B.as_seq after st) ServerToClient)))
      received in
  report ();
  n
#pop-options

(* Derive the peer's keys using its own scalar and the ServerHello bytes on
   the wire. The transcript includes the flight the peer opened and checked. *)
type peer_traffic = {
  peer_client_handshake: traffic_secret;
  peer_client_application: traffic_secret;
  peer_server_application: traffic_secret;
}

noextract let peer_server_hello (wire:Spec.bytes)
    : GTot (option (hello:Spec.bytes{90 <= S.length hello /\ S.length hello <= 122})) =
  if S.length wire < 5 then None
  else
    let len = read_be16 wire 3 in
    if S.index wire 0 = 22uy && 90 <= len && len <= 122 && 5 + len <= S.length wire then
      Some (S.slice wire 5 (5 + len))
    else None

noextract let derive_peer_traffic (scalar:traffic_secret)
    (client:Spec.bytes{S.length client <= 4100}) (wire:Spec.bytes)
    (transcript:Spec.bytes{S.length transcript <= 20480}) : GTot (option peer_traffic) =
  match peer_server_hello wire with
  | None -> None
  | Some server ->
      let len = S.length server in
      let share = S.slice server (len - 32) len in
      let shared = Spec.x25519_shared scalar share in
      let handshake = Spec.handshake_secret shared in
      let hello_hash = Spec.sha256 (S.append client server) in
      let master = Spec.master_secret handshake in
      let transcript_hash = Spec.sha256 transcript in
      Some {
        peer_client_handshake = Spec.derive_secret handshake (Spec.lit_bytes "c hs traffic") hello_hash;
        peer_client_application = Spec.derive_secret master (Spec.lit_bytes "c ap traffic") transcript_hash;
        peer_server_application = Spec.derive_secret master (Spec.lit_bytes "s ap traffic") transcript_hash;
      }

private let encoded_u16 (n:nat{n < 65536}) : Lemma (read_be16 (Spec.u16_be n) 0 == n) =
  let hi = U8.uint_to_t (n / 256) in
  let lo = U8.uint_to_t (n % 256) in
  S.lemma_seq_of_list_cons hi [lo];
  S.lemma_seq_of_list_cons lo []

#push-options "--split_queries always --z3rlimit 500"
private let peer_hello_from_flight
    (server:Spec.bytes{90 <= S.length server /\ S.length server <= 122})
    (ccs:bool) (rest:Spec.bytes)
  : Lemma (peer_server_hello (S.append (Spec.server_hello_records server ccs) rest) == Some server) =
  let len = S.length server in
  let first = S.append (S.create 1 22uy) (Spec.u16_be 771) in
  let hdr = S.append first (Spec.u16_be len) in
  let plaintext = S.append hdr server in
  let records = Spec.server_hello_records server ccs in
  let wire = S.append records rest in
  reveal_opaque (`%Spec.server_hello_records) records;
  if ccs then begin
    let kind = S.create 1 20uy in
    let version = Spec.u16_be 771 in
    let size = Spec.u16_be 1 in
    let payload = S.create 1 1uy in
    S.append_assoc plaintext kind version;
    S.append_assoc plaintext (S.append kind version) size;
    S.append_assoc plaintext (S.append (S.append kind version) size) payload;
    Tls.Flight.split_serialized records plaintext (S.append (S.append (S.append kind version) size) payload)
  end else S.lemma_eq_intro (S.slice records 0 (5 + len)) plaintext;
  Tls.Flight.split_serialized wire records rest;
  S.slice_slice wire 0 (S.length records) 0 (5 + len);
  Tls.Flight.split_serialized plaintext hdr server;
  S.slice_slice wire 0 (5 + len) 5 (5 + len);
  S.slice_slice wire 0 (5 + len) 0 5;
  Tls.Flight.split_serialized hdr first (Spec.u16_be len);
  S.slice_slice wire 0 5 3 5;
  S.lemma_index_slice wire 3 5 0;
  S.lemma_index_slice wire 3 5 1;
  encoded_u16 len;
  assert (S.index wire 0 == 22uy)

private let server_hello_share (random:traffic_secret) (sid:Spec.bytes{S.length sid <= 32})
    (suite:nat{suite < 65536}) (share:traffic_secret)
    : Lemma (let server = Spec.server_hello random sid suite share in
      S.slice server (S.length server - 32) (S.length server) == share) =
  let hello = Spec.server_hello random sid suite share in
  reveal_opaque (`%Spec.server_hello) hello;
  reveal_opaque (`%Spec.server_hello_for_group) (Spec.server_hello_for_group random sid suite 29 share);
  S.lemma_eq_intro (S.slice hello (S.length hello - 32) (S.length hello)) share

let record_round_trip (suite:negotiated_suite)
    (key:Spec.bytes{S.length key = Spec.record_key_len (Spec.record_alg_for suite)})
    (nonce:Spec.bytes{S.length nonce = 12}) (aad:Spec.bytes{S.length aad = 5})
    (plain:Spec.bytes{S.length plain <= 16624})
  : Lemma (let alg = Spec.record_alg_for suite in
    Spec.record_decrypt alg key nonce aad (Spec.record_encrypt alg key nonce aad plain) == Some plain) =
  let alg = Spec.record_alg_for suite in
  let cipher = Spec.record_encrypt alg key nonce aad plain in
  if suite = 3uy then begin
    assert (alg == Spec.ChaCha20Poly1305);
    Tls.ChaChaRoundTrip.opens_own_seal key nonce aad plain;
    assert (Spec.record_decrypt alg key nonce aad cipher == Some plain)
  end
  else begin
    assert (suite == 1uy /\ alg == Spec.Aes128Gcm);
    reveal_opaque (`%Spec.record_encrypt) cipher;
    reveal_opaque (`%Spec.record_decrypt) (Spec.record_decrypt alg key nonce aad cipher);
    Tls.AesGcm.opens_own_seal key nonce aad plain;
    assert (Spec.record_decrypt alg key nonce aad cipher == Some plain)
  end

private let peer_server_handshake_secret (scalar:traffic_secret)
    (client:Spec.bytes{S.length client <= 4100}) (server:Spec.bytes{32 <= S.length server /\ S.length server <= 122})
    : GTot traffic_secret =
  let len = S.length server in
  let share = S.slice server (len - 32) len in
  let hs = Spec.handshake_secret (Spec.x25519_shared scalar share) in
  Spec.derive_secret hs (Spec.lit_bytes "s hs traffic") (Spec.sha256 (S.append client server))

noextract let peer_server_finished_matches (scalar:traffic_secret)
    (client:Spec.bytes{S.length client <= 4100}) (wire:Spec.bytes)
    (transcript:Tls.PeerFinished.transcript) : prop =
  match peer_server_hello wire with
  | None -> False
  | Some server ->
      Tls.PeerFinished.server_finished_matches (peer_server_handshake_secret scalar client server)
        transcript (S.length client + S.length server)

(* The supported server flight has one protected handshake record, following
   the clear ServerHello and its optional compatibility record. *)
noextract let peer_open_server_transcript (suite:negotiated_suite) (scalar:traffic_secret)
    (client:Spec.bytes{S.length client <= 4100}) (wire:Spec.bytes)
    : GTot (result:option Tls.PeerFinished.transcript{
      match result with
      | None -> True
      | Some messages -> peer_server_finished_matches scalar client wire messages}) =
  match peer_server_hello wire with
  | None -> None
  | Some server ->
      let len = S.length server in
      let start = 5 + len + (if len > 90 then 6 else 0) in
      if start + 5 > S.length wire then None
      else
        let protected = S.slice wire start (S.length wire) in
        let size = read_be16 protected 3 in
        if S.index protected 0 <> 23uy || size < 17 || size > 16640 ||
           5 + size <> S.length protected then None
        else
          let hello = S.append client server in
          let secret = peer_server_handshake_secret scalar client server in
          match open_at_sequence suite secret sequence_zero protected size with
          | None -> None
          | Some inner ->
              let last = S.length inner - 1 in
              if S.index inner last = 22uy && S.length hello + last <= 20480 then begin
                let messages = S.append hello (S.slice inner 0 last) in
                Tls.PeerFinished.check_server_finished_exact secret messages (S.length hello);
                if Tls.PeerFinished.check_server_finished secret messages (S.length hello) then Some messages
                else None
              end
              else None

let modeled_record_opens_at_sequence (suite:negotiated_suite) (secret:traffic_secret)
    (sequence:record_sequence)
    (plain:Spec.bytes{1 <= S.length plain /\ S.length plain <= 16624})
  : Lemma
      (ensures
        (let len = S.length plain + 16 in
         let hdr = Spec.record_header len in
         let cipher = Spec.record_encrypt (Spec.record_alg_for suite) (epoch_key suite secret)
           (Spec.record_nonce (Spec.traffic_iv secret) sequence) hdr plain in
         let wire = S.append hdr cipher in
         S.index wire 0 == 23uy /\ read_be16 wire 3 == len /\
         open_at_sequence suite secret sequence wire len == Some plain)) =
  let len = S.length plain + 16 in
  let hdr = Spec.record_header len in
  let cipher = Spec.record_encrypt (Spec.record_alg_for suite) (epoch_key suite secret)
    (Spec.record_nonce (Spec.traffic_iv secret) sequence) hdr plain in
  let wire = S.append hdr cipher in
  Tls.Flight.split_serialized wire hdr cipher;
  Tls.Flight.split_serialized hdr (S.append (S.create 1 23uy) (Spec.u16_be 771)) (Spec.u16_be len);
  S.lemma_index_slice wire 0 5 0;
  S.lemma_index_slice wire 0 5 3;
  S.lemma_index_slice wire 0 5 4;
  S.lemma_index_slice hdr 3 5 0;
  S.lemma_index_slice hdr 3 5 1;
  encoded_u16 len;
  record_round_trip suite (epoch_key suite secret)
    (Spec.record_nonce (Spec.traffic_iv secret) sequence) hdr plain;
  assert (open_at_sequence suite secret sequence wire len == Some plain)

private let peer_matches_flight
    (client:Spec.bytes{4 <= S.length client /\ S.length client <= 4100})
    (scalar:traffic_secret) (rnd:Spec.bytes{S.length rnd = 96}) (alpn:bool)
    (chain:Spec.bytes{S.length chain <= 12000}) (key:traffic_secret)
    (m:hello_material) (suite:negotiated_suite) (model:handshake_model)
  : Lemma
      (requires m.public_share == Spec.x25519_public (ephemeral_scalar rnd) /\
        m.shared_secret == Spec.x25519_shared scalar m.public_share /\
        model_flight client rnd alpn chain key m suite == Some model)
      (ensures derive_peer_traffic scalar client model.server_wire model.server_transcript ==
        Some { peer_client_handshake = model.client_handshake;
               peer_client_application = model.client_application;
               peer_server_application = model.server_application } /\
        peer_open_server_transcript suite scalar client model.server_wire == Some model.server_transcript) =
  let server = Spec.server_hello (S.slice rnd 0 32) m.session_id m.cipher_suite m.public_share in
  let hello = S.append client server in
  match Spec.flight_signature hello alpn chain key rnd with
  | None -> ()
  | Some signature ->
      let hs = Spec.handshake_secret m.shared_secret in
      let shs = Spec.derive_secret hs (Spec.lit_bytes "s hs traffic") (Spec.sha256 hello) in
      bound_server_flight hello shs alpn chain signature;
      let plain = Spec.server_flight hello shs alpn chain signature in
      let header = Spec.record_header (S.length plain + 17) in
      let encrypted = Spec.record_encrypt (Spec.record_alg_for suite) (epoch_key suite shs)
        (Spec.record_nonce (Spec.traffic_iv shs) (S.create 8 0uy)) header (S.append plain (S.create 1 22uy)) in
      peer_hello_from_flight server (S.length m.session_id > 0) (S.append header encrypted);
      server_hello_share (S.slice rnd 0 32) m.session_id m.cipher_suite m.public_share;
      let records = Spec.server_hello_records server (S.length m.session_id > 0) in
      let protected = S.append header encrypted in
      Tls.Flight.split_serialized model.server_wire records protected;
      let inner = S.append plain (S.create 1 22uy) in
      modeled_record_opens_at_sequence suite shs sequence_zero inner;
      Tls.Flight.split_serialized inner plain (S.create 1 22uy);
      S.lemma_index_app2 plain (S.create 1 22uy) (S.length plain);
      Tls.PeerFinished.verifies_emitted_finished hello shs alpn chain signature

let honest_peer_traffic
    (client:Spec.bytes{4 <= S.length client /\ S.length client <= 4100})
    (scalar:traffic_secret) (aes:bool) (chain:Spec.bytes{S.length chain <= 12000})
    (key:traffic_secret) (rnd:Spec.bytes{S.length rnd = 96}) (model:handshake_model)
  : Lemma
      (requires modeled_handshake client aes chain key rnd == Some model /\
        selected_peer_share (S.slice client 4 (S.length client)) == Some (Spec.x25519_public scalar))
      (ensures derive_peer_traffic scalar client model.server_wire model.server_transcript ==
        Some { peer_client_handshake = model.client_handshake;
               peer_client_application = model.client_application;
               peer_server_application = model.server_application } /\
        peer_open_server_transcript model.suite scalar client model.server_wire == Some model.server_transcript) =
  Tls.X25519Group.shared_secrets_agree scalar (ephemeral_scalar rnd);
  let body = S.slice client 4 (S.length client) in
  let suite = H.client_suite body aes in
  assert (S.length body >= 35 /\ (suite = 1 \/ suite = 3));
  let sid_len = U8.v (S.index body 34) in
  let material = {
    session_id = S.slice body 35 (35 + sid_len);
    cipher_suite = 4864 + suite;
    public_share = Spec.x25519_public (ephemeral_scalar rnd);
    shared_secret = Spec.x25519_shared scalar (Spec.x25519_public (ephemeral_scalar rnd));
  } in
  peer_matches_flight client scalar rnd (H.client_extensions body).http11 chain key material
    (U8.uint_to_t suite) model
#pop-options

noextract let peer_finished_inner (secret:traffic_secret)
    (transcript:Spec.bytes{S.length transcript <= 20480})
    : body:Spec.bytes{S.length body = 37} =
  S.append (Spec.finished_message (Spec.finished_verify secret (Spec.sha256 transcript)))
    (S.create 1 22uy)

noextract let peer_finished_wire (suite:negotiated_suite) (secret:traffic_secret)
    (transcript:Spec.bytes{S.length transcript <= 20480}) : wire:Spec.bytes{S.length wire = 58} =
  let aad = Spec.record_header 53 in
  S.append aad (Spec.record_encrypt (Spec.record_alg_for suite) (epoch_key suite secret)
    (Spec.record_nonce (Spec.traffic_iv secret) sequence_zero) aad (peer_finished_inner secret transcript))

#push-options "--split_queries always --z3rlimit 500"
let generated_client_finished (model:handshake_model)
  : Lemma
      (ensures modeled_client_finished model
        (peer_finished_wire model.suite model.client_handshake model.server_transcript)) =
  let suite = model.suite in
  let secret = model.client_handshake in
  let transcript = model.server_transcript in
  let verify_data = Spec.finished_verify secret (Spec.sha256 transcript) in
  let msg = Spec.finished_message verify_data in
  let inner = peer_finished_inner secret transcript in
  modeled_record_opens_at_sequence suite secret sequence_zero inner;
  reveal_opaque (`%Spec.finished_message) msg;
  let header = Spec.handshake_header 20uy 32 in
  Tls.Flight.split_serialized inner msg (S.create 1 22uy);
  Tls.Flight.split_serialized msg header verify_data;
  S.slice_slice inner 0 36 0 4;
  S.slice_slice inner 0 36 4 36;
  assert (Spec.u24_be 32 == S.seq_of_list [0uy; 0uy; 32uy]);
  S.lemma_index_slice inner 0 4 0;
  S.lemma_index_slice inner 0 4 1;
  S.lemma_index_slice inner 0 4 2;
  S.lemma_index_slice inner 0 4 3;
  assert (S.index inner 0 == 20uy /\ read_be24 inner 1 == 32);
  assert (inner_type inner 36 22uy)
#pop-options

noextract let peer_finished_from_flight (suite:negotiated_suite) (scalar:traffic_secret)
    (client:Spec.bytes{S.length client <= 4100}) (wire:Spec.bytes)
    : GTot (option (finished:Spec.bytes{S.length finished = 58})) =
  match peer_open_server_transcript suite scalar client wire with
  | None -> None
  | Some transcript ->
      match derive_peer_traffic scalar client wire transcript with
      | None -> None
      | Some keys -> Some (peer_finished_wire suite keys.peer_client_handshake transcript)

let honest_peer_finished
    (client:Spec.bytes{4 <= S.length client /\ S.length client <= 4100})
    (scalar:traffic_secret) (aes:bool) (chain:Spec.bytes{S.length chain <= 12000})
    (key:traffic_secret) (rnd:Spec.bytes{S.length rnd = 96}) (model:handshake_model)
  : Lemma
      (requires modeled_handshake client aes chain key rnd == Some model /\
        selected_peer_share (S.slice client 4 (S.length client)) == Some (Spec.x25519_public scalar))
      (ensures (match peer_finished_from_flight model.suite scalar client model.server_wire with
        | None -> False
        | Some finished -> modeled_client_finished model finished)) =
  honest_peer_traffic client scalar aes chain key rnd model;
  generated_client_finished model

noextract let peer_checks_certificate_verify (point:Tls.PeerCertificate.public_point)
    (client:Spec.bytes{S.length client <= 4100}) (wire:Spec.bytes)
    (transcript:Tls.PeerFinished.transcript) : GTot bool =
  match peer_server_hello wire with
  | None -> false
  | Some server ->
      let start = S.length client + S.length server in
      start <= S.length transcript && Tls.PeerCertificate.check_server_cv point transcript start

noextract let peer_certificate_entries (client:Spec.bytes{S.length client <= 4100})
    (wire:Spec.bytes) (transcript:Tls.PeerFinished.transcript) : GTot (option Tls.PeerFinished.transcript) =
  match peer_server_hello wire with
  | None -> None
  | Some server ->
      let start = S.length client + S.length server in
      if start <= S.length transcript then Tls.PeerCredential.read_certificate_entries transcript start else None

(* The caller supplies the peer's trusted leaf point. The two checks share
   the transcript opened from the received wire. *)
private noextract let peer_finished_after_open (suite:negotiated_suite) (scalar:traffic_secret)
    (client:Spec.bytes{S.length client <= 4100}) (wire:Spec.bytes)
    (transcript:Tls.PeerFinished.transcript) (point:Tls.PeerCertificate.public_point)
    : GTot (option (finished:Spec.bytes{S.length finished = 58})) =
  if peer_checks_certificate_verify point client wire transcript then
    match derive_peer_traffic scalar client wire transcript with
    | None -> None
    | Some keys -> Some (peer_finished_wire suite keys.peer_client_handshake transcript)
  else None

noextract let peer_finished_with_verified_signature (suite:negotiated_suite) (scalar:traffic_secret)
    (client:Spec.bytes{S.length client <= 4100}) (wire:Spec.bytes)
    (point:Tls.PeerCertificate.public_point)
    : GTot (option (finished:Spec.bytes{S.length finished = 58})) =
  match peer_open_server_transcript suite scalar client wire with
  | None -> None
  | Some transcript -> peer_finished_after_open suite scalar client wire transcript point

let peer_finished_requires_server_checks (suite:negotiated_suite) (scalar:traffic_secret)
    (client:Spec.bytes{S.length client <= 4100}) (wire:Spec.bytes)
    (point:Tls.PeerCertificate.public_point) (finished:Spec.bytes{S.length finished = 58})
  : Lemma
      (requires peer_finished_with_verified_signature suite scalar client wire point == Some finished)
      (ensures (match peer_open_server_transcript suite scalar client wire with
        | None -> False
        | Some transcript ->
            peer_server_finished_matches scalar client wire transcript /\
            peer_checks_certificate_verify point client wire transcript)) =
  match peer_open_server_transcript suite scalar client wire with
  | None -> ()
  | Some transcript -> ()

let honest_peer_finished_with_verified_signature
    (client:Spec.bytes{4 <= S.length client /\ S.length client <= 4100})
    (scalar:traffic_secret) (aes:bool) (chain:Spec.bytes{S.length chain <= 12000})
    (key:traffic_secret) (rnd:Spec.bytes{S.length rnd = 96}) (model:handshake_model)
    (point:Tls.PeerCertificate.public_point)
  : Lemma
      (requires modeled_handshake client aes chain key rnd == Some model /\
        selected_peer_share (S.slice client 4 (S.length client)) == Some (Spec.x25519_public scalar) /\
        peer_checks_certificate_verify point client model.server_wire model.server_transcript)
      (ensures (match peer_finished_with_verified_signature model.suite scalar client model.server_wire point with
        | None -> False
        | Some finished -> modeled_client_finished model finished)) =
  honest_peer_traffic client scalar aes chain key rnd model;
  generated_client_finished model

#push-options "--split_queries always --z3rlimit 500"
private let matching_key_accepts_model_flight
    (client:Spec.bytes{S.length client <= 4100}) (rnd:Spec.bytes{S.length rnd = 96})
    (alpn:bool) (chain:Spec.bytes{S.length chain <= 12000}) (key:traffic_secret)
    (material:hello_material) (suite:negotiated_suite) (model:handshake_model)
    (point:Tls.PeerCertificate.public_point)
  : Lemma
      (requires model_flight client rnd alpn chain key material suite == Some model /\
        Tls.PeerCertificate.matches_signing_key point key)
      (ensures peer_checks_certificate_verify point client model.server_wire model.server_transcript /\
        peer_certificate_entries client model.server_wire model.server_transcript == Some chain) =
  let server = Spec.server_hello (S.slice rnd 0 32) material.session_id material.cipher_suite material.public_share in
  let hello = S.append client server in
  match Spec.flight_signature hello alpn chain key rnd with
  | None -> ()
  | Some signature ->
      let hs = Spec.handshake_secret material.shared_secret in
      let shs = Spec.derive_secret hs (Spec.lit_bytes "s hs traffic") (Spec.sha256 hello) in
      bound_server_flight hello shs alpn chain signature;
      let plain = Spec.server_flight hello shs alpn chain signature in
      let header = Spec.record_header (S.length plain + 17) in
      let encrypted = Spec.record_encrypt (Spec.record_alg_for suite) (epoch_key suite shs)
        (Spec.record_nonce (Spec.traffic_iv shs) sequence_zero) header (S.append plain (S.create 1 22uy)) in
      peer_hello_from_flight server (S.length material.session_id > 0) (S.append header encrypted);
      Tls.PeerCertificate.signed_flight_verifies point hello shs alpn chain key rnd signature;
      Tls.PeerCredential.reads_emitted_certificate_entries hello shs alpn chain signature

let honest_peer_finished_with_matching_key
    (client:Spec.bytes{4 <= S.length client /\ S.length client <= 4100})
    (scalar:traffic_secret) (aes:bool) (chain:Spec.bytes{S.length chain <= 12000})
    (key:traffic_secret) (rnd:Spec.bytes{S.length rnd = 96}) (model:handshake_model)
    (point:Tls.PeerCertificate.public_point)
  : Lemma
      (requires modeled_handshake client aes chain key rnd == Some model /\
        selected_peer_share (S.slice client 4 (S.length client)) == Some (Spec.x25519_public scalar) /\
        Tls.PeerCertificate.matches_signing_key point key)
      (ensures peer_certificate_entries client model.server_wire model.server_transcript == Some chain /\
        (match peer_finished_with_verified_signature model.suite scalar client model.server_wire point with
        | None -> False
        | Some finished -> modeled_client_finished model finished)) =
  let body = S.slice client 4 (S.length client) in
  let suite = H.client_suite body aes in
  assert (S.length body >= 35 /\ (suite = 1 \/ suite = 3));
  let sid_len = U8.v (S.index body 34) in
  let material = {
    session_id = S.slice body 35 (35 + sid_len);
    cipher_suite = 4864 + suite;
    public_share = Spec.x25519_public (ephemeral_scalar rnd);
    shared_secret = Spec.x25519_shared (ephemeral_scalar rnd) (Spec.x25519_public scalar);
  } in
  matching_key_accepts_model_flight client rnd (H.client_extensions body).http11 chain key material
    (U8.uint_to_t suite) model point;
  honest_peer_finished_with_verified_signature client scalar aes chain key rnd model point
#pop-options

noextract let peer_finished_with_authorized_certificate (suite:negotiated_suite) (scalar:traffic_secret)
    (client:Spec.bytes{S.length client <= 4100}) (wire:Spec.bytes) (policy:Tls.PeerCredential.certificate_policy)
    : GTot (option (finished:Spec.bytes{S.length finished = 58})) =
  match peer_open_server_transcript suite scalar client wire with
  | None -> None
  | Some transcript ->
      match peer_certificate_entries client wire transcript with
      | None -> None
      | Some entries ->
          match Tls.PeerCredential.authorized_leaf_key policy entries with
          | None -> None
          | Some point -> peer_finished_after_open suite scalar client wire transcript point

#push-options "--split_queries always --z3rlimit 500"
let peer_finished_requires_authorized_certificate (suite:negotiated_suite) (scalar:traffic_secret)
    (client:Spec.bytes{S.length client <= 4100}) (wire:Spec.bytes) (policy:Tls.PeerCredential.certificate_policy)
    (finished:Spec.bytes{S.length finished = 58})
  : Lemma
      (requires peer_finished_with_authorized_certificate suite scalar client wire policy == Some finished)
      (ensures exists (transcript entries:Tls.PeerFinished.transcript) (point:Tls.PeerCertificate.public_point).
        peer_open_server_transcript suite scalar client wire == Some transcript /\
        peer_certificate_entries client wire transcript == Some entries /\
        Tls.PeerCredential.authorizes_leaf_key policy entries point /\
        peer_server_finished_matches scalar client wire transcript /\
        peer_checks_certificate_verify point client wire transcript /\
        peer_finished_with_verified_signature suite scalar client wire point == Some finished) =
  let accepts transcript entries point =
    peer_open_server_transcript suite scalar client wire == Some transcript /\
    peer_certificate_entries client wire transcript == Some entries /\
    Tls.PeerCredential.authorizes_leaf_key policy entries point /\
    peer_server_finished_matches scalar client wire transcript /\
    peer_checks_certificate_verify point client wire transcript /\
    peer_finished_with_verified_signature suite scalar client wire point == Some finished in
  match peer_open_server_transcript suite scalar client wire with
  | None -> ()
  | Some transcript ->
      match peer_certificate_entries client wire transcript with
      | None -> ()
      | Some entries ->
          match Tls.PeerCredential.authorized_leaf_key policy entries with
          | None -> ()
          | Some point ->
              Tls.PeerCredential.authorized_leaf_key_exact policy entries point;
              peer_finished_requires_server_checks suite scalar client wire point finished;
              FStar.Classical.exists_intro (accepts transcript entries) point;
              FStar.Classical.exists_intro (fun entries -> exists point. accepts transcript entries point) entries;
              FStar.Classical.exists_intro (fun transcript -> exists entries point. accepts transcript entries point) transcript

let honest_peer_finished_with_authorized_credential
    (client:Spec.bytes{4 <= S.length client /\ S.length client <= 4100})
    (scalar:traffic_secret) (aes:bool) (chain:Spec.bytes{S.length chain <= 12000})
    (key:traffic_secret) (rnd:Spec.bytes{S.length rnd = 96}) (model:handshake_model)
    (policy:Tls.PeerCredential.certificate_policy)
  : Lemma
      (requires modeled_handshake client aes chain key rnd == Some model /\
        selected_peer_share (S.slice client 4 (S.length client)) == Some (Spec.x25519_public scalar) /\
        Tls.PeerCredential.policy_accepts_startup_credential policy chain key)
      (ensures (match peer_finished_with_authorized_certificate model.suite scalar client model.server_wire policy with
        | None -> False
        | Some finished -> modeled_client_finished model finished)) =
  Tls.PeerCredential.authorized_startup_leaf_matches_key policy chain key;
  match Tls.PeerCredential.authorized_leaf_key policy chain with
  | None -> ()
  | Some point ->
      honest_peer_traffic client scalar aes chain key rnd model;
      honest_peer_finished_with_matching_key client scalar aes chain key rnd model point
#pop-options
