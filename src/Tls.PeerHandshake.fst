module Tls.PeerHandshake

open FStar.HyperStack.ST
module B = LowStar.Buffer
module S = FStar.Seq
module U8 = FStar.UInt8
module U32 = FStar.UInt32
module Spec = Tls.Spec
module Trace = Tls.Trace
module Credential = Tls.PeerCredential
open Tls.Util
open Tls.State
open Tls.Server
open Tls.Conn

#set-options "--fuel 1 --ifuel 1 --split_queries always --z3rlimit 400"

noextract let carries_authorized_finished (model:Trace.handshake_model) (scalar:Trace.traffic_secret)
    (hello fin:Spec.bytes) (policy:Credential.certificate_policy) : prop =
  5 <= S.length hello /\
  (let len = read_be16 hello 3 in
   4 <= len /\ len <= 4100 /\ 5 + len <= S.length hello /\
   (let client = S.slice hello 5 (5 + len) in
    selected_peer_share (S.slice client 4 len) == Some (Spec.x25519_public scalar) /\
    58 <= S.length fin /\
    Trace.peer_finished_with_authorized_certificate model.suite scalar client model.server_wire policy ==
      Some (S.slice fin 0 58)))

private let client_finished_prefix (model:Trace.handshake_model) (prefix wire:Spec.bytes)
  : Lemma
      (requires Trace.modeled_client_finished model prefix /\ S.length prefix <= S.length wire /\
        prefix == S.slice wire 0 (S.length prefix))
      (ensures Trace.modeled_client_finished model wire) =
  let limit = S.length prefix in
  let len = read_be16 prefix 3 in
  S.lemma_index_slice wire 0 limit 0;
  S.lemma_index_slice wire 0 limit 3;
  S.lemma_index_slice wire 0 limit 4;
  S.slice_slice wire 0 limit 0 5;
  S.slice_slice wire 0 limit 5 (5 + len)

private let authorized_finished_opens (model:Trace.handshake_model) (scalar:Trace.traffic_secret)
    (aes:bool) (hello fin:Spec.bytes) (chain:Spec.bytes{S.length chain <= 12000})
    (key:Trace.traffic_secret) (rnd:Spec.bytes{S.length rnd = 96}) (policy:Credential.certificate_policy)
  : Lemma
      (requires Trace.supported_client_record aes hello chain key rnd model /\
        Credential.policy_accepts_startup_credential policy chain key /\
        carries_authorized_finished model scalar hello fin policy)
      (ensures Trace.modeled_client_finished model fin) =
  let client = S.slice hello 5 (5 + read_be16 hello 3) in
  Trace.honest_peer_finished_with_authorized_credential client scalar aes chain key rnd model policy;
  client_finished_prefix model (S.slice fin 0 58) fin

(* The caller supplies the peer's produced Finished in the leading 58 bytes
   of the second input buffer. The public trace permits subsequent bytes. *)
noextract
val complete_handshake_with_authorized_peer :
     st:stb -> tr:trb -> aes_ok:U8.t
  -> chain:ibuf -> clen:U32.t{U32.v clen = B.length chain /\ U32.v clen <= 12000}
  -> pkey:ibuf{B.length pkey = 32} -> rnd:ibuf{B.length rnd = 96}
  -> hello:ibuf -> hello_len:U32.t{U32.v hello_len = B.length hello}
  -> fin:ibuf -> fin_len:U32.t{U32.v fin_len = B.length fin}
  -> out:ibuf{B.length out = 20480} -> app:ibuf -> appcap:U32.t{U32.v appcap = B.length app}
  -> res:resb -> model:Trace.handshake_model
  -> scalar:Trace.traffic_secret -> policy:Credential.certificate_policy
  -> Stack unit
     (requires fun h ->
       input_buffers h st tr chain pkey rnd hello out app res /\
       input_buffers h st tr chain pkey rnd fin out app res /\
       Trace.supported_client_record (aes_ok = 1uy) (B.as_seq h hello)
         (B.as_seq h chain) (B.as_seq h pkey) (B.as_seq h rnd) model /\
       Credential.policy_accepts_startup_credential policy (B.as_seq h chain) (B.as_seq h pkey) /\
       carries_authorized_finished model scalar (B.as_seq h hello) (B.as_seq h fin) policy)
     (ensures fun h0 _ h1 ->
       B.modifies (B.loc_union (B.loc_union (B.loc_buffer st) (B.loc_buffer tr))
         (B.loc_union (B.loc_union (B.loc_buffer app) (B.loc_buffer out)) (B.loc_buffer res))) h0 h1 /\
       Trace.completed_handshake_trace h0 h1 st tr hello fin out res model)
let complete_handshake_with_authorized_peer
    st tr aes_ok chain clen pkey rnd hello hello_len fin fin_len out app appcap res model scalar policy =
  let h = get () in
  authorized_finished_opens model scalar (aes_ok = 1uy) (B.as_seq h hello) (B.as_seq h fin)
    (B.as_seq h chain) (B.as_seq h pkey) (B.as_seq h rnd) policy;
  Trace.complete_handshake st tr aes_ok chain clen pkey rnd hello hello_len fin fin_len out app appcap res model

(* Startup binds the credential's AES bit to the initialized native
   backend. The negotiated backend then suffices throughout the record
   history without a new availability premise at each modeled state. *)
let application_history_keeps_configured_backend
    (client:Spec.bytes{4 <= S.length client /\ S.length client <= 4100})
    (aes:bool) (chain:Spec.bytes{S.length chain <= 12000}) (key:Trace.traffic_secret)
    (rnd:Spec.bytes{S.length rnd = 96}) (model:Trace.handshake_model)
    (#state:state_bytes) (#reads #writes:nat) (history:Trace.application_history model state reads writes)
  : Lemma
      (requires Trace.modeled_handshake client aes chain key rnd == Some model /\
        (aes ==> EverCrypt.AEAD.aes128gcm_available ()))
      (ensures Tls.Crypto.record_backend_available (S.index state (U32.v o_suite))) =
  Trace.modeled_handshake_uses_configured_backend client aes chain key rnd model;
  Trace.application_history_counts model history
