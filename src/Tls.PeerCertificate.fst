module Tls.PeerCertificate

module S = FStar.Seq
module U8 = FStar.UInt8
module P256 = Spec.P256
module HD = Spec.Hash.Definitions
module Spec = Tls.Spec
module Frame = Tls.PeerFinished
module Der = Tls.Der
open Tls.Util

#set-options "--fuel 1 --ifuel 1 --z3rlimit 400 --split_queries always"

type signed_input = b:Spec.bytes{S.length b == 130}
type public_point = b:Spec.bytes{S.length b == 64}

private let read_signature (wire:Frame.transcript) (start:nat)
    (stop:nat{start + 4 <= stop /\ stop <= S.length wire})
  : GTot (option (signed_input & Der.raw_signature)) =
  if start + 8 > stop || read_be16 wire (start + 4) <> 1027 ||
     start + 8 + read_be16 wire (start + 6) <> stop then None
  else
    match Der.decode_signature (S.slice wire (start + 8) stop) with
    | None -> None
    | Some raw -> Some (Spec.server_cv_input (Spec.sha256 (S.slice wire 0 start)), raw)

noextract let read_server_cv (wire:Frame.transcript) (after_hello:nat{after_hello <= S.length wire})
  : GTot (option (signed_input & Der.raw_signature)) =
  match Frame.next_message wire after_hello 8uy with
  | None -> None
  | Some extensions ->
      match Frame.next_message wire extensions 11uy with
      | None -> None
      | Some cert ->
          match Frame.next_message wire cert 15uy with
          | None -> None
          | Some stop -> read_signature wire cert stop

private let encoded_u16 (n:nat{n < 65536}) : Lemma (read_be16 (Spec.u16_be n) 0 == n) =
  let hi = U8.uint_to_t (n / 256) in
  let lo = U8.uint_to_t (n % 256) in
  S.lemma_seq_of_list_cons hi [lo];
  S.lemma_seq_of_list_cons lo []

private let read_u16_slice (wire:Spec.bytes) (start:nat{start + 2 <= S.length wire})
  : Lemma (read_be16 wire start == read_be16 (S.slice wire start (start + 2)) 0) =
  S.lemma_index_slice wire start (start + 2) 0;
  S.lemma_index_slice wire start (start + 2) 1

private let reads_emitted_signature (wire:Frame.transcript) (prefix:Spec.bytes)
    (raw:Der.raw_signature) (stop:nat{S.length prefix + 8 <= stop /\ stop <= S.length wire})
  : Lemma
      (requires
        S.slice wire 0 (S.length prefix) == prefix /\
        S.slice wire (S.length prefix) stop ==
          Spec.certificate_verify_message (Spec.der_p256_signature raw))
      (ensures read_signature wire (S.length prefix) stop ==
        Some (Spec.server_cv_input (Spec.sha256 prefix), raw)) =
  let start = S.length prefix in
  let signature = Spec.der_p256_signature raw in
  let len = S.length signature in
  let cv = Spec.certificate_verify_message signature in
  let header = Spec.handshake_header 15uy (4 + len) in
  let scheme = Spec.u16_be 1027 in
  let size = Spec.u16_be len in
  let fields = S.append header scheme in
  let framed = S.append fields size in
  reveal_opaque (`%Spec.certificate_verify_message) cv;
  Tls.Flight.split_serialized cv framed signature;
  Tls.Flight.split_serialized framed fields size;
  Tls.Flight.split_serialized fields header scheme;
  S.slice_slice cv 0 8 6 8;
  S.slice_slice cv 0 8 0 6;
  S.slice_slice cv 0 6 4 6;
  S.slice_slice wire start stop 4 6;
  S.slice_slice wire start stop 6 8;
  S.slice_slice wire start stop 8 (stop - start);
  read_u16_slice wire (start + 4);
  read_u16_slice wire (start + 6);
  encoded_u16 1027;
  encoded_u16 len;
  Der.signature_round_trip raw

let reads_emitted_certificate_verify (hello:Frame.transcript) (secret:Frame.secret) (alpn:bool)
    (chain:Spec.bytes{S.length chain <= 12000}) (raw:Der.raw_signature)
  : Lemma
      (requires S.length
        (S.append hello (Spec.server_flight hello secret alpn chain (Spec.der_p256_signature raw))) <= 20480)
      (ensures (
        let prefix = S.append (S.append hello (Spec.encrypted_extensions alpn)) (Spec.certificate_message chain) in
        let wire = S.append hello (Spec.server_flight hello secret alpn chain (Spec.der_p256_signature raw)) in
        read_server_cv wire (S.length hello) == Some (Spec.server_cv_input (Spec.sha256 prefix), raw))) =
  let signature = Spec.der_p256_signature raw in
  let prefix = S.append (S.append hello (Spec.encrypted_extensions alpn)) (Spec.certificate_message chain) in
  let wire = S.append hello (Spec.server_flight hello secret alpn chain signature) in
  Frame.verifies_emitted_finished hello secret alpn chain signature;
  reads_emitted_signature wire prefix raw (S.length prefix + 8 + S.length signature)

noextract let verifies_signature (point:public_point) (message:signed_input) (raw:Der.raw_signature)
  : GTot bool =
  P256.ecdsa_verification_agile (P256.Hash HD.SHA2_256) (S.length message)
    (Spec.lift message) (Spec.lift point) (Spec.lift (S.slice raw 0 32)) (Spec.lift (S.slice raw 32 64))

noextract let matches_signing_key (point:public_point) (key:Frame.secret) : prop =
  P256.secret_to_public (Spec.lift key) == Some (Spec.lift point)

private let generated_signature_verifies (point:public_point) (message:signed_input)
    (key nonce:Frame.secret) (raw:Der.raw_signature)
  : Lemma
      (requires matches_signing_key point key /\ Spec.p256_sign_sha256 message key nonce == Some raw)
      (ensures verifies_signature point message raw) =
  let algorithm = P256.Hash HD.SHA2_256 in
  let lifted = Spec.lift message in
  reveal_opaque (`%Spec.p256_sign_sha256) (Spec.p256_sign_sha256 message key nonce);
  match P256.ecdsa_signature_agile algorithm (S.length message) lifted (Spec.lift key) (Spec.lift nonce) with
  | None -> ()
  | Some signature ->
      assert (raw == Spec.unlift signature);
      Tls.Credentials.lift_unlift signature;
      assert (Spec.lift raw == signature);
      Tls.ByteSequence.lift_slice raw 0 32;
      Tls.ByteSequence.lift_slice raw 32 64;
      assert (Lib.Sequence.sub signature 0 32 == Spec.lift (S.slice raw 0 32));
      assert (Lib.Sequence.sub signature 32 32 == Spec.lift (S.slice raw 32 64));
      Tls.P256Signing.agile_signature_verifies algorithm (S.length message) lifted
        (Spec.lift key) (Spec.lift nonce) (Spec.lift point) signature

noextract let check_server_cv (point:public_point) (wire:Frame.transcript)
    (after_hello:nat{after_hello <= S.length wire}) : GTot bool =
  match read_server_cv wire after_hello with
  | None -> false
  | Some (message, raw) -> verifies_signature point message raw

let emitted_cv_checks_signer_output (point:public_point) (hello:Frame.transcript)
    (secret:Frame.secret) (alpn:bool) (chain:Spec.bytes{S.length chain <= 12000})
    (raw:Der.raw_signature)
  : Lemma
      (requires S.length
        (S.append hello (Spec.server_flight hello secret alpn chain (Spec.der_p256_signature raw))) <= 20480)
      (ensures (
        let prefix = S.append (S.append hello (Spec.encrypted_extensions alpn)) (Spec.certificate_message chain) in
        let wire = S.append hello (Spec.server_flight hello secret alpn chain (Spec.der_p256_signature raw)) in
        check_server_cv point wire (S.length hello) ==
          verifies_signature point (Spec.server_cv_input (Spec.sha256 prefix)) raw)) =
  reads_emitted_certificate_verify hello secret alpn chain raw

let signed_flight_checks_signature (point:public_point) (hello:Frame.transcript)
    (secret:Frame.secret) (alpn:bool) (chain:Spec.bytes{S.length chain <= 12000})
    (key:Frame.secret) (random:Spec.bytes{S.length random == 96})
    (signature:Spec.bytes{8 <= S.length signature /\ S.length signature <= 72})
  : Lemma
      (requires Spec.flight_signature hello alpn chain key random == Some signature /\
        S.length (S.append hello (Spec.server_flight hello secret alpn chain signature)) <= 20480)
      (ensures (
        let prefix = S.append (S.append hello (Spec.encrypted_extensions alpn)) (Spec.certificate_message chain) in
        let input = Spec.server_cv_input (Spec.sha256 prefix) in
        let wire = S.append hello (Spec.server_flight hello secret alpn chain signature) in
        match Spec.p256_sign_sha256 input key (Spec.certificate_signing_nonce random) with
        | None -> False
        | Some raw ->
            read_server_cv wire (S.length hello) == Some (input, raw) /\
            check_server_cv point wire (S.length hello) == verifies_signature point input raw)) =
  let extensions = Spec.encrypted_extensions alpn in
  let certificate = Spec.certificate_message chain in
  let prefix = S.append (S.append hello extensions) certificate in
  let input = Spec.server_cv_input (Spec.sha256 prefix) in
  S.append_assoc hello extensions certificate;
  match Spec.p256_sign_sha256 input key (Spec.certificate_signing_nonce random) with
  | None -> ()
  | Some raw ->
      assert (Spec.der_p256_signature raw == signature);
      emitted_cv_checks_signer_output point hello secret alpn chain raw;
      reads_emitted_certificate_verify hello secret alpn chain raw

let signed_flight_verifies (point:public_point) (hello:Frame.transcript)
    (secret:Frame.secret) (alpn:bool) (chain:Spec.bytes{S.length chain <= 12000})
    (key:Frame.secret) (random:Spec.bytes{S.length random == 96})
    (signature:Spec.bytes{8 <= S.length signature /\ S.length signature <= 72})
  : Lemma
      (requires matches_signing_key point key /\ Spec.flight_signature hello alpn chain key random == Some signature /\
        S.length (S.append hello (Spec.server_flight hello secret alpn chain signature)) <= 20480)
      (ensures check_server_cv point (S.append hello (Spec.server_flight hello secret alpn chain signature))
        (S.length hello)) =
  let prefix = S.append (S.append hello (Spec.encrypted_extensions alpn)) (Spec.certificate_message chain) in
  let message = Spec.server_cv_input (Spec.sha256 prefix) in
  let nonce = Spec.certificate_signing_nonce random in
  signed_flight_checks_signature point hello secret alpn chain key random signature;
  match Spec.p256_sign_sha256 message key nonce with
  | None -> ()
  | Some raw -> generated_signature_verifies point message key nonce raw
