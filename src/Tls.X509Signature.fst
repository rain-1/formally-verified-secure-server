module Tls.X509Signature

module S = FStar.Seq
module Spec = Tls.Spec
module Frame = Tls.PeerFinished
module TLV = Tls.CertificateDer
module Signature = Tls.Der
module Leaf = Tls.X509Leaf
module Peer = Tls.PeerCertificate
module Credential = Tls.PeerCredential
module P256 = Spec.P256
module Hash = Spec.Hash.Definitions

#set-options "--fuel 1 --ifuel 1 --split_queries always --z3rlimit 400"

(* ecdsa-with-SHA256 ObjectIdentifier, with absent parameters (RFC 5758). *)
private let ecdsa_sha256_algorithm : Spec.bytes =
  S.seq_of_list [0x06uy; 0x08uy; 0x2auy; 0x86uy; 0x48uy; 0xceuy;
    0x3duy; 0x04uy; 0x03uy; 0x02uy]

private let has_ecdsa_sha256_algorithm (tbs:Frame.transcript) : GTot bool =
  match Leaf.after_version tbs with
  | None -> false
  | Some fields ->
      match TLV.take_tlv fields 0x02uy with
      | None -> false
      | Some (_, after_serial) ->
          match TLV.take_tlv after_serial 0x30uy with
          | None -> false
          | Some (algorithm, _) -> S.eq algorithm ecdsa_sha256_algorithm

private let decode_signature_bits (bits:Frame.transcript) : GTot (option Signature.raw_signature) =
  if S.length bits < 2 || S.index bits 0 <> 0uy then None
  else Signature.decode_signature (S.slice bits 1 (S.length bits))

type signed_certificate = {
  encoded_tbs: Frame.transcript;
  tbs_contents: Frame.transcript;
  signature: Signature.raw_signature;
}

noextract let reads_signed_certificate (certificate:Frame.transcript) (signed:signed_certificate) : prop =
  match TLV.take_tlv certificate 0x30uy with
  | None -> False
  | Some (body, tail) ->
      S.length tail == 0 /\
      (match TLV.take_tlv body 0x30uy with
       | None -> False
       | Some (tbs, remainder) ->
           S.length remainder <= S.length body /\
           signed.encoded_tbs == S.slice body 0 (S.length body - S.length remainder) /\
           signed.tbs_contents == tbs /\ has_ecdsa_sha256_algorithm tbs /\
           (match TLV.take_tlv remainder 0x30uy with
            | None -> False
            | Some (algorithm, signature_field) ->
                algorithm == ecdsa_sha256_algorithm /\
                (match TLV.take_tlv signature_field 0x03uy with
                 | None -> False
                 | Some (bits, trailing) ->
                     S.length trailing == 0 /\ decode_signature_bits bits == Some signed.signature)))

noextract let read_signed_certificate (certificate:Frame.transcript)
  : GTot (result:option signed_certificate{match result with
      | None -> True
      | Some signed -> reads_signed_certificate certificate signed}) =
  match TLV.take_tlv certificate 0x30uy with
  | None -> None
  | Some (body, tail) ->
      if S.length tail <> 0 then None else
      match TLV.take_encoded_tlv body 0x30uy with
      | None -> None
      | Some (encoded_tbs, tbs, remainder) ->
          if not (has_ecdsa_sha256_algorithm tbs) then None else
          match TLV.take_tlv remainder 0x30uy with
          | None -> None
          | Some (algorithm, signature_field) ->
              if not (S.eq algorithm ecdsa_sha256_algorithm) then None else
              match TLV.take_tlv signature_field 0x03uy with
              | None -> None
              | Some (bits, trailing) ->
                  if S.length trailing <> 0 then None else
                  match decode_signature_bits bits with
                  | None -> None
                  | Some signature -> Some { encoded_tbs; tbs_contents = tbs; signature }

let read_signed_certificate_exact (certificate:Frame.transcript) (signed:signed_certificate)
  : Lemma (read_signed_certificate certificate == Some signed <==>
      reads_signed_certificate certificate signed) =
  match TLV.take_tlv certificate 0x30uy with
  | None -> ()
  | Some (body, tail) ->
      if S.length tail = 0 then
        match TLV.take_encoded_tlv body 0x30uy with
        | None -> ()
        | Some (_, tbs, remainder) ->
            if has_ecdsa_sha256_algorithm tbs then
              match TLV.take_tlv remainder 0x30uy with
              | None -> ()
              | Some (algorithm, signature_field) ->
                  if S.eq algorithm ecdsa_sha256_algorithm then
                    match TLV.take_tlv signature_field 0x03uy with
                    | None -> ()
                    | Some (bits, trailing) ->
                        if S.length trailing = 0 then
                          match decode_signature_bits bits with
                          | None -> ()
                          | Some _ -> ()

#push-options "--fuel 2"
let signed_subject_key_is_from_tbs (certificate:Frame.transcript) (signed:signed_certificate)
  : Lemma
      (requires reads_signed_certificate certificate signed)
      (ensures Leaf.certificate_p256_point certificate == Leaf.tbs_p256_point signed.tbs_contents) =
  (match TLV.take_tlv certificate 0x30uy with
   | None -> ()
   | Some (body, _) ->
       match TLV.take_tlv body 0x30uy with
       | None -> ()
       | Some (_, remainder) ->
           match TLV.take_tlv remainder 0x30uy with
           | None -> ()
           | Some (_, signature_field) ->
               match TLV.take_tlv signature_field 0x03uy with
               | None -> ()
               | Some _ -> assert (Leaf.certificate_tbs certificate == Some signed.tbs_contents));
  Leaf.certificate_point_from_tbs certificate signed.tbs_contents
#pop-options

noextract let issuer_verifies (issuer:Peer.public_point) (signed:signed_certificate) : GTot bool =
  let tbs = signed.encoded_tbs in
  let signature = signed.signature in
  P256.ecdsa_verification_agile (P256.Hash Hash.SHA2_256) (S.length tbs)
    (Spec.lift tbs) (Spec.lift issuer)
    (Spec.lift (S.slice signature 0 32)) (Spec.lift (S.slice signature 32 64))

noextract let verify_issuer_signature (certificate:Frame.transcript) (issuer:Peer.public_point) : GTot bool =
  match read_signed_certificate certificate with
  | None -> false
  | Some signed -> P256.validate_public_key (Spec.lift issuer) && issuer_verifies issuer signed

let issuer_verification_binds_certificate_bytes (certificate:Frame.transcript)
    (issuer:Peer.public_point)
  : Lemma
      (requires verify_issuer_signature certificate issuer)
      (ensures P256.validate_public_key (Spec.lift issuer) /\
        (exists (signed:signed_certificate).
          reads_signed_certificate certificate signed /\ issuer_verifies issuer signed)) =
  match read_signed_certificate certificate with
  | None -> ()
  | Some signed ->
      FStar.Classical.exists_intro
        (fun signed -> reads_signed_certificate certificate signed /\ issuer_verifies issuer signed)
        signed

noextract let verify_leaf_issuer_signature (entries:Frame.transcript) (issuer:Peer.public_point)
  : GTot bool =
  match Leaf.first_certificate_entry entries with
  | None -> false
  | Some leaf -> verify_issuer_signature leaf issuer

let leaf_issuer_verification_binds_received_bytes (entries:Frame.transcript) (issuer:Peer.public_point)
  : Lemma
      (requires verify_leaf_issuer_signature entries issuer)
      (ensures P256.validate_public_key (Spec.lift issuer) /\
        (exists (leaf:Frame.transcript).
          Leaf.first_certificate_entry entries == Some leaf /\
          (exists (signed:signed_certificate).
            reads_signed_certificate leaf signed /\ issuer_verifies issuer signed))) =
  match Leaf.first_certificate_entry entries with
  | None -> ()
  | Some leaf ->
      issuer_verification_binds_certificate_bytes leaf issuer;
      FStar.Classical.exists_intro
        (fun leaf -> Leaf.first_certificate_entry entries == Some leaf /\
          (exists (signed:signed_certificate).
            reads_signed_certificate leaf signed /\ issuer_verifies issuer signed))
        leaf

private let certificate_issuer_key (entry:Leaf.certificate_entry) : GTot (option Peer.public_point) =
  match Leaf.certificate_p256_point entry.Leaf.certificate with
  | None -> None
  | Some encoded -> Credential.decode_leaf_point encoded

(* Signature evidence for an ordered path with an externally supplied anchor key. *)
noextract type path_signatures (anchor:Peer.public_point) : list Leaf.certificate_entry -> Type =
  | SignedByAnchor :
      last:Leaf.certificate_entry{verify_issuer_signature last.Leaf.certificate anchor} ->
      path_signatures anchor [last]
  | SignedByNext :
      first:Leaf.certificate_entry -> issuer:Leaf.certificate_entry -> rest:list Leaf.certificate_entry ->
      point:Peer.public_point{certificate_issuer_key issuer == Some point /\
        verify_issuer_signature first.Leaf.certificate point} ->
      path_signatures anchor (issuer :: rest) ->
      path_signatures anchor (first :: issuer :: rest)

noextract let rec check_path_signatures (anchor:Peer.public_point) (path:list Leaf.certificate_entry)
  : GTot (option (path_signatures anchor path)) (decreases path) =
  match path with
  | [] -> None
  | [last] ->
      if verify_issuer_signature last.Leaf.certificate anchor then Some (SignedByAnchor last)
      else None
  | first :: issuer :: rest ->
      match certificate_issuer_key issuer with
      | None -> None
      | Some point ->
          if not (verify_issuer_signature first.Leaf.certificate point) then None else
          match check_path_signatures anchor (issuer :: rest) with
          | None -> None
          | Some remaining -> Some (SignedByNext first issuer rest point remaining)

noextract let check_received_path_signatures (entries:Frame.transcript) (anchor:Peer.public_point)
  : GTot (option (path:list Leaf.certificate_entry{Leaf.read_certificate_list entries == Some path} &
      path_signatures anchor path)) =
  match Leaf.read_certificate_list entries with
  | None -> None
  | Some path ->
      match check_path_signatures anchor path with
      | None -> None
      | Some verified -> Some (| path, verified |)
