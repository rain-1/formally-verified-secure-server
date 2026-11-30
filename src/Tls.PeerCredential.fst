module Tls.PeerCredential

module S = FStar.Seq
module Spec = Tls.Spec
module Frame = Tls.PeerFinished
module Leaf = Tls.X509Leaf
module Peer = Tls.PeerCertificate
module P256 = Spec.P256
module Bytes = Lib.ByteSequence
module Points = Tls.P256PointEncoding
open Tls.Util
open FStar.Mul

#set-options "--fuel 1 --ifuel 1 --split_queries always --z3rlimit 250"

private let certificate_entries_from_message (wire:Frame.transcript)
    (start:nat) (stop:nat{start + 4 <= stop /\ stop <= S.length wire})
  : GTot (option Frame.transcript) =
  if start + 8 > stop || S.index wire (start + 4) <> 0uy then None
  else if read_be24 wire (start + 5) <> stop - start - 8 then None
  else Some (S.slice wire (start + 8) stop)

noextract let read_certificate_entries (wire:Frame.transcript)
    (after_hello:nat{after_hello <= S.length wire}) : GTot (option Frame.transcript) =
  match Frame.next_message wire after_hello 8uy with
  | None -> None
  | Some start ->
      match Frame.next_message wire start 11uy with
      | None -> None
      | Some stop -> certificate_entries_from_message wire start stop

noextract let carries_certificate_entries (wire:Frame.transcript) (after_hello:nat)
    (start stop:nat) (entries:Frame.transcript) : prop =
  Frame.frame_at wire after_hello start 8uy /\ Frame.frame_at wire start stop 11uy /\
  start + 8 <= stop /\ stop <= S.length wire /\ S.index wire (start + 4) == 0uy /\
  read_be24 wire (start + 5) == stop - start - 8 /\ entries == S.slice wire (start + 8) stop

let read_certificate_entries_exact (wire:Frame.transcript) (after_hello:nat{after_hello <= S.length wire})
    (entries:Frame.transcript)
  : Lemma (read_certificate_entries wire after_hello == Some entries <==>
      (exists (start stop:nat). carries_certificate_entries wire after_hello start stop entries)) =
  let matches start stop = carries_certificate_entries wire after_hello start stop entries in
  let accepts = read_certificate_entries wire after_hello == Some entries in
  let sound () : Lemma (requires accepts) (ensures exists (start stop:nat). matches start stop) =
    match Frame.next_message wire after_hello 8uy with
    | None -> ()
    | Some start ->
        match Frame.next_message wire start 11uy with
        | None -> ()
        | Some stop ->
            Frame.message_boundary wire after_hello start 8uy;
            Frame.message_boundary wire start stop 11uy;
            FStar.Classical.exists_intro (matches start) stop;
            FStar.Classical.exists_intro (fun start -> exists stop. matches start stop) start in
  let complete () : Lemma (requires exists (start stop:nat). matches start stop) (ensures accepts) =
    FStar.Classical.exists_elim accepts #nat #(fun start -> exists stop. matches start stop) () (fun start ->
      FStar.Classical.exists_elim accepts #nat #(matches start) () (fun stop ->
        Frame.message_boundary wire after_hello start 8uy;
        Frame.message_boundary wire start stop 11uy)) in
  FStar.Classical.move_requires sound ();
  FStar.Classical.move_requires complete ()

private let parses_certificate_message (wire:Frame.transcript)
    (start:nat) (stop:nat{start + 4 <= stop /\ stop <= S.length wire})
    (chain:Spec.bytes{S.length chain <= 12000})
  : Lemma
      (requires S.slice wire start stop == Spec.certificate_message chain)
      (ensures certificate_entries_from_message wire start stop == Some chain) =
  let cert = Spec.certificate_message chain in
  let header = Spec.handshake_header 11uy (4 + S.length chain) in
  let context = S.create 1 0uy in
  let size = Spec.u24_be (S.length chain) in
  let prefix = S.append (S.append header context) size in
  reveal_opaque (`%Spec.certificate_message) cert;
  Tls.Flight.split_serialized cert prefix chain;
  Tls.Flight.split_serialized prefix (S.append header context) size;
  S.lemma_index_app2 header context 4;
  S.lemma_index_app1 (S.append header context) size 4;
  S.lemma_index_app1 prefix chain 4;
  S.lemma_index_slice wire start stop 4;
  S.slice_slice wire start stop 5 8;
  S.slice_slice cert 0 8 5 8;
  S.slice_slice wire start stop 8 (stop - start);
  S.lemma_index_slice wire (start + 5) (start + 8) 0;
  S.lemma_index_slice wire (start + 5) (start + 8) 1;
  S.lemma_index_slice wire (start + 5) (start + 8) 2;
  Tls.ByteSequence.encoded_u24 (S.length chain)

let reads_emitted_certificate_entries (hello:Frame.transcript) (secret:Frame.secret) (alpn:bool)
    (chain:Spec.bytes{S.length chain <= 12000})
    (signature:Spec.bytes{0 < S.length signature /\ S.length signature <= 74})
  : Lemma
      (requires S.length (S.append hello (Spec.server_flight hello secret alpn chain signature)) <= 20480)
      (ensures read_certificate_entries (S.append hello (Spec.server_flight hello secret alpn chain signature))
        (S.length hello) == Some chain) =
  let wire = S.append hello (Spec.server_flight hello secret alpn chain signature) in
  let prefix = S.append hello (Spec.encrypted_extensions alpn) in
  let cert = Spec.certificate_message chain in
  let stop = S.length prefix + S.length cert in
  Frame.verifies_emitted_finished hello secret alpn chain signature;
  Tls.Flight.split_serialized (S.append prefix cert) prefix cert;
  S.slice_slice wire 0 stop (S.length prefix) stop;
  parses_certificate_message wire (S.length prefix) stop chain

(* The decision receives the exact certificate list and the key selected from
   its leaf. Its trust policy supplies issuer, identity, validity and usage checks. *)
type certificate_policy = Frame.transcript -> Peer.public_point -> GTot bool

noextract let decode_leaf_point (encoded:Leaf.sec1_point)
  : GTot (result:option Peer.public_point{match result with
      | None -> True
      | Some point -> P256.validate_public_key (Spec.lift point)}) =
  let decoded =
    if S.length encoded = 33 then P256.pk_compressed_to_raw (Spec.lift encoded)
    else P256.pk_uncompressed_to_raw (Spec.lift encoded) in
  match decoded with
  | Some raw ->
      if P256.validate_public_key raw then begin
        Tls.Credentials.lift_unlift raw;
        Some (Spec.unlift raw)
      end else None
  | None -> None

noextract let authorized_leaf_key (policy:certificate_policy) (entries:Frame.transcript)
  : GTot (option Peer.public_point) =
  match Leaf.leaf_p256_point entries with
  | None -> None
  | Some encoded ->
      match decode_leaf_point encoded with
      | Some point -> if policy entries point then Some point else None
      | None -> None

noextract let authorizes_leaf_key (policy:certificate_policy) (entries:Frame.transcript)
    (point:Peer.public_point) : prop =
  policy entries point /\ P256.validate_public_key (Spec.lift point) /\
  (exists (encoded:Leaf.sec1_point). Leaf.leaf_p256_point entries == Some encoded /\
    decode_leaf_point encoded == Some point)

let authorized_leaf_key_exact (policy:certificate_policy) (entries:Frame.transcript) (point:Peer.public_point)
  : Lemma (authorized_leaf_key policy entries == Some point <==> authorizes_leaf_key policy entries point) =
  match Leaf.leaf_p256_point entries with
  | None -> ()
  | Some encoded ->
      let matches key = Leaf.leaf_p256_point entries == Some key /\ decode_leaf_point key == Some point in
      let sound () : Lemma (requires authorized_leaf_key policy entries == Some point)
        (ensures authorizes_leaf_key policy entries point) =
        FStar.Classical.exists_intro matches encoded in
      FStar.Classical.move_requires sound ()

private let derived_public_key_is_valid (key:Bytes.lbytes 32) (raw:Bytes.lbytes 64)
  : Lemma (requires P256.secret_to_public key == Some raw) (ensures P256.validate_public_key raw) =
  let d = Bytes.nat_from_bytes_be key in
  assert (0 < d /\ d < P256.order);
  let point = P256.point_mul_g d in
  assert (raw == P256.point_store point);
  Tls.P256Group.valid_multiple_is_finite d;
  Points.public_key_coordinate_round_trip point

let startup_matched_point_decodes_to_signing_key
    (key:Frame.secret) (encoded:Leaf.sec1_point) (raw:Bytes.lbytes 64)
  : Lemma
      (requires Tls.Credentials.matches_p256 key encoded /\ P256.secret_to_public (Spec.lift key) == Some raw)
      (ensures decode_leaf_point encoded == Some (Spec.unlift raw)) =
  derived_public_key_is_valid (Spec.lift key) raw;
  if S.length encoded = 33 then begin
    Tls.Credentials.lift_unlift (P256.pk_compressed_from_raw raw);
    Points.raw_compressed_round_trip raw
  end else begin
    Tls.Credentials.lift_unlift (P256.pk_uncompressed_from_raw raw);
    Points.raw_uncompressed_round_trip raw
  end

noextract let policy_accepts_startup_credential (policy:certificate_policy) (entries:Frame.transcript)
    (key:Frame.secret) : prop =
  (match Leaf.leaf_p256_point entries with
  | None -> False
  | Some encoded -> Tls.Credentials.matches_p256 key encoded) /\
  (match P256.secret_to_public (Spec.lift key) with
  | None -> False
  | Some raw -> policy entries (Spec.unlift raw))

let authorized_startup_leaf_matches_key (policy:certificate_policy) (entries:Frame.transcript) (key:Frame.secret)
  : Lemma
      (requires policy_accepts_startup_credential policy entries key)
      (ensures (match authorized_leaf_key policy entries with
        | None -> False
        | Some point -> Peer.matches_signing_key point key)) =
  match Leaf.leaf_p256_point entries, P256.secret_to_public (Spec.lift key) with
  | Some encoded, Some raw ->
      startup_matched_point_decodes_to_signing_key key encoded raw;
      Tls.Credentials.lift_unlift raw
  | _ -> ()
