module Tls.X509Leaf

module S = FStar.Seq
module U8 = FStar.UInt8
module Spec = Tls.Spec
module Frame = Tls.PeerFinished
module Der = Tls.CertificateDer
open Tls.Util

#set-options "--fuel 1 --ifuel 1 --z3rlimit 200 --split_queries always"

type certificate_entry = {
  certificate: Frame.transcript;
  extensions: Frame.transcript;
}

noextract let split_certificate_entry (entries:Frame.transcript)
  : GTot (option (entry:certificate_entry & rest:Frame.transcript{S.length rest < S.length entries})) =
  if S.length entries < 5 then None
  else
    let len = read_be24 entries 0 in
    let ext_start = 3 + len in
    if ext_start + 2 > S.length entries then None
    else
      let stop = ext_start + 2 + read_be16 entries ext_start in
      if stop > S.length entries then None
      else
        let entry = {
          certificate = S.slice entries 3 ext_start;
          extensions = S.slice entries (ext_start + 2) stop;
        } in
        Some (| entry, S.slice entries stop (S.length entries) |)

let certificate_entry_exact (entries:Frame.transcript) (entry:certificate_entry)
    (rest:Frame.transcript{S.length rest < S.length entries})
  : Lemma (split_certificate_entry entries == Some (| entry, rest |) <==>
      (5 <= S.length entries /\
       (let ext_start = 3 + read_be24 entries 0 in
        ext_start + 2 <= S.length entries /\
        (let stop = ext_start + 2 + read_be16 entries ext_start in
         stop <= S.length entries /\
         entry.certificate == S.slice entries 3 ext_start /\
         entry.extensions == S.slice entries (ext_start + 2) stop /\
         rest == S.slice entries stop (S.length entries))))) =
  ()

noextract let first_certificate_entry (entries:Frame.transcript) : GTot (option Frame.transcript) =
  match split_certificate_entry entries with
  | None -> None
  | Some (| first, _ |) -> Some first.certificate

#push-options "--fuel 2"
let first_certificate_entry_exact (entries certificate:Frame.transcript)
  : Lemma (first_certificate_entry entries == Some certificate <==>
      (5 <= S.length entries /\
       (let stop = 3 + read_be24 entries 0 in
        stop + 2 <= S.length entries /\
        stop + 2 + read_be16 entries stop <= S.length entries /\
        certificate == S.slice entries 3 stop))) =
  ()
#pop-options

(* The server's CertificateEntry list has a nonempty certificate in every entry.
   Extension contents are retained for subsequent validation. *)
noextract let rec read_certificate_list (entries:Frame.transcript)
  : GTot (option (list certificate_entry)) (decreases (S.length entries)) =
  if S.length entries = 0 then Some []
  else
    match split_certificate_entry entries with
    | None -> None
    | Some (| first, rest |) ->
        if S.length first.certificate = 0 then None
        else
          match read_certificate_list rest with
          | None -> None
          | Some chain -> Some (first :: chain)

let certificate_list_keeps_first_leaf (entries:Frame.transcript)
    (leaf:certificate_entry) (chain:list certificate_entry)
  : Lemma
      (requires read_certificate_list entries == Some (leaf :: chain))
      (ensures 0 < S.length leaf.certificate /\
        first_certificate_entry entries == Some leaf.certificate) =
  match split_certificate_entry entries with
  | None -> ()
  | Some (| _, rest |) ->
      (match read_certificate_list rest with | None -> () | Some _ -> ())

private let and_then (#a #b:Type) (input:option a) (next:a -> GTot (option b)) : GTot (option b) =
  match input with
  | None -> None
  | Some value -> next value

private let take_only (wire:Frame.transcript) (tag:U8.t) : GTot (option Frame.transcript) =
  match Der.take_tlv wire tag with
  | Some (value, rest) -> if S.length rest = 0 then Some value else None
  | None -> None

private let rec skip_fields (wire:Frame.transcript) (tags:list U8.t)
  : GTot (option Frame.transcript) (decreases tags) =
  match tags with
  | [] -> Some wire
  | tag :: remaining ->
      match Der.take_tlv wire tag with
      | None -> None
      | Some (_, rest) -> skip_fields rest remaining

noextract let certificate_tbs (der:Frame.transcript) : GTot (option Frame.transcript) =
  and_then (take_only der 0x30uy) (fun cert ->
    and_then (Der.take_tlv cert 0x30uy) (fun (tbs, remaining) ->
      and_then (Der.take_tlv remaining 0x30uy) (fun (_, signature) ->
        and_then (take_only signature 0x03uy) (fun _ -> Some tbs))))

noextract let after_version (tbs:Frame.transcript) : GTot (option Frame.transcript) =
  if S.length tbs <> 0 && S.index tbs 0 = 0xa0uy then
    and_then (Der.take_tlv tbs 0xa0uy) (fun (version, remaining) ->
      and_then (take_only version 0x02uy) (fun _ -> Some remaining))
  else Some tbs

noextract let tbs_validity (tbs:Frame.transcript) : GTot (option Frame.transcript) =
  and_then (after_version tbs) (fun fields ->
    and_then (skip_fields fields [0x02uy; 0x30uy; 0x30uy]) (fun validity ->
      and_then (Der.take_tlv validity 0x30uy) (fun (interval, _) -> Some interval)))

type certificate_names = {
  issuer_der: Frame.transcript;
  subject_der: Frame.transcript;
}

noextract let tbs_names (tbs:Frame.transcript) : GTot (option certificate_names) =
  and_then (after_version tbs) (fun fields ->
    and_then (skip_fields fields [0x02uy; 0x30uy]) (fun names ->
      and_then (Der.take_encoded_tlv names 0x30uy) (fun (issuer_der, issuer, after_issuer) ->
        if S.length issuer = 0 then None else
        and_then (skip_fields after_issuer [0x30uy]) (fun subject ->
          and_then (Der.take_encoded_tlv subject 0x30uy) (fun (subject_der, _, _) ->
            Some { issuer_der; subject_der })))))

noextract let tbs_spki_and_tail (tbs:Frame.transcript)
  : GTot (option (Frame.transcript & Frame.transcript)) =
  and_then (after_version tbs) (fun fields ->
    and_then (skip_fields fields [0x02uy; 0x30uy; 0x30uy; 0x30uy; 0x30uy]) (fun key_field ->
      Der.take_tlv key_field 0x30uy))

private let ec_public_key_oid : Spec.bytes = S.seq_of_list [0x2auy; 0x86uy; 0x48uy; 0xceuy; 0x3duy; 0x02uy; 0x01uy]
private let p256_oid : Spec.bytes = S.seq_of_list [0x2auy; 0x86uy; 0x48uy; 0xceuy; 0x3duy; 0x03uy; 0x01uy; 0x07uy]

type sec1_point = point:Spec.bytes{S.length point == 33 \/ S.length point == 65}

private let octet_aligned_point (bits:Frame.transcript) : GTot (option sec1_point) =
  if (S.length bits = 34 || S.length bits = 66) && S.index bits 0 = 0uy then
    Some (S.slice bits 1 (S.length bits))
  else None

private let p256_spki (spki:Frame.transcript) : GTot (option sec1_point) =
  and_then (Der.take_tlv spki 0x30uy) (fun (algorithm, key_field) ->
    and_then (Der.take_tlv algorithm 0x06uy) (fun (scheme, parameters) ->
      and_then (take_only parameters 0x06uy) (fun curve ->
        if S.eq scheme ec_public_key_oid && S.eq curve p256_oid then
          and_then (take_only key_field 0x03uy) octet_aligned_point
        else None)))

noextract let tbs_p256_point (tbs:Frame.transcript) : GTot (option sec1_point) =
  and_then (tbs_spki_and_tail tbs) (fun (spki, _) -> p256_spki spki)

noextract let certificate_p256_point (certificate:Frame.transcript) : GTot (option sec1_point) =
  and_then (certificate_tbs certificate) tbs_p256_point

let certificate_point_from_tbs (certificate tbs:Frame.transcript)
  : Lemma
      (requires certificate_tbs certificate == Some tbs)
      (ensures certificate_p256_point certificate == tbs_p256_point tbs) =
  ()

noextract let leaf_p256_point (entries:Frame.transcript) : GTot (option sec1_point) =
  and_then (first_certificate_entry entries) certificate_p256_point

let leaf_p256_point_exact (entries:Frame.transcript) (point:sec1_point)
  : Lemma (leaf_p256_point entries == Some point <==>
      (exists (certificate:Frame.transcript). first_certificate_entry entries == Some certificate /\
        certificate_p256_point certificate == Some point)) =
  let selected certificate = first_certificate_entry entries == Some certificate /\
    certificate_p256_point certificate == Some point in
  match first_certificate_entry entries with
  | None -> ()
  | Some certificate ->
      let sound () : Lemma (requires leaf_p256_point entries == Some point)
        (ensures exists certificate. selected certificate) =
        FStar.Classical.exists_intro selected certificate in
      FStar.Classical.move_requires sound ()
