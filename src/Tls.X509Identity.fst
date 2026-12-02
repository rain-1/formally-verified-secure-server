module Tls.X509Identity

module S = FStar.Seq
module U8 = FStar.UInt8
module Frame = Tls.PeerFinished
module TLV = Tls.CertificateDer
module Extension = Tls.X509Extensions

#set-options "--fuel 1 --ifuel 1 --split_queries always --z3rlimit 400"

private let ascii_alphanumeric (octet:U8.t) : bool =
  let n = U8.v octet in
  (48 <= n && n <= 57) || (65 <= n && n <= 90) || (97 <= n && n <= 122)

private let rec end_of_label (name:Frame.transcript)
    (start:nat{start <= S.length name})
  : GTot (stop:nat{start <= stop /\ stop <= S.length name /\
      (stop < S.length name ==> S.index name stop == 0x2euy) /\
      (forall (i:nat{start <= i /\ i < stop}). S.index name i <> 0x2euy)})
    (decreases (S.length name - start)) =
  if start = S.length name || S.index name start = 0x2euy then start
  else end_of_label name (start + 1)

private let rec label_characters (name:Frame.transcript) (stop:nat{stop <= S.length name})
    (at:nat{at <= stop})
  : GTot bool (decreases (stop - at)) =
  if at = stop then true
  else
    let octet = S.index name at in
    (ascii_alphanumeric octet || octet = 0x2duy) && label_characters name stop (at + 1)

private let rec valid_labels (name:Frame.transcript) (start:nat{start <= S.length name})
  : GTot bool (decreases (S.length name - start)) =
  let stop = end_of_label name start in
  start < stop && stop - start <= 63 &&
  ascii_alphanumeric (S.index name start) && ascii_alphanumeric (S.index name (stop - 1)) &&
  label_characters name stop start &&
  (stop = S.length name || valid_labels name (stop + 1))

noextract let dns_name (name:Frame.transcript) : GTot bool =
  S.length name <= 253 && valid_labels name 0

noextract type reference_identity =
  | DnsName : name:Frame.transcript{dns_name name} -> reference_identity
  | IpAddress : address:Frame.transcript{S.length address == 4 \/ S.length address == 16} ->
      reference_identity

private let ascii_fold (octet:U8.t) : nat =
  let n = U8.v octet in
  if 65 <= n && n <= 90 then n + 32 else n

private let rec ascii_case_equal_from (left:Frame.transcript)
    (right:Frame.transcript{S.length right == S.length left}) (at:nat{at <= S.length left})
  : GTot bool (decreases (S.length left - at)) =
  if at = S.length left then true
  else ascii_fold (S.index left at) = ascii_fold (S.index right at) &&
    ascii_case_equal_from left right (at + 1)

private let ascii_case_equal (left right:Frame.transcript) : GTot bool =
  S.length left = S.length right && ascii_case_equal_from left right 0

private let wildcard_suffix (presented:Frame.transcript)
  : GTot (option (suffix:Frame.transcript{dns_name suffix})) =
  if S.length presented <= 253 && S.length presented > 2 &&
    S.index presented 0 = 0x2auy && S.index presented 1 = 0x2euy then
    let suffix = S.slice presented 2 (S.length presented) in
    if dns_name suffix then Some suffix else None
  else None

noextract let matches_dns_identifier (reference:Frame.transcript{dns_name reference})
    (presented:Frame.transcript) : GTot bool =
  match wildcard_suffix presented with
  | None -> dns_name presented && ascii_case_equal reference presented
  | Some suffix ->
      let first_end = end_of_label reference 0 in
      first_end < S.length reference &&
      ascii_case_equal (S.slice reference (first_end + 1) (S.length reference)) suffix

type general_name = {
  tag: U8.t;
  value: Frame.transcript;
}

private let recognized_general_name_tag (tag:U8.t) : bool =
  tag = 0xa0uy || tag = 0x81uy || tag = 0x82uy || tag = 0xa3uy ||
  tag = 0xa4uy || tag = 0xa5uy || tag = 0x86uy || tag = 0x87uy || tag = 0x88uy

private let rec read_general_names (wire:Frame.transcript)
  : GTot (option (list general_name)) (decreases (S.length wire)) =
  if S.length wire = 0 then Some []
  else
    let tag = S.index wire 0 in
    if not (recognized_general_name_tag tag) then None else
    match TLV.take_tlv wire tag with
    | None -> None
    | Some (value, remaining) ->
        if S.length remaining >= S.length wire then None else
        match read_general_names remaining with
        | None -> None
        | Some names -> Some ({ tag; value } :: names)

private let read_subject_alt_name (tbs:Frame.transcript) : GTot (option Extension.extension) =
  match Extension.read_extensions tbs with
  | None -> None
  | Some extensions -> Extension.find_extension extensions Extension.subject_alt_name_oid

private let decode_subject_alt_name (san:Extension.extension) : GTot (option (list general_name)) =
  match TLV.take_tlv san.Extension.value 0x30uy with
  | None -> None
  | Some (names, tail) ->
      if S.length names = 0 || S.length tail <> 0 then None else read_general_names names

noextract let subject_alt_names (tbs:Frame.transcript) : GTot (option (list general_name)) =
  match read_subject_alt_name tbs with
  | None -> None
  | Some san -> decode_subject_alt_name san

private let rec supported_critical_alt_names (names:list general_name)
  : GTot bool (decreases names) =
  match names with
  | [] -> true
  | name :: rest ->
      let supported =
        if name.tag = 0x82uy then dns_name name.value || Some? (wildcard_suffix name.value)
        else name.tag = 0x87uy && (S.length name.value = 4 || S.length name.value = 16) in
      supported && supported_critical_alt_names rest

noextract let subject_alt_name_is_supported (tbs:Frame.transcript) (subject_is_empty:bool)
  : GTot bool =
  match read_subject_alt_name tbs with
  | None -> false
  | Some san ->
      if san.Extension.critical then
        match decode_subject_alt_name san with
        | None -> false
        | Some names -> supported_critical_alt_names names
      else not subject_is_empty

noextract let general_name_matches (reference:reference_identity) (presented:general_name)
  : GTot bool =
  match reference with
  | DnsName name -> presented.tag = 0x82uy && matches_dns_identifier name presented.value
  | IpAddress address -> presented.tag = 0x87uy && S.eq address presented.value

private let rec matching_alt_name (reference:reference_identity) (names:list general_name)
  : GTot (option (name:general_name{List.Tot.memP name names /\ general_name_matches reference name}))
    (decreases names) =
  match names with
  | [] -> None
  | head :: rest ->
      if general_name_matches reference head then Some head
      else
        match matching_alt_name reference rest with
        | None -> None
        | Some name -> Some name

noextract let server_name_matches (tbs:Frame.transcript) (reference:reference_identity) : GTot bool =
  match subject_alt_names tbs with
  | None -> false
  | Some names -> Some? (matching_alt_name reference names)

let server_name_match_comes_from_san (tbs:Frame.transcript) (reference:reference_identity)
  : Lemma
      (requires server_name_matches tbs reference)
      (ensures exists (names:list general_name) (name:general_name).
        subject_alt_names tbs == Some names /\
        List.Tot.memP name names /\ general_name_matches reference name) =
  let matches names name = subject_alt_names tbs == Some names /\
    List.Tot.memP name names /\ general_name_matches reference name in
  match subject_alt_names tbs with
  | None -> ()
  | Some names ->
      match matching_alt_name reference names with
      | None -> ()
      | Some name ->
          FStar.Classical.exists_intro (matches names) name;
          FStar.Classical.exists_intro (fun names -> exists name. matches names name) names
