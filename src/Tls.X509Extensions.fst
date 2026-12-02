module Tls.X509Extensions

module S = FStar.Seq
module U8 = FStar.UInt8
module Frame = Tls.PeerFinished
module TLV = Tls.CertificateDer
module Leaf = Tls.X509Leaf
open FStar.Mul

#set-options "--fuel 1 --ifuel 1 --split_queries always --z3rlimit 400"

private let rec oid_components (encoding:Frame.transcript)
    (index:nat{index <= S.length encoding}) (at_start:bool)
  : GTot bool (decreases (S.length encoding - index)) =
  if index = S.length encoding then at_start
  else
    let octet = U8.v (S.index encoding index) in
    if at_start && octet = 128 then false
    else oid_components encoding (index + 1) (octet < 128)

noextract let canonical_oid (encoding:Frame.transcript) : GTot bool =
  S.length encoding <> 0 && oid_components encoding 0 true

type extension = {
  oid: encoding:Frame.transcript{canonical_oid encoding};
  critical: bool;
  value: Frame.transcript;
}

private let present_tag (wire:Frame.transcript) (tag:U8.t) : GTot bool =
  0 < S.length wire && S.index wire 0 = tag

private let read_default_false (fields:Frame.transcript) : GTot (option (bool & Frame.transcript)) =
  if not (present_tag fields 0x01uy) then Some (false, fields)
  else
    match TLV.take_tlv fields 0x01uy with
    | None -> None
    | Some (value, rest) ->
        if S.length value = 1 && S.index value 0 = 0xffuy then Some (true, rest) else None

private let read_extension (fields:Frame.transcript) : GTot (option extension) =
  match TLV.take_tlv fields 0x06uy with
  | None -> None
  | Some (oid, after_oid) ->
      if not (canonical_oid oid) then None else
      match read_default_false after_oid with
      | None -> None
      | Some (critical, value_field) ->
          match TLV.take_tlv value_field 0x04uy with
          | None -> None
          | Some (value, tail) ->
              if S.length tail = 0 then Some { oid; critical; value } else None

noextract let rec find_extension (entries:list extension) (oid:Frame.transcript)
  : GTot (option extension) (decreases entries) =
  match entries with
  | [] -> None
  | first :: rest -> if S.eq first.oid oid then Some first else find_extension rest oid

noextract let has_extension (entries:list extension) (oid:Frame.transcript) : GTot bool =
  Some? (find_extension entries oid)

noextract let rec unique_extension_ids (entries:list extension)
  : GTot bool (decreases entries) =
  match entries with
  | [] -> true
  | first :: rest -> not (has_extension rest first.oid) && unique_extension_ids rest

private let rec read_extension_sequence (wire:Frame.transcript)
  : GTot (option (entries:list extension{unique_extension_ids entries})) (decreases (S.length wire)) =
  if S.length wire = 0 then Some []
  else
    match TLV.take_tlv wire 0x30uy with
    | None -> None
    | Some (fields, rest) ->
        if S.length rest >= S.length wire then None else
        match read_extension fields, read_extension_sequence rest with
        | Some current, Some remaining ->
            if has_extension remaining current.oid then None else Some (current :: remaining)
        | _, _ -> None

noextract let bit_string_padding_valid (bits:Frame.transcript) : GTot bool =
  if S.length bits = 0 then false
  else
    let unused = U8.v (S.index bits 0) in
    if S.length bits = 1 then unused = 0
    else unused < 8 && U8.v (S.index bits (S.length bits - 1)) % pow2 unused = 0

private let skip_unique_id (wire:Frame.transcript) (tag:U8.t) (version:nat)
  : GTot (option Frame.transcript) =
  if not (present_tag wire tag) then Some wire
  else if version = 0 then None
  else
    match TLV.take_tlv wire tag with
    | None -> None
    | Some (bits, rest) -> if bit_string_padding_valid bits then Some rest else None

private let certificate_version (tbs:Frame.transcript) : GTot (option (version:nat{version <= 2})) =
  if not (present_tag tbs 0xa0uy) then Some 0
  else
    match TLV.take_tlv tbs 0xa0uy with
    | None -> None
    | Some (explicit, _) ->
        match TLV.take_tlv explicit 0x02uy with
        | None -> None
        | Some (value, tail) ->
            if S.length tail <> 0 || S.length value <> 1 then None else
            let version = U8.v (S.index value 0) in
            if version = 1 || version = 2 then Some version else None

private let extensions_after_ids (wire:Frame.transcript) (version:nat)
  : GTot (option (entries:list extension{unique_extension_ids entries})) =
  if S.length wire = 0 then Some []
  else if version <> 2 then None
  else
    match TLV.take_tlv wire 0xa3uy with
    | None -> None
    | Some (explicit, tail) ->
        if S.length tail <> 0 then None else
        match TLV.take_tlv explicit 0x30uy with
        | None -> None
        | Some (sequence, unparsed) ->
            if S.length unparsed <> 0 || S.length sequence = 0 then None
            else read_extension_sequence sequence

noextract let read_extensions (tbs:Frame.transcript)
  : GTot (option (entries:list extension{unique_extension_ids entries})) =
  match certificate_version tbs, Leaf.tbs_spki_and_tail tbs with
  | Some version, Some (_, tail) ->
      (match skip_unique_id tail 0x81uy version with
       | None -> None
       | Some after_issuer ->
           match skip_unique_id after_issuer 0x82uy version with
           | None -> None
           | Some after_subject -> extensions_after_ids after_subject version)
  | _, _ -> None

type basic_constraints = {
  authority: bool;
  path_limit: limit:option nat{Some? limit ==> authority};
}

private let rec read_unsigned_integer (wire:Frame.transcript)
    (index:nat{index <= S.length wire}) (accumulator:nat)
  : GTot nat (decreases (S.length wire - index)) =
  if index = S.length wire then accumulator
  else read_unsigned_integer wire (index + 1) (accumulator * 256 + U8.v (S.index wire index))

private let decode_path_limit (fields:Frame.transcript) : GTot (option nat) =
  match TLV.take_tlv fields 0x02uy with
  | None -> None
  | Some (integer, tail) ->
      if S.length tail <> 0 || S.length integer = 0 then None else
      let first = U8.v (S.index integer 0) in
      if first >= 128 ||
        (S.length integer > 1 && first = 0 && U8.v (S.index integer 1) < 128) then None
      else Some (read_unsigned_integer integer 0 0)

noextract let decode_basic_constraints (value:Frame.transcript) : GTot (option basic_constraints) =
  match TLV.take_tlv value 0x30uy with
  | None -> None
  | Some (fields, tail) ->
      if S.length tail <> 0 then None else
      match read_default_false fields with
      | None -> None
      | Some (authority, remaining) ->
          if S.length remaining = 0 then Some { authority; path_limit = None }
          else if not authority then None
          else
            match decode_path_limit remaining with
            | None -> None
            | Some limit -> Some { authority; path_limit = Some limit }

type key_usage = {
  digital_signature: bool;
  certificate_signing: bool;
}

noextract let decode_key_usage (value:Frame.transcript) : GTot (option key_usage) =
  match TLV.take_tlv value 0x03uy with
  | None -> None
  | Some (bits, tail) ->
      if S.length tail <> 0 || S.length bits < 2 || S.length bits > 3 ||
        not (bit_string_padding_valid bits) then None
      else
        let last = U8.v (S.index bits (S.length bits - 1)) in
        let unused = U8.v (S.index bits 0) in
        if (S.length bits = 3 && unused <> 7) || (last / pow2 unused) % 2 <> 1 then None
        else
          let first = U8.v (S.index bits 1) in
          Some {
            digital_signature = first >= 128;
            certificate_signing = (first / 4) % 2 = 1;
          }

private let basic_constraints_oid : Frame.transcript = S.seq_of_list [0x55uy; 0x1duy; 0x13uy]
private let key_usage_oid : Frame.transcript = S.seq_of_list [0x55uy; 0x1duy; 0x0fuy]
noextract let subject_alt_name_oid : Frame.transcript = S.seq_of_list [0x55uy; 0x1duy; 0x11uy]
private let extended_key_usage_oid : Frame.transcript = S.seq_of_list [0x55uy; 0x1duy; 0x25uy]
private let server_auth_oid : Frame.transcript =
  S.seq_of_list [0x2buy; 0x06uy; 0x01uy; 0x05uy; 0x05uy; 0x07uy; 0x03uy; 0x01uy]

private let rec read_server_auth_purpose (wire:Frame.transcript)
  : GTot (option bool) (decreases (S.length wire)) =
  if S.length wire = 0 then Some false
  else
    match TLV.take_tlv wire 0x06uy with
    | None -> None
    | Some (oid, remaining) ->
        if not (canonical_oid oid) || S.length remaining >= S.length wire then None
        else
          match read_server_auth_purpose remaining with
          | None -> None
          | Some found -> Some (found || S.eq oid server_auth_oid)

private let extended_usage_permits_server (value:Frame.transcript) : GTot bool =
  match TLV.take_tlv value 0x30uy with
  | None -> false
  | Some (purposes, tail) ->
      S.length tail = 0 && read_server_auth_purpose purposes = Some true

private let unsupported_path_constraint (oid:Frame.transcript) : GTot bool =
  S.eq oid (S.seq_of_list [0x55uy; 0x1duy; 0x1euy]) || (* NameConstraints *)
  S.eq oid (S.seq_of_list [0x55uy; 0x1duy; 0x21uy]) || (* PolicyMappings *)
  S.eq oid (S.seq_of_list [0x55uy; 0x1duy; 0x24uy]) || (* PolicyConstraints *)
  S.eq oid (S.seq_of_list [0x55uy; 0x1duy; 0x36uy])    (* InhibitAnyPolicy *)

(* The path checks BasicConstraints and KeyUsage for issuers. The server
   identity check processes subjectAltName on the leaf. *)
noextract let rec supported_path_extensions (leaf:bool) (entries:list extension)
  : GTot bool (decreases entries) =
  match entries with
  | [] -> true
  | entry :: rest ->
      let checked =
        if S.eq entry.oid extended_key_usage_oid then extended_usage_permits_server entry.value
        else if S.eq entry.oid basic_constraints_oid then Some? (decode_basic_constraints entry.value)
        else if S.eq entry.oid key_usage_oid then Some? (decode_key_usage entry.value)
        else if S.eq entry.oid subject_alt_name_oid then leaf || not entry.critical
        else not entry.critical && not (unsupported_path_constraint entry.oid) in
      checked && supported_path_extensions leaf rest

noextract let permits_tls_server_signature (tbs:Frame.transcript) : GTot bool =
  if certificate_version tbs <> Some 2 then false else
  match read_extensions tbs with
  | None -> false
  | Some entries ->
      match find_extension entries key_usage_oid with
      | None -> true
      | Some usage_field ->
          match decode_key_usage usage_field.value with
          | Some usage -> usage.digital_signature
          | None -> false

noextract let path_issuer_constraints (tbs:Frame.transcript)
  : GTot (option (constraints:basic_constraints{constraints.authority})) =
  match read_extensions tbs with
  | None -> None
  | Some entries ->
      match find_extension entries basic_constraints_oid with
      | None -> None
      | Some constraint_field ->
          match decode_basic_constraints constraint_field.value with
          | None -> None
          | Some constraints ->
              if not constraints.authority then None else
              match find_extension entries key_usage_oid with
              | None -> Some constraints
              | Some usage_field ->
                  match decode_key_usage usage_field.value with
                  | Some usage -> if usage.certificate_signing then Some constraints else None
                  | None -> None
