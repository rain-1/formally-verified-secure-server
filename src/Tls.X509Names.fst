module Tls.X509Names

module S = FStar.Seq
module U8 = FStar.UInt8
module Frame = Tls.PeerFinished
module TLV = Tls.CertificateDer
module Extension = Tls.X509Extensions

#set-options "--fuel 1 --ifuel 1 --split_queries always --z3rlimit 400"

private let rec final_tag_octet (wire:Frame.transcript) (at:nat{at <= S.length wire})
    (first_component:bool)
  : GTot (option (last:nat{at <= last /\ last < S.length wire}))
    (decreases (S.length wire - at)) =
  if at = S.length wire then None
  else
    let value = U8.v (S.index wire at) in
    if first_component && (value = 128 || value < 31) then None
    else if value < 128 then Some at
    else
      match final_tag_octet wire (at + 1) false with
      | None -> None
      | Some last -> Some last

private let attribute_value_has_der_frame (wire:Frame.transcript) : GTot bool =
  if S.length wire = 0 then false else
  let tag = U8.v (S.index wire 0) in
  if tag = 0 || tag = 32 then false else
  let last : option (index:nat{index < S.length wire}) =
    if tag % 32 = 31 then
      (match final_tag_octet wire 1 true with
       | None -> None
       | Some index -> Some index)
    else Some 0 in
  match last with
  | None -> false
  | Some ending ->
      (* The DER length immediately follows the last identifier octet. *)
      match TLV.take_tlv (S.slice wire ending (S.length wire)) (S.index wire ending) with
      | None -> false
      | Some (_, tail) -> S.length tail = 0

private let framed_attribute (fields:Frame.transcript) : GTot bool =
  match TLV.take_tlv fields 0x06uy with
  | None -> false
  | Some (oid, value) ->
      Extension.canonical_oid oid && attribute_value_has_der_frame value

private let rec at_most_lexicographically (left right:Frame.transcript)
    (at:nat{at <= S.length left /\ at <= S.length right})
  : GTot bool (decreases (S.length left - at)) =
  if at = S.length left then true
  else if at = S.length right then false
  else
    let a = U8.v (S.index left at) in
    let b = U8.v (S.index right at) in
    a < b || (a = b && at_most_lexicographically left right (at + 1))

private let rec framed_attribute_set (previous:option Frame.transcript) (wire:Frame.transcript)
  : GTot bool (decreases (S.length wire)) =
  if S.length wire = 0 then true
  else
    match TLV.take_encoded_tlv wire 0x30uy with
    | None -> false
    | Some (encoded, fields, rest) ->
        let ordered = match previous with
          | None -> true
          | Some earlier -> at_most_lexicographically earlier encoded 0 in
        S.length rest < S.length wire && ordered && framed_attribute fields &&
        framed_attribute_set (Some encoded) rest

private let rec framed_rdns (wire:Frame.transcript) : GTot bool (decreases (S.length wire)) =
  if S.length wire = 0 then true
  else
    match TLV.take_tlv wire 0x31uy with
    | None -> false
    | Some (rdn, rest) ->
        S.length rest < S.length wire && S.length rdn > 0 &&
        framed_attribute_set None rdn && framed_rdns rest

(* Check the Name, RDN, and AttributeTypeAndValue envelopes. Attribute
   values remain encoded for the applicable name comparison. *)
noextract let framed_distinguished_name (wire:Frame.transcript) : GTot bool =
  match TLV.take_tlv wire 0x30uy with
  | None -> false
  | Some (rdns, tail) -> S.length tail = 0 && framed_rdns rdns
