module Tls.Der

module S = FStar.Seq
module U8 = FStar.UInt8
module Spec = Tls.Spec

#set-options "--fuel 1 --ifuel 1 --z3rlimit 350 --split_queries always"

type scalar_bytes = b:Spec.bytes{S.length b == 32}

private let decode_integer (wire:Spec.bytes) : GTot (option scalar_bytes) =
  if S.length wire < 3 || S.length wire > 35 || S.index wire 0 <> 2uy then None
  else
    let n = U8.v (S.index wire 1) in
    if n + 2 <> S.length wire then None
    else
      let first = S.index wire 2 in
      let padded = n > 1 && first = 0uy in
      let len = n - (if padded then 1 else 0) in
      if U8.v first >= 128 || len > 32 || (padded && U8.v (S.index wire 3) < 128) then None
      else
        let start = if padded then 3 else 2 in
        Some (S.append (S.create (32 - len) 0uy) (S.slice wire start (S.length wire)))

private let rec leading_zeros (raw:scalar_bytes) (from:nat{from <= 31})
  : Lemma
      (ensures (let i = Spec.der_start raw from in
        (forall (j:nat). from <= j /\ j < i ==> S.index raw j == 0uy) /\
        (i < 31 ==> S.index raw i <> 0uy)))
      (decreases (31 - from)) =
  if from = 31 then ()
  else if S.index raw from = 0uy then leading_zeros raw (from + 1)

private let restore_scalar (raw:scalar_bytes)
  : Lemma (let from = Spec.der_start raw 0 in
           S.append (S.create from 0uy) (S.slice raw from 32) == raw) =
  let from = Spec.der_start raw 0 in
  leading_zeros raw 0;
  let zeros = S.create from 0uy in
  let suffix = S.slice raw from 32 in
  let restored = S.append zeros suffix in
  let same (i:nat) : Lemma (i < 32 ==> S.index restored i == S.index raw i) =
    if i < from then S.lemma_index_app1 zeros suffix i
    else if i < 32 then begin
      S.lemma_index_app2 zeros suffix i;
      S.lemma_index_slice raw from 32 (i - from)
    end in
  FStar.Classical.forall_intro same;
  S.lemma_eq_intro restored raw

private let integer_round_trip (raw:scalar_bytes)
  : Lemma (decode_integer (Spec.der_integer raw) == Some raw) =
  let from = Spec.der_start raw 0 in
  let top = S.index raw from in
  let magnitude = S.slice raw from 32 in
  let padded = U8.v top >= 128 in
  let zero = S.create 1 0uy in
  let content = if padded then S.append zero magnitude else magnitude in
  let size = S.create 1 (U8.uint_to_t (S.length content)) in
  let header = S.append (S.create 1 2uy) size in
  let wire = Spec.der_integer raw in
  leading_zeros raw 0;
  restore_scalar raw;
  reveal_opaque (`%Spec.der_integer) wire;
  S.append_assoc (S.create 1 2uy) size content;
  Tls.Flight.split_serialized wire header content;
  S.lemma_index_slice wire 0 2 0;
  S.lemma_index_slice wire 0 2 1;
  S.lemma_index_slice wire 2 (S.length wire) 0;
  S.lemma_index_slice raw from 32 0;
  if padded then begin
    Tls.Flight.split_serialized content zero magnitude;
    S.slice_slice wire 2 (S.length wire) 1 (S.length content);
    S.lemma_index_slice wire 2 (S.length wire) 1
  end else assert (S.length magnitude > 1 ==> top <> 0uy)

type raw_signature = b:Spec.bytes{S.length b == 64}

noextract let decode_signature (wire:Spec.bytes) : GTot (option raw_signature) =
  let n = S.length wire in
  if n < 8 || n > 72 || S.index wire 0 <> 48uy || U8.v (S.index wire 1) + 2 <> n then None
  else
    let s_pos = 4 + U8.v (S.index wire 3) in
    if s_pos + 3 > n then None
    else
      match decode_integer (S.slice wire 2 s_pos), decode_integer (S.slice wire s_pos n) with
      | Some r, Some s -> Some (S.append r s)
      | _ -> None

let signature_round_trip (raw:raw_signature)
  : Lemma (decode_signature (Spec.der_p256_signature raw) == Some raw) =
  let r = S.slice raw 0 32 in
  let s = S.slice raw 32 64 in
  let der_r = Spec.der_integer r in
  let der_s = Spec.der_integer s in
  let body = S.append der_r der_s in
  let tag = S.create 1 48uy in
  let len = S.create 1 (U8.uint_to_t (S.length body)) in
  let wire = Spec.der_p256_signature raw in
  reveal_opaque (`%Spec.der_p256_signature) wire;
  S.append_assoc tag len body;
  Tls.Flight.split_serialized wire (S.append tag len) body;
  Tls.Flight.split_serialized body der_r der_s;
  S.slice_slice wire 2 (S.length wire) 0 (S.length der_r);
  S.slice_slice wire 2 (S.length wire) (S.length der_r) (S.length body);
  S.lemma_index_slice wire 0 2 0;
  S.lemma_index_slice wire 0 2 1;
  S.lemma_index_slice wire 2 (2 + S.length der_r) 1;
  reveal_opaque (`%Spec.der_integer) der_r;
  assert (U8.v (S.index der_r 1) + 2 == S.length der_r);
  integer_round_trip r;
  integer_round_trip s;
  S.lemma_split raw 32

private let rec canonical_start (raw:scalar_bytes) (i:nat) (first:nat{i <= first /\ first <= 31})
  : Lemma
      (requires (forall (j:nat). i <= j /\ j < first ==> S.index raw j == 0uy) /\
        (first == 31 \/ S.index raw first <> 0uy))
      (ensures Spec.der_start raw i == first)
      (decreases (first - i)) =
  if i < first then begin
    assert (S.index raw i == 0uy);
    canonical_start raw (i + 1) first
  end

private let integer_is_canonical (wire:Spec.bytes) (raw:scalar_bytes)
  : Lemma (requires decode_integer wire == Some raw) (ensures Spec.der_integer raw == wire) =
  let n = U8.v (S.index wire 1) in
  let padded = n > 1 && S.index wire 2 = 0uy in
  let start = if padded then 3 else 2 in
  let len = S.length wire - start in
  let first = 32 - len in
  let zeros = S.create first 0uy in
  let magnitude = S.slice wire start (S.length wire) in
  let tag = S.create 1 2uy in
  let size = S.create 1 (S.index wire 1) in
  let prefix = S.append tag size in
  let top = S.index wire start in
  assert (raw == S.append zeros magnitude);
  let before (j:nat) : Lemma (j < first ==> S.index raw j == 0uy) =
    if j < first then S.lemma_index_app1 zeros magnitude j in
  FStar.Classical.forall_intro before;
  S.lemma_index_app2 zeros magnitude first;
  S.lemma_index_slice wire start (S.length wire) 0;
  assert (first < 31 ==> top <> 0uy);
  canonical_start raw 0 first;
  Tls.Flight.split_serialized raw zeros magnitude;
  S.lemma_index_slice wire 0 2 0;
  S.lemma_index_slice wire 0 2 1;
  S.lemma_index_app1 tag size 0;
  S.lemma_index_app2 tag size 1;
  S.lemma_eq_intro (S.slice wire 0 2) prefix;
  S.lemma_split wire 2;
  reveal_opaque (`%Spec.der_integer) (Spec.der_integer raw);
  if padded then begin
    assert (U8.v top >= 128);
    S.lemma_split (S.slice wire 2 (S.length wire)) 1;
    S.slice_slice wire 2 (S.length wire) 0 1;
    S.slice_slice wire 2 (S.length wire) 1 (S.length wire - 2);
    S.lemma_index_slice wire 2 3 0;
    S.lemma_eq_intro (S.slice wire 2 3) (S.create 1 0uy);
    S.append_assoc tag size (S.append (S.create 1 0uy) magnitude)
  end else begin
    assert (U8.v top < 128);
    S.append_assoc tag size magnitude
  end

let signature_is_canonical (wire:Spec.bytes) (raw:raw_signature)
  : Lemma (requires decode_signature wire == Some raw)
          (ensures Spec.der_p256_signature raw == wire) =
  let n = S.length wire in
  let s_pos = 4 + U8.v (S.index wire 3) in
  let der_r = S.slice wire 2 s_pos in
  let der_s = S.slice wire s_pos n in
  match decode_integer der_r, decode_integer der_s with
  | Some r, Some s ->
      integer_is_canonical der_r r;
      integer_is_canonical der_s s;
      Tls.Flight.split_serialized raw r s;
      let body = S.slice wire 2 n in
      S.lemma_split body (s_pos - 2);
      S.slice_slice wire 2 n 0 (s_pos - 2);
      S.slice_slice wire 2 n (s_pos - 2) (n - 2);
      let tag = S.create 1 48uy in
      let len = S.create 1 (U8.uint_to_t (n - 2)) in
      S.lemma_index_slice wire 0 2 0;
      S.lemma_index_slice wire 0 2 1;
      S.lemma_index_app1 tag len 0;
      S.lemma_index_app2 tag len 1;
      S.lemma_eq_intro (S.slice wire 0 2) (S.append tag len);
      S.lemma_split wire 2;
      reveal_opaque (`%Spec.der_p256_signature) (Spec.der_p256_signature raw);
      S.append_assoc tag len body
  | _ -> ()
