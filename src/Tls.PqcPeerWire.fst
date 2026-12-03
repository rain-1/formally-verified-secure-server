module Tls.PqcPeerWire

open Tls.Util
module S = FStar.Seq
module U8 = FStar.UInt8
module Hybrid = Tls.PqcHybrid
module Spec = Tls.Spec

#set-options "--fuel 1 --ifuel 1 --z3rlimit 500 --split_queries always"

noextract noeq type decoded (wire:Spec.bytes) = {
  hello:bytes:Spec.bytes{1178 <= S.length bytes /\ S.length bytes <= 1210};
  share:Hybrid.bytes 1120;
  protected_at:pos:nat{pos <= S.length wire};
}

(* Decode the layout of the server's own one-record ServerHello and optional
   compatibility CCS. The caller authenticates the protected record separately. *)
noextract let read_emitted_hello (wire:Spec.bytes) : GTot (option (decoded wire)) =
  if S.length wire < 5 then None
  else
    let len = read_be16 wire 3 in
    let record_end = 5 + len in
    let protected_at = record_end + (if len = 1178 then 0 else 6) in
    if len < 1178 || len > 1210 || protected_at > S.length wire || S.index wire 0 <> 22uy then None
    else Some { hello = S.slice wire 5 record_end;
                share = S.slice wire (record_end - 1120) record_end;
                protected_at = protected_at }

private let encoded_u16 (n:nat{n < 65536}) : Lemma (read_be16 (Spec.u16_be n) 0 == n) =
  let hi = U8.uint_to_t (n / 256) in
  let lo = U8.uint_to_t (n % 256) in
  S.lemma_seq_of_list_cons hi [lo];
  S.lemma_seq_of_list_cons lo []

private let unwrap_records (hello:Spec.bytes{1178 <= S.length hello /\ S.length hello <= 1210})
    (ccs:bool) (rest:Spec.bytes)
  : Lemma (let len = S.length hello in
    let records = Spec.server_hello_records hello ccs in
    let wire = S.append records rest in
    S.index wire 0 == 22uy /\ read_be16 wire 3 == len /\ S.slice wire 5 (5 + len) == hello) =
  let len = S.length hello in
  let first = S.append (S.create 1 22uy) (Spec.u16_be 771) in
  let hdr = S.append first (Spec.u16_be len) in
  let plaintext = S.append hdr hello in
  let records = Spec.server_hello_records hello ccs in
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
  Tls.Flight.split_serialized plaintext hdr hello;
  S.slice_slice wire 0 (5 + len) 5 (5 + len);
  S.slice_slice wire 0 (5 + len) 0 5;
  Tls.Flight.split_serialized hdr first (Spec.u16_be len);
  S.slice_slice wire 0 5 3 5;
  S.lemma_index_slice wire 3 5 0;
  S.lemma_index_slice wire 3 5 1;
  encoded_u16 len;
  assert (S.index wire 0 == 22uy)

private let hybrid_share_suffix (random:Hybrid.bytes 32) (sid:Spec.bytes{S.length sid <= 32})
    (suite:nat{suite < 65536}) (share:Hybrid.bytes 1120)
  : Lemma (let hello = Spec.server_hello_for_group random sid suite 4588 share in
    S.slice hello (S.length hello - 1120) (S.length hello) == share) =
  let hello = Spec.server_hello_for_group random sid suite 4588 share in
  reveal_opaque (`%Spec.server_hello_for_group) hello;
  S.lemma_eq_intro (S.slice hello (S.length hello - 1120) (S.length hello)) share

let reads_emitted_server_hello (random:Hybrid.bytes 32) (sid:Spec.bytes{S.length sid <= 32})
    (suite:nat{suite < 65536}) (share:Hybrid.bytes 1120) (rest:Spec.bytes)
  : Lemma (let hello = Spec.server_hello_for_group random sid suite 4588 share in
    let plain = Spec.server_hello_records hello (S.length sid > 0) in
    read_emitted_hello (S.append plain rest) == Some {hello; share; protected_at = S.length plain}) =
  let hello = Spec.server_hello_for_group random sid suite 4588 share in
  let len = S.length hello in
  let plain = Spec.server_hello_records hello (S.length sid > 0) in
  let wire = S.append plain rest in
  unwrap_records hello (S.length sid > 0) rest;
  hybrid_share_suffix random sid suite share;
  S.slice_slice wire 5 (5 + len) (len - 1120) len
