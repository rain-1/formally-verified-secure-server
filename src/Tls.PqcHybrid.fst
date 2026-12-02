module Tls.PqcHybrid

module S = FStar.Seq
module U8 = FStar.UInt8

type bytes (size:nat) = b:S.seq U8.t{S.length b == size}

(* RFC 10024 section 4, X25519MLKEM768. The ML-KEM component comes first
   in the client share, server share and combined key schedule input. *)
let client_share (encapsulation_key:bytes 1184) (x25519_share:bytes 32) : bytes 1216 =
  S.append encapsulation_key x25519_share

let server_share (ciphertext:bytes 1088) (x25519_share:bytes 32) : bytes 1120 =
  S.append ciphertext x25519_share

let combined_secret (mlkem:bytes 32) (x25519:bytes 32) : bytes 64 =
  S.append mlkem x25519

private let components (#left_size:nat) (#right_size:nat)
    (left:bytes left_size) (right:bytes right_size)
  : Lemma (S.slice (S.append left right) 0 left_size == left /\
           S.slice (S.append left right) left_size (left_size + right_size) == right) =
  let joined = S.append left right in
  let prefix = S.slice joined 0 left_size in
  let suffix = S.slice joined left_size (left_size + right_size) in
  let prefix_byte (i:nat) : Lemma (i < left_size ==> S.index prefix i == S.index left i) =
    if i < left_size then begin
      S.lemma_index_slice joined 0 left_size i;
      S.lemma_index_app1 left right i
    end in
  let suffix_byte (i:nat) : Lemma (i < right_size ==> S.index suffix i == S.index right i) =
    if i < right_size then begin
      S.lemma_index_slice joined left_size (left_size + right_size) i;
      S.lemma_index_app2 left right (left_size + i)
    end in
  FStar.Classical.forall_intro prefix_byte;
  FStar.Classical.forall_intro suffix_byte;
  S.lemma_eq_intro prefix left;
  S.lemma_eq_intro suffix right

let client_share_components (encapsulation_key:bytes 1184) (x25519_share:bytes 32)
  : Lemma (S.slice (client_share encapsulation_key x25519_share) 0 1184 == encapsulation_key /\
           S.slice (client_share encapsulation_key x25519_share) 1184 1216 == x25519_share) =
  components encapsulation_key x25519_share

let server_share_components (ciphertext:bytes 1088) (x25519_share:bytes 32)
  : Lemma (S.slice (server_share ciphertext x25519_share) 0 1088 == ciphertext /\
           S.slice (server_share ciphertext x25519_share) 1088 1120 == x25519_share) =
  components ciphertext x25519_share

let combined_secret_components (mlkem:bytes 32) (x25519:bytes 32)
  : Lemma (S.slice (combined_secret mlkem x25519) 0 32 == mlkem /\
           S.slice (combined_secret mlkem x25519) 32 64 == x25519) =
  components mlkem x25519
