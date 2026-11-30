module Tls.ByteSequence

module S = FStar.Seq
module U8 = FStar.UInt8
module R = Lib.RawIntTypes
module Spec = Tls.Spec
open Tls.Util
open FStar.Mul

#set-options "--fuel 1 --ifuel 1 --z3rlimit 200"

let lift_slice (wire:Spec.bytes) (start:nat) (stop:nat{start <= stop /\ stop <= S.length wire})
  : Lemma (Spec.lift (S.slice wire start stop) == S.slice (Spec.lift wire) start stop) =
  let part = S.slice wire start stop in
  let lifted = Spec.lift wire in
  let slice = S.slice lifted start stop in
  let same (i:nat) : Lemma (i < stop - start ==> S.index (Spec.lift part) i == S.index slice i) =
    if i < stop - start then begin
      S.init_index_ (S.length part) (fun j -> R.u8_from_UInt8 (S.index part j)) i;
      S.init_index_ (S.length wire) (fun j -> R.u8_from_UInt8 (S.index wire j)) (start + i);
      S.lemma_index_slice lifted start stop i;
      S.lemma_index_slice wire start stop i
    end in
  FStar.Classical.forall_intro same;
  S.lemma_eq_intro (Spec.lift part) slice

let encoded_u24 (n:nat{n < 16777216}) : Lemma (read_be24 (Spec.u24_be n) 0 == n) =
  let high = U8.uint_to_t (n / 65536) in
  let middle = U8.uint_to_t ((n / 256) % 256) in
  let low = U8.uint_to_t (n % 256) in
  S.lemma_seq_of_list_cons high [middle; low];
  S.lemma_seq_of_list_cons middle [low];
  S.lemma_seq_of_list_cons low [];
  FStar.Math.Lemmas.lemma_div_mod n 256;
  FStar.Math.Lemmas.lemma_div_mod (n / 256) 256;
  assert ((n / 256) / 256 == n / 65536)
