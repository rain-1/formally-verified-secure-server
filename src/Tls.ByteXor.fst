module Tls.ByteXor

module S = FStar.Seq
module UInt = FStar.UInt
open FStar.Mul

#set-options "--fuel 1 --ifuel 1 --z3rlimit 240"

private let low_byte_bit (word:UInt.uint_t 32) (i:nat{i < 8})
  : Lemma (UInt.nth #8 (word % 256) i == UInt.nth #32 word (24 + i)) =
  let bits = UInt.to_vec #32 word in
  let low = S.slice bits 24 32 in
  UInt.inverse_num_lemma #32 word;
  UInt.slice_right_lemma #32 bits 8;
  UInt.inverse_aux #8 low i;
  S.lemma_index_slice bits 24 32 i

private let xor_low_byte (x y:UInt.uint_t 32)
  : Lemma (UInt.logxor #32 x y % 256 == UInt.logxor #8 (x % 256) (y % 256)) =
  let lhs = UInt.logxor #32 x y % 256 in
  let rhs = UInt.logxor #8 (x % 256) (y % 256) in
  let same (i:nat{i < 8}) : Lemma (UInt.nth #8 lhs i == UInt.nth #8 rhs i) =
    low_byte_bit x i;
    low_byte_bit y i;
    low_byte_bit (UInt.logxor #32 x y) i;
    UInt.logxor_definition #32 x y (24 + i);
    UInt.logxor_definition #8 (x % 256) (y % 256) i in
  FStar.Classical.forall_intro same;
  UInt.nth_lemma #8 lhs rhs

let project_word_xor (x y:UInt.uint_t 32) (i:nat{i < 4})
  : Lemma (let scale = pow2 (8 * i) in
           UInt.logxor #32 x y / scale % 256 ==
             UInt.logxor #8 (x / scale % 256) (y / scale % 256)) =
  let shift = 8 * i in
  UInt.shift_right_value_lemma #32 x shift;
  UInt.shift_right_value_lemma #32 y shift;
  UInt.shift_right_value_lemma #32 (UInt.logxor #32 x y) shift;
  UInt.shift_right_logxor_lemma #32 x y shift;
  xor_low_byte (UInt.shift_right #32 x shift) (UInt.shift_right #32 y shift)
