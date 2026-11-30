module Tls.X25519Scalar

module C = Spec.Curve25519
module BS = Lib.ByteSequence
module L = Lib.Sequence
module LI = Lib.IntTypes
module Math = FStar.Math.Lemmas
open FStar.Mul

#set-options "--fuel 2 --ifuel 1 --z3rlimit 350 --split_queries always"

(* RFC 7748 forces bit 254 and clears bit 255 and bits 2 through 0. *)
noextract let clamped_scalar (k:C.scalar) : n:nat{pow2 254 <= n /\ n < pow2 255} =
  let raw = BS.nat_from_bytes_le k in
  let low = raw % pow2 254 in
  Math.pow2_modulo_modulo_lemma_1 raw 3 254;
  Math.lemma_div_mod low 8;
  assert_norm (pow2 3 == 8);
  Math.pow2_double_mult 254;
  pow2 254 + low - raw % 8

noextract let scalar_bit (k:C.scalar) (i:nat{i < 255}) : bool =
  i = 254 || (i >= 3 && LI.v (L.index k (i / 8)) / pow2 (i % 8) % 2 = 1)

let vendor_bit_value (k:C.scalar) (i:nat{i < 256})
  : Lemma (LI.v (C.ith_bit k i) == LI.v (L.index k (i / 8)) / pow2 (i % 8) % 2) =
  let byte = L.index k (i / 8) in
  let shift = LI.size (i % 8) in
  let shifted = LI.shift_right byte shift in
  LI.shift_right_lemma byte shift;
  assert_norm (pow2 1 == 2);
  LI.logand_mask shifted (LI.u8 1) 1

private let raw_bit (k:C.scalar) (i:nat{i < 256})
  : Lemma (LI.v (L.index k (i / 8)) / pow2 (i % 8) % 2 ==
      BS.nat_from_bytes_le k / pow2 i % 2) =
  let raw = BS.nat_from_bytes_le k in
  let octet = i / 8 in
  let bit = i % 8 in
  let shifted = raw / pow2 (8 * octet) in
  BS.lemma_nat_from_to_bytes_le_preserves_value k 32;
  BS.index_nat_to_intseq_le #LI.U8 #LI.SEC 32 raw octet;
  assert_norm (LI.bits LI.U8 == 8 /\ pow2 1 == 2);
  assert (LI.v (L.index k octet) == shifted % pow2 8);
  Math.pow2_modulo_division_lemma_1 shifted bit 8;
  Math.pow2_modulo_modulo_lemma_1 (shifted / pow2 bit) 1 (8 - bit);
  Math.lemma_div_mod i 8;
  Math.pow2_plus (8 * octet) bit;
  Math.division_multiplication_lemma raw (pow2 (8 * octet)) (pow2 bit)

private let leading_bit (k:C.scalar)
  : Lemma (clamped_scalar k / pow2 254 == 1) =
  let n = clamped_scalar k in
  Math.pow2_double_mult 254;
  Math.lemma_div_mod n (pow2 254);
  Math.lemma_div_le (pow2 254) n (pow2 254);
  Math.lemma_div_le n (2 * pow2 254) (pow2 254)

private let trailing_bits (k:C.scalar) (i:nat{i < 3})
  : Lemma (clamped_scalar k / pow2 i % 2 == 0) =
  let raw = BS.nat_from_bytes_le k in
  let low = raw % pow2 254 in
  assert_norm (pow2 3 == 8 /\ pow2 1 == 2);
  Math.pow2_modulo_modulo_lemma_1 raw 3 254;
  Math.lemma_div_mod low 8;
  Math.pow2_plus 251 3;
  let coeff = pow2 251 + low / 8 in
  Math.distributivity_add_left (pow2 251) (low / 8) 8;
  assert (clamped_scalar k == coeff * pow2 3);
  Math.pow2_multiplication_division_lemma_1 coeff i 3;
  Math.pow2_multiplication_modulo_lemma_1 coeff 1 (3 - i)

private let middle_bits (k:C.scalar) (i:nat{3 <= i /\ i < 254})
  : Lemma (clamped_scalar k / pow2 i % 2 == BS.nat_from_bytes_le k / pow2 i % 2) =
  let raw = BS.nat_from_bytes_le k in
  let low = raw % pow2 254 in
  let low_rounded = low - raw % 8 in
  let divisor = pow2 i in
  let high = pow2 (254 - i) in
  assert_norm (pow2 3 == 8 /\ pow2 1 == 2);
  Math.pow2_modulo_modulo_lemma_1 raw 3 254;
  Math.lemma_div_mod low 8;
  Math.pow2_plus 3 (i - 3);
  Math.division_multiplication_lemma low 8 (pow2 (i - 3));
  Math.pow2_multiplication_division_lemma_2 (low / 8) i 3;
  assert (low_rounded / divisor == low / divisor);
  Math.pow2_plus (254 - i) i;
  Math.division_addition_lemma low_rounded divisor high;
  Math.pow2_multiplication_modulo_lemma_1 1 1 (254 - i);
  Math.modulo_distributivity (low / divisor) high 2;
  Math.pow2_modulo_division_lemma_1 raw i 254;
  Math.pow2_modulo_modulo_lemma_1 (raw / divisor) 1 (254 - i)

let clamped_scalar_bit (k:C.scalar) (i:nat{i < 255})
  : Lemma (scalar_bit k i <==> clamped_scalar k / pow2 i % 2 == 1) =
  if i = 254 then leading_bit k
  else if i < 3 then trailing_bits k i
  else begin
    raw_bit k i;
    middle_bits k i
  end

let clamped_scalar_is_multiple_of_eight (k:C.scalar)
  : Lemma (clamped_scalar k % 8 == 0) =
  let raw = BS.nat_from_bytes_le k in
  let low = raw % pow2 254 in
  let multiple = pow2 251 + low / 8 in
  Math.pow2_modulo_modulo_lemma_1 raw 3 254;
  Math.lemma_div_mod low 8;
  Math.pow2_plus 251 3;
  Math.distributivity_add_left (pow2 251) (low / 8) 8;
  assert_norm (pow2 3 == 8);
  assert (clamped_scalar k == multiple * pow2 3);
  Math.pow2_multiplication_modulo_lemma_1 multiple 3 3
