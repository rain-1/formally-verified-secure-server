module Tls.P256PointEncoding

module P = Spec.P256
module B = Lib.ByteSequence
module S = FStar.Seq
module LS = Lib.Sequence
module I = Lib.IntTypes
module R = Lib.RawIntTypes
module C = FStar.Classical
module PL = Spec.P256.Lemmas
module Pri = Tls.P256Prime
module M = Lib.NatMod
module L = FStar.Math.Lemmas
module LE = Lib.Exponentiation.Definition
open FStar.Mul

#set-options "--fuel 1 --ifuel 1 --split_queries always --z3rlimit 60"

private let split_encoded_pair (left right:B.lbytes 32)
  : Lemma
      (let joined = LS.concat #I.uint8 #32 #32 left right in
       LS.sub joined 0 32 == left /\ LS.sub joined 32 32 == right) =
  let joined = LS.concat #I.uint8 #32 #32 left right in
  let l = LS.sub joined 0 32 in
  let r = LS.sub joined 32 32 in
  let left_index (i:nat{i < 32}) : Lemma (S.index l i == S.index left i) =
    S.lemma_index_app1 left right i;
    S.lemma_index_slice joined 0 32 i in
  let right_index (i:nat{i < 32}) : Lemma (S.index r i == S.index right i) =
    S.lemma_index_app2 left right (i + 32);
    S.lemma_index_slice joined 32 64 i in
  C.forall_intro left_index;
  C.forall_intro right_index;
  S.lemma_eq_intro l left;
  S.lemma_eq_intro r right

let encoded_scalars_round_trip (r s:nat{r < pow2 256 /\ s < pow2 256})
  : Lemma
      (let raw = LS.concat #I.uint8 #32 #32 (B.nat_to_bytes_be 32 r) (B.nat_to_bytes_be 32 s) in
       B.nat_from_bytes_be (LS.sub raw 0 32) == r /\ B.nat_from_bytes_be (LS.sub raw 32 32) == s) =
  let rb = B.nat_to_bytes_be 32 r in
  let sb = B.nat_to_bytes_be 32 s in
  split_encoded_pair rb sb;
  B.lemma_nat_to_from_bytes_be_preserves_value rb 32 r;
  B.lemma_nat_to_from_bytes_be_preserves_value sb 32 s

let public_key_coordinate_round_trip (p:P.proj_point_c)
  : Lemma
      (requires P.is_on_curve (P.to_aff_point p))
      (ensures (match P.load_point (P.point_store p) with
        | None -> False
        | Some q -> P.point_inv q /\ P.to_aff_point q == P.to_aff_point p)) =
  let affine = P.to_aff_point p in
  let x, y = affine in
  encoded_scalars_round_trip x y;
  PL.to_proj_point_inv affine

private let modular_power (a:P.felem) (n:nat)
  : Lemma (M.pow_mod #P.prime a n == LE.pow (M.mk_nat_mod_comm_monoid P.prime) a n) =
  M.lemma_pow_mod #P.prime a n;
  M.lemma_pow_nat_mod_is_pow #P.prime a n

private let sqrt_of_square (y:P.felem)
  : Lemma (let root = P.fsqrt (P.fmul y y) in P.fmul root root == P.fmul y y) =
  let p = P.prime in
  let m = M.mk_nat_mod_comm_monoid p in
  let square = P.fmul y y in
  let e = (p + 1) / 4 in
  assert_norm (2 < P.prime /\ 4 * ((P.prime + 1) / 4) == P.prime + 1);
  Pri.p256_modulus_is_prime ();
  if y = 0 then begin
    assert_norm (P.fmul 0 0 == 0);
    M.lemma_pow_mod_prime_zero #p 0 e
  end else begin
    let root = P.fsqrt square in
    modular_power square e;
    modular_power y (p - 2);
    M.lemma_div_mod_prime #p y;
    LE.lemma_pow1 m y;
    LE.lemma_pow_add m y 1 1;
    LE.lemma_pow_add m y 1 (p - 2);
    LE.lemma_pow_add m y (p - 1) 2;
    LE.lemma_pow_mul m y 2 e;
    LE.lemma_pow_add m y (2 * e) (2 * e);
    m.LE.lemma_mul_comm m.LE.one square;
    m.LE.lemma_one square
  end

private let equal_square_options (a b:P.felem)
  : Lemma (requires P.fmul a a == P.fmul b b)
          (ensures a == b \/ a == (P.prime - b) % P.prime) =
  let p = P.prime in
  Pri.p256_modulus_is_prime ();
  let diff = (a - b) % p in
  let sum = (a + b) % p in
  L.lemma_mod_mul_distr_l (a - b) sum p;
  L.lemma_mod_mul_distr_r (a - b) (a + b) p;
  assert ((a - b) * (a + b) == a * a - b * b);
  L.lemma_div_mod (a * a) p;
  L.lemma_div_mod (b * b) p;
  assert (a * a - b * b == ((a * a) / p - (b * b) / p) * p);
  L.cancel_mul_mod ((a * a) / p - (b * b) / p) p;
  M.lemma_mul_mod_prime_zero #p diff sum;
  L.small_mod diff p;
  L.small_mod sum p;
  if diff = 0 then begin
    L.lemma_div_mod (a - b) p;
    assert ((a - b) / p == 0)
  end else begin
    L.lemma_div_mod (a + b) p;
    assert ((a + b) / p == 0 \/ (a + b) / p == 1);
    assert (a + b == p);
    L.small_mod (p - b) p
  end

private let opposite_parity (y:P.felem{y > 0}) : Lemma ((P.prime - y) % 2 == 1 - y % 2) =
  let p = P.prime in
  assert_norm (P.prime % 2 == 1);
  L.lemma_div_mod p 2;
  L.lemma_div_mod y 2;
  let rem = 1 - y % 2 in
  assert (p - y == rem + (p / 2 - y / 2) * 2);
  L.lemma_mod_add_distr rem ((p / 2 - y / 2) * 2) 2;
  L.cancel_mul_mod (p / 2 - y / 2) 2;
  L.small_mod rem 2

#push-options "--using_facts_from '* -Spec.P256.PointOps.fmul -Spec.P256.PointOps.fsqrt -Lib.NatMod'"
private let recover_y_returns_original (x y:P.felem)
  : Lemma (requires P.is_on_curve (x, y))
          (ensures P.recover_y x (P.is_fodd y) == Some y) =
  let root = P.fsqrt (P.fmul y y) in
  sqrt_of_square y;
  equal_square_options root y;
  assert (P.fmul root root == P.fadd (P.fadd (P.fmul (P.fmul x x) x) (P.fmul P.a_coeff x)) P.b_coeff);
  if root <> y then begin
    assert (y > 0);
    L.small_mod (P.prime - y) P.prime;
    assert (root == P.prime - y);
    opposite_parity y;
    L.small_mod y P.prime;
    assert (P.is_fodd root <> P.is_fodd y);
    assert ((P.prime - root) % P.prime == y)
  end
#pop-options

private let tagged_bytes (tag:I.uint8) (size:I.size_nat{size <= 64}) (raw:B.lbytes size)
  : Lemma (let tagged = LS.concat #I.uint8 #1 #size (LS.create 1 tag) raw in
      S.index tagged 0 == tag /\ LS.sub tagged 1 size == raw) =
  let prefix = LS.create 1 tag in
  let tagged = LS.concat #I.uint8 #1 #size prefix raw in
  let part = LS.sub tagged 1 size in
  S.lemma_index_app1 prefix raw 0;
  let same (i:nat{i < size}) : Lemma (S.index part i == S.index raw i) =
    S.lemma_index_app2 prefix raw (1 + i);
    S.lemma_index_slice tagged 1 (1 + size) i in
  FStar.Classical.forall_intro same;
  S.lemma_eq_intro part raw

let raw_uncompressed_round_trip (raw:B.lbytes 64)
  : Lemma (P.pk_uncompressed_to_raw (P.pk_uncompressed_from_raw raw) == Some raw) =
  tagged_bytes (I.u8 0x04) 64 raw;
  assert_norm (R.u8_to_UInt8 (I.u8 0x04) == 4uy)

let raw_compressed_round_trip (raw:B.lbytes 64)
  : Lemma (requires P.validate_public_key raw)
      (ensures P.pk_compressed_to_raw (P.pk_compressed_from_raw raw) == Some raw) =
  match P.aff_point_load raw with
  | None -> ()
  | Some (x, y) ->
      let xb = LS.sub raw 0 32 in
      let yb = LS.sub raw 32 32 in
      let odd = B.nat_from_bytes_be yb % 2 = 1 in
      let tag = if odd then I.u8 0x03 else I.u8 0x02 in
      assert (B.nat_from_bytes_be xb == x /\ B.nat_from_bytes_be yb == y);
      assert_norm (R.u8_to_UInt8 (I.u8 0x03) == 3uy /\ R.u8_to_UInt8 (I.u8 0x02) == 2uy);
      tagged_bytes tag 32 xb;
      recover_y_returns_original x y;
      B.lemma_nat_from_to_bytes_be_preserves_value yb 32;
      LS.lemma_concat2 32 xb 32 yb raw
