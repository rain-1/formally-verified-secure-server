module Tls.P256Group

module P = Spec.P256
module PL = Spec.P256.Lemmas
module L = Lib.Exponentiation
module LE = Lib.Exponentiation.Definition
module SE = Spec.Exponentiation
module Math = FStar.Math.Lemmas
module E = FStar.Math.Euclid
module M = Lib.NatMod
module Pri = Tls.P256Prime
open FStar.Mul

#set-options "--fuel 1 --ifuel 1 --split_queries always --z3rlimit 80"

(* The pinned projection sends every projective point at infinity to the affine identity. *)
let infinity_projects_to_identity (point:P.proj_point)
  : Lemma
      (requires P.is_point_at_inf point)
      (ensures P.to_aff_point point == P.aff_point_at_inf) =
  let x, y, z = point in
  Pri.p256_modulus_is_prime ();
  assert_norm (2 < P.prime);
  M.lemma_div_mod_prime_is_zero #P.prime x z;
  M.lemma_div_mod_prime_is_zero #P.prime y z

(* Compute the base-point order in the pinned projective group. *)
private let rec multiply_by_bits (#t:Type) (ops:SE.concrete_ops t) (base:t) (n:nat) : Tot t (decreases n) =
  if n = 0 then ops.SE.one ()
  else
    let doubled = ops.SE.sqr (multiply_by_bits ops base (n / 2)) in
    if n % 2 = 0 then doubled else ops.SE.mul base doubled

private let rec multiply_by_bits_correct (#t:Type) (ops:SE.concrete_ops t) (base:t) (n:nat)
  : Lemma
      (ensures ops.SE.to.SE.refl (multiply_by_bits ops base n) ==
        LE.pow ops.SE.to.SE.comm_monoid (ops.SE.to.SE.refl base) n)
      (decreases n) =
  let monoid = ops.SE.to.SE.comm_monoid in
  let reflect = ops.SE.to.SE.refl in
  let start = reflect base in
  if n = 0 then begin
    let identity = ops.SE.one () in
    LE.lemma_pow0 monoid start;
    assert (multiply_by_bits ops base n == identity)
  end else begin
    let half = n / 2 in
    let partial = multiply_by_bits ops base half in
    multiply_by_bits_correct ops base half;
    let twice = ops.SE.sqr partial in
    LE.lemma_pow_add monoid start half half;
    Math.lemma_div_mod n 2;
    if n % 2 = 0 then begin
      assert (multiply_by_bits ops base n == twice)
    end else begin
      let plus = ops.SE.mul base twice in
      LE.lemma_pow1 monoid start;
      LE.lemma_pow_add monoid start 1 (half + half);
      assert (multiply_by_bits ops base n == plus)
    end
  end

let order_annihilates_base_point ()
  : Lemma (LE.pow P.mk_p256_comm_monoid (P.to_aff_point_c P.base_point_c) P.order == P.aff_point_at_inf) =
  let computed = multiply_by_bits P.mk_p256_concrete_ops P.base_point_c P.order in
  assert_norm (P.is_point_at_inf (multiply_by_bits P.mk_p256_concrete_ops P.base_point_c P.order));
  infinity_projects_to_identity computed;
  multiply_by_bits_correct P.mk_p256_concrete_ops P.base_point_c P.order

#set-options "--fuel 1 --ifuel 1 --split_queries always --z3rlimit 100"

let pow_of_base (n:P.qelem)
  : Lemma (P.to_aff_point_c (P.point_mul_g n) ==
      L.pow P.mk_p256_comm_monoid (P.to_aff_point_c P.base_point_c) n) =
  let ops = P.mk_p256_concrete_ops in
  let g = P.base_point_c in
  assert (n < pow2 256);
  SE.exp_fw_lemma ops g 256 n 4;
  L.exp_fw_lemma P.mk_p256_comm_monoid (P.to_aff_point_c g) 256 n 4

let double_pow (a b:P.qelem) (public_point:P.proj_point_c)
  : Lemma (P.to_aff_point_c (P.point_mul_double_g a b public_point) ==
      P.aff_point_add (L.pow P.mk_p256_comm_monoid (P.to_aff_point_c P.base_point_c) a)
        (L.pow P.mk_p256_comm_monoid (P.to_aff_point_c public_point) b)) =
  let ops = P.mk_p256_concrete_ops in
  let g = P.base_point_c in
  assert (a < pow2 256 /\ b < pow2 256);
  SE.exp_double_fw_lemma ops g 256 a public_point b 5;
  L.exp_double_fw_lemma P.mk_p256_comm_monoid (P.to_aff_point_c g) 256 a (P.to_aff_point_c public_point) b 5

let reduces_scalar_mod_order (n:nat)
  : Lemma
      (requires L.pow P.mk_p256_comm_monoid (P.to_aff_point_c P.base_point_c) P.order == P.aff_point_at_inf)
      (ensures L.pow P.mk_p256_comm_monoid (P.to_aff_point_c P.base_point_c) n ==
        L.pow P.mk_p256_comm_monoid (P.to_aff_point_c P.base_point_c) (n % P.order)) =
  Tls.Primality.repeat_period P.mk_p256_comm_monoid (P.to_aff_point_c P.base_point_c) P.order n

let double_pow_matches_nonce (a b key nonce:P.qelem) (public_point:P.proj_point_c)
  : Lemma
      (requires
        L.pow P.mk_p256_comm_monoid (P.to_aff_point_c P.base_point_c) P.order == P.aff_point_at_inf /\
        P.to_aff_point_c public_point == P.to_aff_point_c (P.point_mul_g key) /\
        P.qadd a (P.qmul b key) == nonce)
      (ensures P.to_aff_point_c (P.point_mul_double_g a b public_point) ==
        P.to_aff_point_c (P.point_mul_g nonce)) =
  let group = P.mk_p256_comm_monoid in
  let base = P.to_aff_point_c P.base_point_c in
  pow_of_base key;
  pow_of_base nonce;
  double_pow a b public_point;
  L.lemma_pow_mul group base key b;
  L.lemma_pow_add group base a (key * b);
  Math.lemma_mod_add_distr a (key * b) P.order;
  assert ((a + key * b) % P.order == nonce);
  reduces_scalar_mod_order (a + key * b)

let valid_multiple_is_finite (index:P.qelem{index > 0})
  : Lemma (P.is_on_curve (P.to_aff_point (P.point_mul_g index)) /\
      not (P.is_point_at_inf (P.point_mul_g index))) =
  let monoid = P.mk_p256_comm_monoid in
  let base = P.to_aff_point_c P.base_point_c in
  let point = P.point_mul_g index in
  let affine = P.to_aff_point_c point in
  PL.base_point_inv ();
  assert_norm (P.g_x <> 0);
  assert (base <> monoid.LE.one);
  Pri.p256_order_is_prime ();
  order_annihilates_base_point ();
  pow_of_base index;
  if P.is_aff_point_at_inf affine then begin
    assert (affine == P.aff_point_at_inf);
    Tls.Primality.prime_period_divides monoid base P.order index;
    E.divides_mod index P.order;
    Math.small_mod index P.order
  end;
  if P.is_point_at_inf point then infinity_projects_to_identity point
