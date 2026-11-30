module Tls.X25519Arithmetic

module C = Spec.Curve25519
module M = Lib.NatMod
module Math = FStar.Math.Lemmas
open FStar.Mul
open FStar.Algebra.CommMonoid
open FStar.Tactics.CanonCommSemiring
open FStar.Tactics

#set-options "--fuel 1 --ifuel 1 --z3rlimit 350 --split_queries always"

[@canon_attr]
private let addition : cm C.elem =
  CM C.zero C.fadd (M.lemma_add_mod_one #C.prime)
    (M.lemma_add_mod_assoc #C.prime) (M.lemma_add_mod_comm #C.prime)

noextract let multiplication_identity (x:C.elem) : Lemma (C.fmul x C.one == x) =
  assert_norm (M.one_mod #C.prime == C.one);
  M.lemma_mul_mod_one #C.prime x

[@canon_attr]
private let multiplication : cm C.elem =
  CM C.one C.fmul multiplication_identity
    (M.lemma_mul_mod_assoc #C.prime) (M.lemma_mul_mod_comm #C.prime)

noextract let opposite (x:C.elem) : C.elem = (-x) % C.prime

noextract let additive_inverse (x:C.elem) : Lemma (C.fadd x (opposite x) == C.zero) =
  Math.lemma_mod_add_distr x (-x) C.prime;
  Math.small_mod 0 C.prime

noextract val times_zero : mult_zero_l_lemma C.elem addition multiplication
let times_zero x =
  assert_norm (forall x. C.fmul C.zero x == C.zero)

[@canon_attr]
private let field_ring : cr C.elem =
  CR addition multiplication opposite additive_inverse (M.lemma_mod_distributivity_add_right #C.prime)
    times_zero

noextract let square (x:C.elem) : C.elem = C.fmul x x
noextract let two : C.elem = C.fadd C.one C.one
noextract let four : C.elem = C.fadd two two

noextract let subtraction (a b:C.elem) : Lemma (C.fsub a b == C.fadd a (opposite b)) =
  Math.lemma_mod_add_distr a (-b) C.prime

private let curve_quadratic (x z:C.elem) : C.elem =
  C.fadd (C.fadd (square x) (C.fmul 486662 (C.fmul x z))) (square z)

noextract let ring_eq () : Tac unit =
  norm [delta_only [`%square; `%two; `%four; `%C.one; `%curve_quadratic]];
  canon_semiring field_ring;
  trefl ()

private let denominator_polynomial (x z a24:C.elem)
  : Lemma
      (C.fadd (square (C.fadd x z)) (C.fmul (C.fmul four (C.fmul x z)) a24) ==
        C.fadd (C.fadd (square x) (C.fmul (C.fadd (C.fmul four a24) two) (C.fmul x z))) (square z)) =
  assert (C.fadd (square (C.fadd x z)) (C.fmul (C.fmul four (C.fmul x z)) a24) ==
    C.fadd (C.fadd (square x) (C.fmul (C.fadd (C.fmul four a24) two) (C.fmul x z))) (square z))
    by (ring_eq ())

(* Polynomial forms of projective doubling and differential addition. *)
let double_coordinates (x z:C.elem)
  : Lemma
      (C.double (x, z) ==
        (square (C.fsub (square x) (square z)),
         C.fmul (C.fmul 4 (C.fmul x z))
           (C.fadd (C.fadd (square x) (C.fmul 486662 (C.fmul x z))) (square z)))) =
  let a = C.fadd x z in
  let b = C.fadd x (opposite z) in
  let aa = square a in
  let bb = square b in
  let e = C.fadd aa (opposite bb) in
  let a24:C.elem = 121665 in
  subtraction x z;
  subtraction aa bb;
  subtraction (square x) (square z);
  assert (C.double (x,z) == (C.fmul aa bb, C.fmul e (C.fadd aa (C.fmul e a24))));
  assert_norm (four == 4 /\ C.fadd (C.fmul four 121665) two == 486662);
  assert (C.fmul (square (C.fadd x z)) (square (C.fadd x (opposite z))) ==
    square (C.fadd (square x) (opposite (square z)))) by (ring_eq ());
  assert (C.fadd (square (C.fadd x z)) (opposite (square (C.fadd x (opposite z)))) ==
    C.fmul four (C.fmul x z)) by (ring_eq ());
  denominator_polynomial x z a24

let differential_add_coordinates (u x z y w:C.elem)
  : Lemma
      (snd (C.add_and_double (u, C.one) (x, z) (y, w)) ==
        (C.fmul 4 (square (C.fsub (C.fmul x y) (C.fmul z w))),
         C.fmul (C.fmul 4 u) (square (C.fsub (C.fmul x w) (C.fmul z y))))) =
  let a = C.fadd x z in
  let b = C.fadd x (opposite z) in
  let c = C.fadd y w in
  let d = C.fadd y (opposite w) in
  let da = C.fmul d a in
  let cb = C.fmul c b in
  subtraction x z;
  subtraction y w;
  subtraction da cb;
  subtraction (C.fmul x y) (C.fmul z w);
  subtraction (C.fmul x w) (C.fmul z y);
  assert (snd (C.add_and_double (u, C.one) (x, z) (y, w)) ==
    (square (C.fadd da cb), C.fmul (square (C.fadd da (opposite cb))) u));
  assert_norm (four == 4);
  assert (square (C.fadd (C.fmul (C.fadd y (opposite w)) (C.fadd x z))
                        (C.fmul (C.fadd y w) (C.fadd x (opposite z)))) ==
    C.fmul four (square (C.fadd (C.fmul x y) (opposite (C.fmul z w))))) by (ring_eq ());
  assert (C.fmul (square (C.fadd (C.fmul (C.fadd y (opposite w)) (C.fadd x z))
                       (opposite (C.fmul (C.fadd y w) (C.fadd x (opposite z)))))) u ==
    C.fmul (C.fmul four u) (square (C.fadd (C.fmul x w) (opposite (C.fmul z y))))) by (ring_eq ())

let differential_add_symmetric (u:C.elem) (left right:C.proj_point)
  : Lemma
      (snd (C.add_and_double (u, C.one) left right) ==
        snd (C.add_and_double (u, C.one) right left)) =
  let x, z = left in
  let y, w = right in
  differential_add_coordinates u x z y w;
  differential_add_coordinates u y w x z;
  M.lemma_mul_mod_comm #C.prime x y;
  M.lemma_mul_mod_comm #C.prime z w;
  subtraction (C.fmul x w) (C.fmul z y);
  subtraction (C.fmul y z) (C.fmul w x);
  assert (square (C.fadd (C.fmul x w) (opposite (C.fmul z y))) ==
          square (C.fadd (C.fmul y z) (opposite (C.fmul w x)))) by (ring_eq ())

noextract let scale_point (factor:C.elem) (point:C.proj_point) : C.proj_point =
  let x, z = point in
  (C.fmul factor x, C.fmul factor z)

let doubling_rescales (factor:C.elem) (point:C.proj_point)
  : Lemma
      (C.double (scale_point factor point) ==
        scale_point (square (square factor)) (C.double point)) =
  let x, z = point in
  let sx, sz = scale_point factor point in
  double_coordinates x z;
  double_coordinates sx sz;
  subtraction (square x) (square z);
  subtraction (square sx) (square sz);
  assert (square (C.fadd (square (C.fmul factor x)) (opposite (square (C.fmul factor z)))) ==
    C.fmul (square (square factor)) (square (C.fadd (square x) (opposite (square z))))) by (ring_eq ());
  assert (curve_quadratic (C.fmul factor x) (C.fmul factor z) ==
    C.fmul (square factor) (curve_quadratic x z)) by (ring_eq ());
  assert (C.fmul (C.fmul 4 (C.fmul (C.fmul factor x) (C.fmul factor z)))
      (C.fmul (square factor) (curve_quadratic x z)) ==
    C.fmul (square (square factor)) (C.fmul (C.fmul 4 (C.fmul x z)) (curve_quadratic x z))) by (ring_eq ())

let differential_addition_rescales (u left_factor right_factor:C.elem) (left right:C.proj_point)
  : Lemma
      (snd (C.add_and_double (u, C.one) (scale_point left_factor left) (scale_point right_factor right)) ==
        scale_point (square (C.fmul left_factor right_factor))
          (snd (C.add_and_double (u, C.one) left right))) =
  let x, z = left in
  let y, w = right in
  let sx, sz = scale_point left_factor left in
  let sy, sw = scale_point right_factor right in
  differential_add_coordinates u x z y w;
  differential_add_coordinates u sx sz sy sw;
  subtraction (C.fmul x y) (C.fmul z w);
  subtraction (C.fmul x w) (C.fmul z y);
  subtraction (C.fmul sx sy) (C.fmul sz sw);
  subtraction (C.fmul sx sw) (C.fmul sz sy);
  let factored_difference (a b c d:C.elem)
    : Lemma
        (C.fadd (C.fmul (C.fmul left_factor a) (C.fmul right_factor b))
           (opposite (C.fmul (C.fmul left_factor c) (C.fmul right_factor d))) ==
         C.fmul (C.fmul left_factor right_factor) (C.fadd (C.fmul a b) (opposite (C.fmul c d)))) =
    assert
      (C.fadd (C.fmul (C.fmul left_factor a) (C.fmul right_factor b))
         (opposite (C.fmul (C.fmul left_factor c) (C.fmul right_factor d))) ==
       C.fmul (C.fmul left_factor right_factor) (C.fadd (C.fmul a b) (opposite (C.fmul c d))))
      by (ring_eq ()) in
  factored_difference x y z w;
  factored_difference x w z y;
  let product = C.fmul left_factor right_factor in
  let squared_rescales (multiplier diff:C.elem)
    : Lemma (C.fmul multiplier (square (C.fmul product diff)) ==
        C.fmul (square product) (C.fmul multiplier (square diff))) =
    assert (C.fmul multiplier (square (C.fmul product diff)) ==
      C.fmul (square product) (C.fmul multiplier (square diff))) by (ring_eq ()) in
  squared_rescales 4 (C.fadd (C.fmul x y) (opposite (C.fmul z w)));
  squared_rescales (C.fmul 4 u) (C.fadd (C.fmul x w) (opposite (C.fmul z y)))
