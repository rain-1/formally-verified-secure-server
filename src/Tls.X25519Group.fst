module Tls.X25519Group

module C = Spec.Curve25519
module Curve = Tls.X25519Curve
module Euclid = FStar.Math.Euclid
module LE = Lib.Exponentiation.Definition
module Ladder = Tls.X25519Ladder
module Scalar = Tls.X25519Scalar
module X = Tls.X25519
module Math = FStar.Math.Lemmas
module Prime = Tls.X25519Prime
module Spec = Tls.Spec
open FStar.Mul

#set-options "--fuel 2 --ifuel 1 --z3rlimit 300 --split_queries always --using_facts_from '* -Lib.NatMod -Spec.Curve25519.add_and_double -Spec.Curve25519.double -Spec.Curve25519.fadd -Spec.Curve25519.fsub -Spec.Curve25519.fmul -Spec.Curve25519.finv'"

type point = p:Curve.curve_point{Curve.on_curve p}

(* Closure, identity, commutativity and inverse come from the affine model. *)
noextract let affine_associativity : prop =
  forall (a b c:point).
    Curve.affine_add (Curve.affine_add a b) c ==
    Curve.affine_add a (Curve.affine_add b c)

type curve_laws = squash (Euclid.is_prime C.prime /\ affine_associativity)

private let curve_group (laws:curve_laws) : LE.abelian_group point =
  let add (a b:point) : point =
    Curve.affine_addition_stays_on_curve a b;
    Curve.affine_add a b in
  let inverse (a:point) : point =
    Curve.affine_negation_stays_on_curve a;
    Curve.affine_negate a in
  let infinity:point = Curve.Infinity in
  let cm : LE.comm_monoid point = {
    LE.one = infinity;
    LE.mul = add;
    LE.lemma_one = (fun (a:point) -> ());
    LE.lemma_mul_assoc = (fun (a b c:point) ->
      assert (affine_associativity);
      assert (Curve.affine_add (Curve.affine_add a b) c == Curve.affine_add a (Curve.affine_add b c)));
    LE.lemma_mul_comm = (fun (a b:point) -> Curve.affine_addition_commutes a b);
  } in
  {
    LE.cm = cm;
    LE.inverse = inverse;
    LE.lemma_inverse = (fun (a:point) ->
      Curve.affine_additive_inverse a;
      Curve.affine_addition_commutes (Curve.affine_negate a) a);
  }

noextract let point_multiple (laws:curve_laws) (base:point) (n:nat) : point =
  LE.pow (curve_group laws).LE.cm base n

private let add_multiples (laws:curve_laws) (base:point) (a b:nat)
  : Lemma (Curve.affine_add (point_multiple laws base a) (point_multiple laws base b) ==
      point_multiple laws base (a + b)) =
  LE.lemma_pow_add (curve_group laws).LE.cm base a b

private let double_is_self_addition (p:point)
  : Lemma (Curve.affine_double p == Curve.affine_add p p) =
  match p with
  | Curve.Infinity -> ()
  | Curve.Affine _ -> ()

private let double_multiple (laws:curve_laws) (base:point) (n:nat)
  : Lemma (Curve.affine_double (point_multiple laws base n) == point_multiple laws base (n + n)) =
  double_is_self_addition (point_multiple laws base n);
  add_multiples laws base n n

private let adjacent_multiple_difference (laws:curve_laws) (base:point) (n:nat)
  : Lemma
      (Curve.affine_add (point_multiple laws base n) (Curve.affine_negate (point_multiple laws base (n + 1))) ==
        Curve.affine_negate base) =
  let group = curve_group laws in
  LE.lemma_pow_neg_add group base n (- (n + 1));
  LE.lemma_pow1 group.LE.cm base

private let scalar_prefix (scalar:C.scalar) (length:nat{length <= 255}) : nat =
  Scalar.clamped_scalar scalar / pow2 (255 - length)

private let scalar_prefix_step (scalar:C.scalar) (length:nat{length < 255})
  : Lemma
      (scalar_prefix scalar (length + 1) ==
        2 * scalar_prefix scalar length + Scalar.clamped_scalar scalar / pow2 (254 - length) % 2) =
  let value = Scalar.clamped_scalar scalar in
  let shift = 254 - length in
  Math.pow2_double_mult shift;
  Math.division_multiplication_lemma value (pow2 shift) 2;
  Math.lemma_div_mod (value / pow2 shift) 2

(* The adjacent multiples differ by the fixed base point at every bit. *)
noextract let rec ladder_represents_multiples (laws:curve_laws) (base:point) (scalar:C.scalar)
    (length:nat{length <= 255})
  : Lemma
      (requires Curve.point_u base <> 0)
      (ensures
        (let left, right = Ladder.ladder_prefix (Curve.point_u base) scalar length in
         let prefix = scalar_prefix scalar length in
         Curve.represents left (point_multiple laws base prefix) /\
         Curve.represents right (point_multiple laws base (prefix + 1))))
      (decreases length) =
  match base with
  | Curve.Infinity -> ()
  | Curve.Affine (u, v) ->
      if length = 0 then begin
        let group = curve_group laws in
        Math.small_div (Scalar.clamped_scalar scalar) (pow2 255);
        LE.lemma_pow0 group.LE.cm base;
        LE.lemma_pow1 group.LE.cm base;
        assert (scalar_prefix scalar length == 0);
        assert (point_multiple laws base 0 == Curve.Infinity);
        assert (point_multiple laws base 1 == base);
        let infinity = Curve.canonical_coordinates Curve.Infinity in
        let encoded_base = Curve.canonical_coordinates base in
        assert (infinity == (C.one, C.zero) /\ encoded_base == (u, C.one));
        assert (Ladder.ladder_prefix u scalar length == (infinity, encoded_base))
      end else begin
        let i = length - 1 in
        let n = scalar_prefix scalar i in
        let a = point_multiple laws base n in
        let b = point_multiple laws base (n + 1) in
        let left, right = Ladder.ladder_prefix u scalar i in
        ladder_represents_multiples laws base scalar i;
        adjacent_multiple_difference laws base n;
        Curve.projective_differential_addition_refines_affine a b left right u (Tls.X25519Arithmetic.opposite v);
        add_multiples laws base n (n + 1);
        scalar_prefix_step scalar i;
        Ladder.prefix_uses_doubling_and_differential_addition u scalar i;
        if Scalar.clamped_scalar scalar / pow2 (254 - i) % 2 = 1 then begin
          Curve.projective_double_refines_affine b right;
          double_multiple laws base (n + 1)
        end else begin
          Curve.projective_double_refines_affine a left;
          double_multiple laws base n
        end
      end

private let even_multiple_of_zero_coordinate (laws:curve_laws) (base:point) (scalar:C.scalar)
  : Lemma
      (requires Curve.point_u base == 0)
      (ensures point_multiple laws base (Scalar.clamped_scalar scalar) == Curve.Infinity) =
  let group = curve_group laws in
  let n = Scalar.clamped_scalar scalar in
  let half = n / 2 in
  Scalar.clamped_scalar_is_multiple_of_eight scalar;
  Math.modulo_modulo_lemma n 2 4;
  Math.lemma_div_mod n 2;
  LE.lemma_pow1 group.LE.cm base;
  double_multiple laws base 1;
  Curve.doubling_a_point_with_zero_u base;
  LE.lemma_pow_mul group.LE.cm base 2 half;
  LE.lemma_pow_one group.LE.cm half

let ladder_coordinate_is_scalar_multiple (laws:curve_laws) (base:point) (scalar:C.scalar)
  : Lemma
      (X.scalar_mult_u (Curve.point_u base) scalar ==
        Curve.point_u (point_multiple laws base (Scalar.clamped_scalar scalar))) =
  let u = Curve.point_u base in
  if u = 0 then begin
    X.zero_input_has_zero_coordinate scalar;
    even_multiple_of_zero_coordinate laws base scalar
  end else begin
    ladder_represents_multiples laws base scalar 255;
    assert_norm (pow2 0 == 1);
    Ladder.ladder_follows_scalar_bits u scalar;
    Curve.represented_coordinate (point_multiple laws base (Scalar.clamped_scalar scalar))
      (C.montgomery_ladder u scalar)
  end

private let shared_secrets_agree_under_curve_laws (laws:curve_laws) (local remote:X.scalar_bytes)
  : Lemma
      (Spec.x25519_shared local (Spec.x25519_public remote) ==
        Spec.x25519_shared remote (Spec.x25519_public local)) =
  let group = curve_group laws in
  Curve.basepoint_on_curve ();
  let base = Curve.basepoint in
  let left = Spec.lift local in
  let right = Spec.lift remote in
  let a = Scalar.clamped_scalar left in
  let b = Scalar.clamped_scalar right in
  ladder_coordinate_is_scalar_multiple laws base left;
  ladder_coordinate_is_scalar_multiple laws base right;
  ladder_coordinate_is_scalar_multiple laws (point_multiple laws base a) right;
  ladder_coordinate_is_scalar_multiple laws (point_multiple laws base b) left;
  LE.lemma_pow_mul group.LE.cm base a b;
  LE.lemma_pow_mul group.LE.cm base b a;
  X.agreement_is_coordinate_equality local remote

let proved_curve_laws () : GTot curve_laws =
  Prime.curve25519_is_prime ();
  let associates (a b c:point)
    : Lemma (Curve.affine_add (Curve.affine_add a b) c == Curve.affine_add a (Curve.affine_add b c)) =
    Curve.affine_addition_associates a b c in
  FStar.Classical.forall_intro_3 #point #(fun _ -> point) #(fun _ _ -> point)
    #(fun a b c -> Curve.affine_add (Curve.affine_add a b) c == Curve.affine_add a (Curve.affine_add b c))
    associates;
  ()

let shared_secrets_agree (local remote:X.scalar_bytes)
  : Lemma
      (Spec.x25519_shared local (Spec.x25519_public remote) ==
        Spec.x25519_shared remote (Spec.x25519_public local)) =
  shared_secrets_agree_under_curve_laws (proved_curve_laws ()) local remote
