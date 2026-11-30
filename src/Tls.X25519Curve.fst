module Tls.X25519Curve

module C = Spec.Curve25519
module M = Lib.NatMod
module Math = FStar.Math.Lemmas
open FStar.Mul
open FStar.Tactics
open Tls.X25519Arithmetic

#set-options "--fuel 1 --ifuel 1 --z3rlimit 350 --split_queries always"

module Euclid = FStar.Math.Euclid

(* Affine Curve25519 points and their projective x-coordinate representations. *)
type curve_point =
  | Infinity
  | Affine of C.elem & C.elem

private let curve_a : C.elem = 486662
private let three : C.elem = C.fadd two C.one

private let curve_rhs (a x:C.elem) : C.elem =
  C.fmul x (C.fadd (C.fadd (square x) (C.fmul a x)) C.one)

noextract let on_curve (p:curve_point) : prop =
  match p with
  | Infinity -> True
  | Affine (x, y) -> square y == curve_rhs curve_a x

noextract let represents (encoded:C.proj_point) (p:curve_point) : prop =
  let x, z = encoded in
  match p with
  | Infinity -> z == C.zero /\ x <> C.zero
  | Affine (u, _) -> z <> C.zero /\ x == C.fmul u z

private let tangent_numerator (a x:C.elem) : C.elem =
  C.fadd (C.fadd (C.fmul three (square x)) (C.fmul (C.fmul two a) x)) C.one

noextract let affine_double (p:curve_point) : curve_point =
  match p with
  | Infinity -> Infinity
  | Affine (x, y) ->
      if y = C.zero then Infinity
      else
        let slope = C.fmul (tangent_numerator curve_a x) (C.finv (C.fmul two y)) in
        let u = C.fsub (square slope) (C.fadd curve_a (C.fmul two x)) in
        Affine (u, C.fsub (C.fmul slope (C.fsub x u)) y)

private let product_is_zero (a b:C.elem)
  : Lemma (requires Euclid.is_prime C.prime)
          (ensures C.fmul a b == C.zero <==> a == C.zero \/ b == C.zero) =
  M.lemma_mul_mod_prime_zero #C.prime a b;
  Math.small_mod a C.prime;
  Math.small_mod b C.prime

private let subtract_and_restore (a b:C.elem)
  : Lemma (C.fadd (C.fsub a b) b == a) =
  subtraction a b;
  assert (C.fadd (C.fadd a (opposite b)) b == a) by (ring_eq ())

private let subtract_added (a b:C.elem)
  : Lemma (C.fsub (C.fadd a b) b == a) =
  subtraction (C.fadd a b) b;
  assert (C.fadd (C.fadd a b) (opposite b) == a) by (ring_eq ())

private let square_product (a b:C.elem)
  : Lemma (square (C.fmul a b) == C.fmul (square a) (square b)) =
  assert (square (C.fmul a b) == C.fmul (square a) (square b)) by (ring_eq ())

private let tangent_polynomial (a x:C.elem)
  : Lemma
      (square (tangent_numerator a x) ==
        C.fadd (square (C.fsub (square x) C.one))
          (C.fmul (C.fadd a (C.fmul two x)) (C.fmul four (curve_rhs a x)))) =
  subtraction (square x) C.one;
  assert (square (tangent_numerator a x) ==
    C.fadd (square (C.fadd (square x) (opposite C.one)))
      (C.fmul (C.fadd a (C.fmul two x)) (C.fmul four (curve_rhs a x))))
    by (norm [delta_only [`%tangent_numerator; `%three; `%curve_rhs]]; ring_eq ())

private let normalized_input (x:C.elem)
  : Lemma (C.double (x, C.one) ==
      (square (C.fsub (square x) C.one), C.fmul four (curve_rhs curve_a x))) =
  double_coordinates x C.one;
  multiplication_identity x;
  assert_norm (square C.one == C.one /\ four == 4);
  assert (C.fmul (C.fmul four x)
    (C.fadd (C.fadd (square x) (C.fmul curve_a x)) C.one) ==
      C.fmul four (curve_rhs curve_a x))
    by (norm [delta_only [`%curve_rhs]]; ring_eq ())

private let normalized_double_nonzero_y (x y:C.elem)
  : Lemma
      (requires Euclid.is_prime C.prime /\ on_curve (Affine (x, y)) /\ y <> C.zero)
      (ensures represents (C.double (x, C.one)) (affine_double (Affine (x, y)))) =
  let denominator = C.fmul two y in
  let numerator = tangent_numerator curve_a x in
  let slope = C.fmul numerator (C.finv denominator) in
  let correction = C.fadd curve_a (C.fmul two x) in
  let z2 = square denominator in
  let x2 = square (C.fsub (square x) C.one) in
  assert_norm (two == 2 /\ square two == four);
  product_is_zero two y;
  assert (denominator <> C.zero);
  M.lemma_div_mod_eq_mul_mod #C.prime numerator denominator slope;
  assert (C.fmul slope denominator == numerator);
  square_product slope denominator;
  square_product two y;
  product_is_zero denominator denominator;
  normalized_input x;
  tangent_polynomial curve_a x;
  assert (C.double (x, C.one) == (x2, z2));
  assert (square numerator == C.fadd x2 (C.fmul correction z2));
  M.lemma_mod_distributivity_sub_left #C.prime (square slope) correction z2;
  subtract_added x2 (C.fmul correction z2)

private let square_opposite (x:C.elem)
  : Lemma (square (opposite x) == square x) =
  assert (square (opposite x) == square x) by (ring_eq ())

private let double_numerator_nonzero_at_y_zero (x:C.elem)
  : Lemma (requires Euclid.is_prime C.prime /\ on_curve (Affine (x, C.zero)))
          (ensures square (C.fsub (square x) C.one) <> C.zero) =
  let difference = C.fsub (square x) C.one in
  product_is_zero difference difference;
  if difference = C.zero then begin
    subtract_and_restore (square x) C.one;
    M.lemma_add_mod_one #C.prime C.one;
    assert (square x == C.one);
    product_is_zero x x;
    assert (x <> C.zero);
    let ax = C.fmul curve_a x in
    let sum = C.fadd (C.fadd (square x) ax) C.one in
    product_is_zero x sum;
    assert_norm (square C.zero == C.zero);
    assert (sum == C.zero);
    assert (C.fadd (C.fadd C.one ax) C.one == C.fadd two ax) by (ring_eq ());
    assert (C.fadd two ax == C.zero);
    M.lemma_add_mod_comm #C.prime ax two;
    assert (C.fadd (C.fadd ax two) (opposite two) == ax) by (ring_eq ());
    M.lemma_add_mod_one #C.prime (opposite two);
    assert (ax == opposite two);
    square_opposite two;
    square_product curve_a x;
    multiplication_identity (square curve_a);
    assert_norm (square curve_a <> square two)
  end

let normalized_double (x y:C.elem)
  : Lemma (requires Euclid.is_prime C.prime /\ on_curve (Affine (x, y)))
          (ensures represents (C.double (x, C.one)) (affine_double (Affine (x, y)))) =
  if y = C.zero then begin
    normalized_input x;
    double_numerator_nonzero_at_y_zero x;
    assert_norm (square C.zero == C.zero /\ C.fmul four C.zero == C.zero)
  end else normalized_double_nonzero_y x y

private let representation_rescales (factor:C.elem) (point:C.proj_point) (p:curve_point)
  : Lemma (requires Euclid.is_prime C.prime /\ factor <> C.zero /\ represents point p)
          (ensures represents (scale_point factor point) p) =
  let x, z = point in
  product_is_zero factor x;
  product_is_zero factor z;
  match p with
  | Infinity -> ()
  | Affine (u, _) ->
      assert (C.fmul factor (C.fmul u z) == C.fmul u (C.fmul factor z)) by (ring_eq ())

#push-options "--using_facts_from '* -Spec.Curve25519.double -Spec.Curve25519.add_and_double -Lib.NatMod.pow_mod'"
let projective_double_refines_affine (p:curve_point) (point:C.proj_point)
  : Lemma (requires Euclid.is_prime C.prime /\ on_curve p /\ represents point p)
          (ensures represents (C.double point) (affine_double p)) =
  let x, z = point in
  match p with
  | Infinity ->
      double_coordinates C.one C.zero;
      assert_norm (square (C.fsub (square C.one) (square C.zero)) == C.one /\
        C.fmul 4 (C.fmul C.one C.zero) == C.zero /\
        C.fadd (C.fadd (square C.one) (C.fmul 486662 (C.fmul C.one C.zero))) (square C.zero) == C.one);
      multiplication_identity C.zero;
      multiplication_identity x;
      M.lemma_mul_mod_comm #C.prime x C.zero;
      times_zero x;
      assert (scale_point x (C.one, C.zero) == point);
      doubling_rescales x (C.one, C.zero);
      product_is_zero x x;
      product_is_zero (square x) (square x);
      representation_rescales (square (square x)) (C.one, C.zero) Infinity
  | Affine (u, v) ->
      normalized_double u v;
      M.lemma_mul_mod_comm #C.prime u z;
      multiplication_identity z;
      assert (scale_point z (u, C.one) == point);
      doubling_rescales z (u, C.one);
      product_is_zero z z;
      product_is_zero (square z) (square z);
      representation_rescales (square (square z)) (C.double (u, C.one)) (affine_double p)
#pop-options

private let line_y (x y slope u:C.elem) : C.elem =
  C.fadd y (C.fmul slope (C.fsub u x))

private let line_intersection_polynomial (a x y slope u:C.elem)
  : Lemma
      (C.fsub (curve_rhs a u) (square (line_y x y slope u)) ==
        C.fadd
          (C.fadd (C.fsub (curve_rhs a x) (square y))
            (C.fmul (C.fsub u x)
              (C.fsub (tangent_numerator a x) (C.fmul (C.fmul two y) slope))))
          (C.fmul (square (C.fsub u x))
            (C.fsub (C.fadd (C.fadd u (C.fmul two x)) a) (square slope)))) =
  subtraction u x;
  subtraction (curve_rhs a x) (square y);
  subtraction (curve_rhs a u) (square (line_y x y slope u));
  subtraction (tangent_numerator a x) (C.fmul (C.fmul two y) slope);
  subtraction (C.fadd (C.fadd u (C.fmul two x)) a) (square slope);
  assert (C.fadd (curve_rhs a u)
          (opposite (square (C.fadd y (C.fmul slope (C.fadd u (opposite x)))))) ==
        C.fadd
          (C.fadd (C.fadd (curve_rhs a x) (opposite (square y)))
            (C.fmul (C.fadd u (opposite x))
              (C.fadd (tangent_numerator a x) (opposite (C.fmul (C.fmul two y) slope)))))
          (C.fmul (square (C.fadd u (opposite x)))
            (C.fadd (C.fadd (C.fadd u (C.fmul two x)) a) (opposite (square slope)))))
    by (norm [delta_only [`%curve_rhs; `%tangent_numerator; `%three]]; ring_eq ())

private let subtraction_is_zero (a b:C.elem)
  : Lemma (C.fsub a b == C.zero <==> a == b) =
  subtract_and_restore a b;
  M.lemma_add_mod_one #C.prime b;
  Math.small_mod 0 C.prime

let affine_double_stays_on_curve (p:curve_point)
  : Lemma (requires Euclid.is_prime C.prime /\ on_curve p)
          (ensures on_curve (affine_double p)) =
  match p with
  | Infinity -> ()
  | Affine (x, y) ->
      if y <> C.zero then begin
        let denominator = C.fmul two y in
        let numerator = tangent_numerator curve_a x in
        let slope = C.fmul numerator (C.finv denominator) in
        let correction = C.fadd curve_a (C.fmul two x) in
        let u = C.fsub (square slope) correction in
        assert_norm (two == 2);
        product_is_zero two y;
        M.lemma_div_mod_eq_mul_mod #C.prime numerator denominator slope;
        M.lemma_mul_mod_comm #C.prime slope denominator;
        line_intersection_polynomial curve_a x y slope u;
        subtract_and_restore (square slope) correction;
        M.lemma_add_mod_comm #C.prime curve_a (C.fmul two x);
        M.lemma_add_mod_assoc #C.prime u (C.fmul two x) curve_a;
        assert (C.fadd (C.fadd u (C.fmul two x)) curve_a == square slope);
        subtraction_is_zero (curve_rhs curve_a x) (square y);
        subtraction_is_zero numerator (C.fmul denominator slope);
        subtraction_is_zero (C.fadd (C.fadd u (C.fmul two x)) curve_a) (square slope);
        assert (C.fsub (curve_rhs curve_a u) (square (line_y x y slope u)) == C.zero);
        subtraction_is_zero (curve_rhs curve_a u) (square (line_y x y slope u));
        let v = C.fsub (C.fmul slope (C.fsub x u)) y in
        subtraction u x;
        subtraction x u;
        subtraction (C.fmul slope (C.fsub x u)) y;
        assert (C.fadd (C.fmul slope (C.fadd x (opposite u))) (opposite y) ==
          opposite (C.fadd y (C.fmul slope (C.fadd u (opposite x))))) by (ring_eq ());
        assert (v == opposite (line_y x y slope u));
        square_opposite (line_y x y slope u)
      end

noextract let basepoint : curve_point =
  Affine (9, 14781619447589544791020593568409986887264606134616475288964881837755586237401)

let basepoint_on_curve () : Lemma (on_curve basepoint /\ represents (9, C.one) basepoint) =
  assert_norm (on_curve basepoint /\ represents (9, C.one) basepoint)

(* The affine addition operation uses a secant for distinct x-coordinates. *)
noextract let affine_negate (p:curve_point) : curve_point =
  match p with
  | Infinity -> Infinity
  | Affine (x, y) -> Affine (x, opposite y)

private let secant_slope (x y u v:C.elem) : C.elem =
  C.fmul (C.fsub v y) (C.finv (C.fsub u x))

private let secant_correction (a x u:C.elem) : C.elem =
  C.fadd (C.fadd a x) u

noextract let affine_add (left right:curve_point) : curve_point =
  match left, right with
  | Infinity, _ -> right
  | _, Infinity -> left
  | Affine (x, y), Affine (u, v) ->
      if x = u then
        if y = v then affine_double left else Infinity
      else
        let slope = secant_slope x y u v in
        let sum_x = C.fsub (square slope) (secant_correction curve_a x u) in
        Affine (sum_x, C.fsub (C.fmul slope (C.fsub x sum_x)) y)

private let secant_cross_product (y v t:C.elem)
  : Lemma
      (C.fmul (C.fsub (square (C.fsub v y)) t) (C.fsub (square (C.fadd v y)) t) ==
        C.fsub (square (C.fsub (C.fadd (square y) (square v)) t))
          (C.fmul four (C.fmul (square y) (square v)))) =
  subtraction v y;
  subtraction (square (C.fsub v y)) t;
  subtraction (square (C.fadd v y)) t;
  subtraction (C.fadd (square y) (square v)) t;
  subtraction (square (C.fsub (C.fadd (square y) (square v)) t))
    (C.fmul four (C.fmul (square y) (square v)));
  assert
    (C.fmul (C.fadd (square (C.fadd v (opposite y))) (opposite t))
        (C.fadd (square (C.fadd v y)) (opposite t)) ==
     C.fadd (square (C.fadd (C.fadd (square y) (square v)) (opposite t)))
        (opposite (C.fmul four (C.fmul (square y) (square v)))))
    by (ring_eq ())

private let differential_polynomial (a x u:C.elem)
  : Lemma
      (let d = C.fsub u x in
       let t = C.fmul (secant_correction a x u) (square d) in
       C.fsub (square (C.fsub (C.fadd (curve_rhs a x) (curve_rhs a u)) t))
         (C.fmul four (C.fmul (curve_rhs a x) (curve_rhs a u))) ==
         C.fmul (square d) (square (C.fsub (C.fmul x u) C.one))) =
  let d = C.fsub u x in
  let t = C.fmul (secant_correction a x u) (square d) in
  let sum = C.fadd (curve_rhs a x) (curve_rhs a u) in
  let prod = C.fmul four (C.fmul (curve_rhs a x) (curve_rhs a u)) in
  subtraction u x;
  subtraction sum t;
  subtraction (square (C.fsub sum t)) prod;
  subtraction (C.fmul x u) C.one;
  assert
    (C.fadd (square (C.fadd (C.fadd (curve_rhs a x) (curve_rhs a u))
                (opposite (C.fmul (secant_correction a x u) (square (C.fadd u (opposite x)))))))
        (opposite (C.fmul four (C.fmul (curve_rhs a x) (curve_rhs a u)))) ==
     C.fmul (square (C.fadd u (opposite x)))
       (square (C.fadd (C.fmul x u) (opposite C.one))))
    by (norm [delta_only [`%curve_rhs; `%secant_correction]]; ring_eq ())

private let secant_abscissa (numerator divisor correction:C.elem)
  : Lemma
      (requires Euclid.is_prime C.prime /\ divisor <> C.zero)
      (ensures (
        let slope = C.fmul numerator (C.finv divisor) in
        C.fmul (C.fsub (square slope) correction) (square divisor) ==
          C.fsub (square numerator) (C.fmul correction (square divisor)))) =
  let slope = C.fmul numerator (C.finv divisor) in
  M.lemma_div_mod_eq_mul_mod #C.prime numerator divisor slope;
  square_product slope divisor;
  M.lemma_mod_distributivity_sub_left #C.prime (square slope) correction (square divisor)

private let squared_secant_numerator (y v:C.elem)
  : Lemma (square (C.fsub (opposite v) y) == square (C.fadd v y)) =
  subtraction (opposite v) y;
  assert (square (C.fadd (opposite v) (opposite y)) == square (C.fadd v y))
    by (ring_eq ())

private let alternate_difference (x u:C.elem)
  : Lemma (square (C.fsub x u) == square (C.fsub u x)) =
  subtraction x u;
  subtraction u x;
  assert (square (C.fadd x (opposite u)) == square (C.fadd u (opposite x)))
    by (ring_eq ())

private let cancel_nonzero_factor (a b factor:C.elem)
  : Lemma
      (requires Euclid.is_prime C.prime /\ factor <> C.zero /\
        C.fmul a factor == C.fmul b factor)
      (ensures a == b) =
  M.lemma_div_mod_eq_mul_mod #C.prime (C.fmul a factor) factor a;
  M.lemma_div_mod_eq_mul_mod #C.prime (C.fmul b factor) factor b

let differential_addition_refines_nonvertical_sum (x y u v difference_x difference_y:C.elem)
  : Lemma
      (requires Euclid.is_prime C.prime /\
        on_curve (Affine (x, y)) /\ on_curve (Affine (u, v)) /\
        x <> u /\ difference_x <> C.zero /\
        affine_add (Affine (x, y)) (affine_negate (Affine (u, v))) ==
          Affine (difference_x, difference_y))
      (ensures
        represents (snd (C.add_and_double (difference_x, C.one) (x, C.one) (u, C.one)))
          (affine_add (Affine (x, y)) (Affine (u, v)))) =
  let d = C.fsub u x in
  let d2 = square d in
  let correction = secant_correction curve_a x u in
  let t = C.fmul correction d2 in
  let plus = C.fsub (square (secant_slope x y u v)) correction in
  let numerator = square (C.fsub (C.fmul x u) C.one) in
  let paired_numerators = C.fmul
    (C.fsub (square (C.fsub v y)) t) (C.fsub (square (C.fadd v y)) t) in
  subtraction_is_zero u x;
  product_is_zero d d;
  secant_abscissa (C.fsub v y) d correction;
  secant_abscissa (C.fsub (opposite v) y) d correction;
  squared_secant_numerator y v;
  assert (C.fmul plus d2 == C.fsub (square (C.fsub v y)) t);
  assert (C.fmul difference_x d2 == C.fsub (square (C.fadd v y)) t);
  secant_cross_product y v t;
  differential_polynomial curve_a x u;
  assert (paired_numerators == C.fmul d2 numerator);
  let product = C.fmul (C.fmul plus difference_x) d2 in
  assert (C.fmul (C.fmul plus d2) (C.fmul difference_x d2) ==
    C.fmul (C.fmul (C.fmul plus difference_x) d2) d2) by (ring_eq ());
  M.lemma_mul_mod_comm #C.prime d2 numerator;
  cancel_nonzero_factor product numerator d2;
  differential_add_coordinates difference_x x C.one u C.one;
  multiplication_identity x;
  M.lemma_mul_mod_comm #C.prime C.one u;
  multiplication_identity u;
  assert_norm (square C.one == C.one /\ four == 4);
  alternate_difference x u;
  product_is_zero four difference_x;
  product_is_zero (C.fmul four difference_x) d2;
  assert (C.fmul plus (C.fmul (C.fmul four difference_x) d2) ==
    C.fmul four (C.fmul (C.fmul plus difference_x) d2)) by (ring_eq ())

(* Lift the affine-coordinate proofs to arbitrary valid projective representatives. *)
noextract let canonical_coordinates (p:curve_point) : coordinates:C.proj_point{represents coordinates p} =
  match p with
  | Infinity -> (C.one, C.zero)
  | Affine (x, _) ->
      multiplication_identity x;
      (x, C.one)

private let representation_factor (p:curve_point) (coordinates:C.proj_point{represents coordinates p})
  : factor:C.elem{factor <> C.zero /\ scale_point factor (canonical_coordinates p) == coordinates} =
  let x, z = coordinates in
  match p with
  | Infinity ->
      multiplication_identity x;
      M.lemma_mul_mod_comm #C.prime x C.zero;
      times_zero x;
      x
  | Affine (u, _) ->
      M.lemma_mul_mod_comm #C.prime u z;
      multiplication_identity z;
      z

private let square_roots (y v:C.elem)
  : Lemma (requires Euclid.is_prime C.prime /\ square y == square v)
          (ensures y == v \/ y == opposite v) =
  let d = C.fsub y v in
  let t = C.fadd y v in
  subtraction y v;
  subtraction (square y) (square v);
  assert (C.fmul (C.fadd y (opposite v)) (C.fadd y v) ==
    C.fadd (square y) (opposite (square v))) by (ring_eq ());
  subtraction_is_zero (square y) (square v);
  product_is_zero d t;
  subtraction_is_zero y v;
  if y <> v then begin
    assert (C.fadd (C.fadd y v) (opposite v) == y) by (ring_eq ());
    M.lemma_add_mod_one #C.prime (opposite v)
  end

private let subtract_self (x y:C.elem)
  : Lemma (requires Euclid.is_prime C.prime)
          (ensures affine_add (Affine (x, y)) (affine_negate (Affine (x, y))) == Infinity) =
  if y = opposite y then begin
    additive_inverse y;
    assert (C.fmul two y == C.fadd y y) by (ring_eq ());
    assert_norm (two == 2);
    product_is_zero two y;
    assert (y == C.zero)
  end

private let difference_at_infinity (x:C.elem)
  : Lemma (requires Euclid.is_prime C.prime /\ x <> C.zero)
          (ensures (
            let encoded = snd (C.add_and_double (x, C.one) (C.one, C.zero) (x, C.one)) in
            let u, z = encoded in
            z <> C.zero /\ u == C.fmul x z)) =
  differential_add_coordinates x C.one C.zero x C.one;
  multiplication_identity x;
  M.lemma_mul_mod_comm #C.prime C.one x;
  multiplication_identity C.zero;
  M.lemma_mul_mod_comm #C.prime x C.zero;
  times_zero x;
  subtraction x C.zero;
  M.lemma_add_mod_one #C.prime x;
  assert_norm (square C.one == C.one /\ four == 4 /\ opposite C.zero == C.zero);
  product_is_zero four x;
  assert (C.fmul four (square x) == C.fmul x (C.fmul four x)) by (ring_eq ())

private let differential_vertical (x y v difference_x difference_y:C.elem)
  : Lemma (requires
             Euclid.is_prime C.prime /\ on_curve (Affine (x, y)) /\ on_curve (Affine (x, v)) /\
             difference_x <> C.zero /\
             affine_add (Affine (x, y)) (affine_negate (Affine (x, v))) == Affine (difference_x, difference_y))
          (ensures
             represents (snd (C.add_and_double (difference_x, C.one) (x, C.one) (x, C.one)))
               (affine_add (Affine (x, y)) (Affine (x, v)))) =
  subtract_self x y;
  assert (v <> y);
  square_roots y v;
  assert (Affine (x, y) == affine_negate (Affine (x, v)));
  assert (affine_double (Affine (x, y)) == Affine (difference_x, difference_y));
  normalized_double x y;
  normalized_input x;
  let dx = C.fsub (square x) C.one in
  let doubling_x, doubling_z = C.double (x, C.one) in
  product_is_zero difference_x doubling_z;
  assert (doubling_x == square dx /\ square dx <> C.zero);
  differential_add_coordinates difference_x x C.one x C.one;
  multiplication_identity x;
  M.lemma_mul_mod_comm #C.prime C.one x;
  subtraction_is_zero x x;
  assert_norm (square C.one == C.one /\ four == 4 /\ square C.zero == C.zero);
  product_is_zero four (square dx);
  M.lemma_mul_mod_comm #C.prime (C.fmul four difference_x) C.zero;
  times_zero (C.fmul four difference_x)

private let normalized_differential_addition (left right:curve_point) (u v:C.elem)
  : Lemma (requires
            Euclid.is_prime C.prime /\ on_curve left /\ on_curve right /\ u <> C.zero /\
            affine_add left (affine_negate right) == Affine (u, v))
          (ensures
            represents
              (snd (C.add_and_double (u, C.one) (canonical_coordinates left) (canonical_coordinates right)))
              (affine_add left right)) =
  match left, right with
  | Infinity, Infinity -> ()
  | Infinity, Affine (_, _) -> difference_at_infinity u
  | Affine (_, _), Infinity ->
      difference_at_infinity u;
      differential_add_symmetric u (u, C.one) (C.one, C.zero)
  | Affine (x, y), Affine (z, w) ->
      if x = z then differential_vertical x y w u v
      else differential_addition_refines_nonvertical_sum x y z w u v

let projective_differential_addition_refines_affine (left right:curve_point)
    (p q:C.proj_point) (u v:C.elem)
  : Lemma (requires
            Euclid.is_prime C.prime /\ on_curve left /\ on_curve right /\ u <> C.zero /\
            represents p left /\ represents q right /\
            affine_add left (affine_negate right) == Affine (u, v))
          (ensures represents (snd (C.add_and_double (u, C.one) p q)) (affine_add left right)) =
  let left_factor = representation_factor left p in
  let right_factor = representation_factor right q in
  let left_coordinates = canonical_coordinates left in
  let right_coordinates = canonical_coordinates right in
  let sum = snd (C.add_and_double (u, C.one) left_coordinates right_coordinates) in
  normalized_differential_addition left right u v;
  differential_addition_rescales u left_factor right_factor left_coordinates right_coordinates;
  let product = C.fmul left_factor right_factor in
  product_is_zero left_factor right_factor;
  product_is_zero product product;
  representation_rescales (square product) sum (affine_add left right)

noextract let point_u (p:curve_point) : C.elem =
  match p with
  | Infinity -> C.zero
  | Affine (x, _) -> x

let represented_coordinate (p:curve_point) (coordinates:C.proj_point)
  : Lemma (requires Euclid.is_prime C.prime /\ represents coordinates p)
          (ensures (let x, z = coordinates in C.fmul x (C.finv z) == point_u p)) =
  let x, z = coordinates in
  match p with
  | Infinity -> M.lemma_div_mod_prime_is_zero #C.prime x z
  | Affine (u, _) -> M.lemma_div_mod_eq_mul_mod #C.prime x z u

(* The affine operations preserve membership in the curve. *)
let affine_negation_stays_on_curve (p:curve_point)
  : Lemma (requires on_curve p) (ensures on_curve (affine_negate p)) =
  match p with
  | Infinity -> ()
  | Affine (_, y) -> square_opposite y

private let third_root_relations (a x u slope:C.elem)
  : Lemma
      (let sum_x = C.fsub (square slope) (secant_correction a x u) in
       C.fsub (C.fadd (C.fadd u (C.fmul two x)) a) (square slope) == C.fsub x sum_x /\
       C.fsub (C.fadd (C.fadd sum_x (C.fmul two x)) a) (square slope) == C.fsub x u) =
  let sum_x = C.fsub (square slope) (secant_correction a x u) in
  subtraction (square slope) (secant_correction a x u);
  subtraction (C.fadd (C.fadd u (C.fmul two x)) a) (square slope);
  subtraction (C.fadd (C.fadd sum_x (C.fmul two x)) a) (square slope);
  subtraction x sum_x;
  subtraction x u;
  assert (C.fadd (C.fadd (C.fadd u (C.fmul two x)) a) (opposite (square slope)) ==
    C.fadd x (opposite (C.fadd (square slope) (opposite (secant_correction a x u)))))
    by (norm [delta_only [`%secant_correction]]; ring_eq ());
  assert (C.fadd (C.fadd (C.fadd (C.fadd (square slope) (opposite (secant_correction a x u)))
            (C.fmul two x)) a) (opposite (square slope)) == C.fadd x (opposite u))
    by (norm [delta_only [`%secant_correction]]; ring_eq ())

private let third_root_on_line (x y u v:C.elem)
  : Lemma
      (requires Euclid.is_prime C.prime /\ on_curve (Affine (x, y)) /\ on_curve (Affine (u, v)) /\ x <> u)
      (ensures (
        let slope = secant_slope x y u v in
        let sum_x = C.fsub (square slope) (secant_correction curve_a x u) in
        curve_rhs curve_a sum_x == square (line_y x y slope sum_x))) =
  let delta = C.fsub u x in
  let slope = secant_slope x y u v in
  let sum_x = C.fsub (square slope) (secant_correction curve_a x u) in
  let dx = C.fsub sum_x x in
  let h = C.fsub (tangent_numerator curve_a x) (C.fmul (C.fmul two y) slope) in
  let root_factor = C.fadd h (C.fmul delta (C.fsub x sum_x)) in
  subtraction_is_zero u x;
  M.lemma_div_mod_eq_mul_mod #C.prime (C.fsub v y) delta slope;
  M.lemma_add_mod_comm #C.prime y (C.fsub v y);
  subtract_and_restore v y;
  assert (line_y x y slope u == v);
  subtraction_is_zero (curve_rhs curve_a x) (square y);
  subtraction_is_zero (curve_rhs curve_a u) (square v);
  M.lemma_add_mod_comm #C.prime C.zero (C.fmul delta h);
  M.lemma_add_mod_one #C.prime (C.fmul delta h);
  third_root_relations curve_a x u slope;
  line_intersection_polynomial curve_a x y slope u;
  assert (C.fadd (C.fmul delta h) (C.fmul (square delta) (C.fsub x sum_x)) ==
    C.fmul delta (C.fadd h (C.fmul delta (C.fsub x sum_x)))) by (ring_eq ());
  assert (C.fmul delta root_factor == C.zero);
  product_is_zero delta root_factor;
  assert (root_factor == C.zero);
  subtraction x sum_x;
  subtraction x u;
  subtraction sum_x x;
  subtraction u x;
  assert (C.fmul (C.fadd u (opposite x)) (C.fadd x (opposite sum_x)) ==
    C.fmul (C.fadd sum_x (opposite x)) (C.fadd x (opposite u))) by (ring_eq ());
  assert (C.fadd (C.fmul dx h) (C.fmul (square dx) (C.fsub x u)) ==
    C.fmul dx (C.fadd h (C.fmul dx (C.fsub x u)))) by (ring_eq ());
  M.lemma_mul_mod_comm #C.prime dx C.zero;
  times_zero dx;
  M.lemma_add_mod_comm #C.prime C.zero (C.fmul dx h);
  M.lemma_add_mod_one #C.prime (C.fmul dx h);
  line_intersection_polynomial curve_a x y slope sum_x;
  subtraction_is_zero (curve_rhs curve_a sum_x) (square (line_y x y slope sum_x))

private let reflect_line (x y slope t:C.elem)
  : Lemma (C.fsub (C.fmul slope (C.fsub x t)) y == opposite (line_y x y slope t)) =
  subtraction x t;
  subtraction t x;
  subtraction (C.fmul slope (C.fsub x t)) y;
  assert (C.fadd (C.fmul slope (C.fadd x (opposite t))) (opposite y) ==
    opposite (C.fadd y (C.fmul slope (C.fadd t (opposite x))))) by (ring_eq ())

let affine_addition_stays_on_curve (left right:curve_point)
  : Lemma (requires Euclid.is_prime C.prime /\ on_curve left /\ on_curve right)
          (ensures on_curve (affine_add left right)) =
  match left, right with
  | Infinity, _ | _, Infinity -> ()
  | Affine (x, y), Affine (u, v) ->
      if x = u then begin
        if y = v then affine_double_stays_on_curve left
      end else begin
        let slope = secant_slope x y u v in
        let sum_x = C.fsub (square slope) (secant_correction curve_a x u) in
        third_root_on_line x y u v;
        reflect_line x y slope sum_x;
        square_opposite (line_y x y slope sum_x)
      end

private let reverse_difference (x u:C.elem) : Lemma (C.fsub x u == opposite (C.fsub u x)) =
  subtraction x u;
  subtraction u x;
  assert (C.fadd x (opposite u) == opposite (C.fadd u (opposite x))) by (ring_eq ())

private let secant_slope_is_symmetric (x y u v:C.elem)
  : Lemma (requires Euclid.is_prime C.prime /\ x <> u)
          (ensures secant_slope x y u v == secant_slope u v x y) =
  let slope = secant_slope x y u v in
  let d = C.fsub u x in
  subtraction_is_zero x u;
  subtraction_is_zero u x;
  M.lemma_div_mod_eq_mul_mod #C.prime (C.fsub v y) d slope;
  reverse_difference x u;
  reverse_difference y v;
  assert (C.fmul slope (opposite d) == opposite (C.fmul slope d)) by (ring_eq ());
  M.lemma_div_mod_eq_mul_mod #C.prime (C.fsub y v) (C.fsub x u) slope

private let same_reflection_at_either_endpoint (x y u v slope sum_x:C.elem)
  : Lemma (requires C.fmul slope (C.fsub u x) == C.fsub v y)
          (ensures C.fsub (C.fmul slope (C.fsub x sum_x)) y ==
            C.fsub (C.fmul slope (C.fsub u sum_x)) v) =
  let left = C.fsub (C.fmul slope (C.fsub x sum_x)) y in
  let right = C.fsub (C.fmul slope (C.fsub u sum_x)) v in
  subtraction x sum_x;
  subtraction u sum_x;
  subtraction u x;
  subtraction v y;
  subtraction (C.fmul slope (C.fsub x sum_x)) y;
  subtraction (C.fmul slope (C.fsub u sum_x)) v;
  subtraction right left;
  subtraction (C.fmul slope (C.fsub u x)) (C.fsub v y);
  assert
    (C.fadd (C.fadd (C.fmul slope (C.fadd u (opposite sum_x))) (opposite v))
        (opposite (C.fadd (C.fmul slope (C.fadd x (opposite sum_x))) (opposite y))) ==
     C.fadd (C.fmul slope (C.fadd u (opposite x))) (opposite (C.fadd v (opposite y))))
    by (ring_eq ());
  subtraction_is_zero (C.fmul slope (C.fsub u x)) (C.fsub v y);
  subtraction_is_zero right left

let affine_addition_commutes (left right:curve_point)
  : Lemma (requires Euclid.is_prime C.prime)
          (ensures affine_add left right == affine_add right left) =
  match left, right with
  | Infinity, _ | _, Infinity -> ()
  | Affine (x, y), Affine (u, v) ->
      if x <> u then begin
        let slope = secant_slope x y u v in
        let d = C.fsub u x in
        let sum_x = C.fsub (square slope) (secant_correction curve_a x u) in
        secant_slope_is_symmetric x y u v;
        assert (secant_correction curve_a x u == secant_correction curve_a u x)
          by (norm [delta_only [`%secant_correction]]; ring_eq ());
        subtraction_is_zero u x;
        M.lemma_div_mod_eq_mul_mod #C.prime (C.fsub v y) d slope;
        same_reflection_at_either_endpoint x y u v slope sum_x
      end

let affine_additive_inverse (p:curve_point)
  : Lemma (requires Euclid.is_prime C.prime)
          (ensures affine_add p (affine_negate p) == Infinity) =
  match p with
  | Infinity -> ()
  | Affine (x, y) -> subtract_self x y

let doubling_a_point_with_zero_u (p:curve_point)
  : Lemma
      (requires Euclid.is_prime C.prime /\ on_curve p /\ point_u p == C.zero)
      (ensures affine_double p == Infinity) =
  match p with
  | Infinity -> ()
  | Affine (x, y) ->
      times_zero (C.fadd (C.fadd (square x) (C.fmul curve_a x)) C.one);
      product_is_zero y y

(* Express subtraction as addition of the field inverse for ring normalization. *)
private let minus (a b:C.elem) : C.elem = C.fadd a (opposite b)

private let reduced_cubic_factorization (x u d t:C.elem) : Lemma
  (let dx = minus t x in
   let h = C.fmul (minus u x) (minus d x) in
   let k = minus (C.fadd t x) (C.fadd u d) in
   C.fadd (C.fmul dx h) (C.fmul (square dx) k) ==
     C.fmul (C.fmul dx (minus t u)) (minus t d)) =
  assert
    (C.fadd (C.fmul (minus t x) (C.fmul (minus u x) (minus d x)))
       (C.fmul (square (minus t x)) (minus (C.fadd t x) (C.fadd u d))) ==
       C.fmul (C.fmul (minus t x) (minus t u)) (minus t d))
    by (norm [delta_only [`%minus]]; ring_eq ())

private let slope_endpoint (x y u v:C.elem)
  : Lemma (requires Euclid.is_prime C.prime /\ x <> u)
          (ensures line_y x y (secant_slope x y u v) u == v) =
  let delta = C.fsub u x in
  subtraction_is_zero u x;
  M.lemma_div_mod_eq_mul_mod #C.prime (C.fsub v y) delta (secant_slope x y u v);
  M.lemma_add_mod_comm #C.prime y (C.fsub v y);
  subtract_and_restore v y

private let line_quadratic_coefficient (a x u s t:C.elem)
  : Lemma
      (let d = C.fsub (square s) (secant_correction a x u) in
       C.fsub (C.fadd (C.fadd t (C.fmul two x)) a) (square s) == minus (C.fadd t x) (C.fadd u d)) =
  let d = C.fsub (square s) (secant_correction a x u) in
  subtraction (square s) (secant_correction a x u);
  subtraction (C.fadd (C.fadd t (C.fmul two x)) a) (square s);
  assert (minus (C.fadd (C.fadd t (C.fmul two x)) a) (square s) ==
    minus (C.fadd t x) (C.fadd u (minus (square s) (secant_correction a x u))))
    by (norm [delta_only [`%minus; `%secant_correction]]; ring_eq ())

private let chord_intersection_from_residual (x y u s t:C.elem)
  : Lemma
      (requires on_curve (Affine (x, y)) /\
        (let d = C.fsub (square s) (secant_correction curve_a x u) in
         C.fsub (tangent_numerator curve_a x) (C.fmul (C.fmul two y) s) ==
           C.fmul (C.fsub u x) (C.fsub d x)))
      (ensures (let d = C.fsub (square s) (secant_correction curve_a x u) in
        C.fsub (curve_rhs curve_a t) (square (line_y x y s t)) ==
          C.fmul (C.fmul (C.fsub t x) (C.fsub t u)) (C.fsub t d))) =
  let d = C.fsub (square s) (secant_correction curve_a x u) in
  let h = C.fsub (tangent_numerator curve_a x) (C.fmul (C.fmul two y) s) in
  subtraction_is_zero (curve_rhs curve_a x) (square y);
  line_intersection_polynomial curve_a x y s t;
  line_quadratic_coefficient curve_a x u s t;
  M.lemma_add_mod_comm #C.prime C.zero (C.fmul (C.fsub t x) h);
  M.lemma_add_mod_one #C.prime (C.fmul (C.fsub t x) h);
  subtraction t x;
  subtraction t u;
  subtraction t d;
  subtraction u x;
  subtraction d x;
  reduced_cubic_factorization x u d t

private let secant_intersection_factorizes (x y u v t:C.elem)
  : Lemma
      (requires Euclid.is_prime C.prime /\ on_curve (Affine (x, y)) /\ on_curve (Affine (u, v)) /\ x <> u)
      (ensures
        (let s = secant_slope x y u v in
         let d = C.fsub (square s) (secant_correction curve_a x u) in
         C.fsub (curve_rhs curve_a t) (square (line_y x y s t)) ==
           C.fmul (C.fmul (C.fsub t x) (C.fsub t u)) (C.fsub t d) /\
         C.fsub (tangent_numerator curve_a x) (C.fmul (C.fmul two y) s) ==
           C.fmul (C.fsub u x) (C.fsub d x))) =
  let s = secant_slope x y u v in
  let d = C.fsub (square s) (secant_correction curve_a x u) in
  let delta = C.fsub u x in
  let h = C.fsub (tangent_numerator curve_a x) (C.fmul (C.fmul two y) s) in
  let sum = C.fadd h (C.fmul delta (C.fsub x d)) in
  slope_endpoint x y u v;
  subtraction_is_zero (curve_rhs curve_a x) (square y);
  subtraction_is_zero (curve_rhs curve_a u) (square v);
  third_root_relations curve_a x u s;
  line_intersection_polynomial curve_a x y s u;
  M.lemma_add_mod_comm #C.prime C.zero (C.fmul delta h);
  M.lemma_add_mod_one #C.prime (C.fmul delta h);
  assert (C.fadd (C.fmul delta h) (C.fmul (square delta) (C.fsub x d)) == C.fmul delta sum)
    by (ring_eq ());
  subtraction_is_zero u x;
  product_is_zero delta sum;
  assert (sum == C.zero);
  reverse_difference x d;
  subtraction d x;
  subtraction u x;
  assert (C.fadd h (C.fmul delta (opposite (C.fsub d x))) ==
    C.fadd h (opposite (C.fmul delta (C.fsub d x)))) by (ring_eq ());
  subtraction h (C.fmul delta (C.fsub d x));
  subtraction_is_zero h (C.fmul delta (C.fsub d x));
  chord_intersection_from_residual x y u s t

private let line_through_anchor (x y m:C.elem)
  : Lemma (line_y x y m x == y) =
  subtraction_is_zero x x;
  times_zero m;
  M.lemma_mul_mod_comm #C.prime m C.zero;
  M.lemma_add_mod_one #C.prime y

private let slope_of_two_evaluations (x y m u t:C.elem)
  : Lemma
      (requires Euclid.is_prime C.prime /\ u <> t)
      (ensures secant_slope u (line_y x y m u) t (line_y x y m t) == m) =
  let lhs = line_y x y m t in
  let rhs = line_y x y m u in
  subtraction lhs rhs;
  subtraction u x;
  subtraction t x;
  subtraction t u;
  assert (minus (C.fadd y (C.fmul m (minus t x))) (C.fadd y (C.fmul m (minus u x))) ==
    C.fmul m (minus t u)) by (norm [delta_only [`%minus]]; ring_eq ());
  subtraction_is_zero t u;
  M.lemma_div_mod_eq_mul_mod #C.prime (C.fsub lhs rhs) (C.fsub t u) m

private let negated_line (x y m t:C.elem)
  : Lemma (opposite (line_y x y m t) == line_y x (opposite y) (opposite m) t) =
  assert (opposite (C.fadd y (C.fmul m (C.fsub t x))) ==
    C.fadd (opposite y) (C.fmul (opposite m) (C.fsub t x))) by (ring_eq ())

private let opposite_involution (v:C.elem) : Lemma (opposite (opposite v) == v) =
  assert (opposite (opposite v) == v) by (ring_eq ())

private let abscissas_exchange (a x u m:C.elem)
  : Lemma
      (let d = C.fsub (square m) (secant_correction a x u) in
       C.fsub (square (opposite m)) (secant_correction a d u) == x) =
  let d = C.fsub (square m) (secant_correction a x u) in
  square_opposite m;
  subtraction (square m) (secant_correction a x u);
  subtraction (square (opposite m)) (secant_correction a d u);
  assert (minus (square m) (secant_correction a (minus (square m) (secant_correction a x u)) u) == x)
    by (norm [delta_only [`%minus; `%secant_correction]]; ring_eq ())

private let reflected_line_returns_y (x y m d:C.elem)
  : Lemma
      (C.fsub (C.fmul (opposite m) (C.fsub d x)) (opposite (line_y x y m d)) == y) =
  subtraction (C.fmul (opposite m) (C.fsub d x)) (opposite (line_y x y m d));
  assert (minus (C.fmul (opposite m) (C.fsub d x)) (opposite (C.fadd y (C.fmul m (C.fsub d x)))) == y)
    by (norm [delta_only [`%minus]]; ring_eq ())

private let doubling_uses_slope (x y m:C.elem)
  : Lemma
      (requires Euclid.is_prime C.prime /\ y <> C.zero /\
        tangent_numerator curve_a x == C.fmul (C.fmul two y) m)
      (ensures (let d = C.fsub (square m) (secant_correction curve_a x x) in
                affine_double (Affine (x, y)) == Affine (d, opposite (line_y x y m d)))) =
  let denominator = C.fmul two y in
  assert_norm (two <> C.zero);
  product_is_zero two y;
  M.lemma_div_mod_eq_mul_mod #C.prime (tangent_numerator curve_a x) denominator m;
  assert (secant_correction curve_a x x == C.fadd curve_a (C.fmul two x))
    by (norm [delta_only [`%secant_correction]]; ring_eq ());
  let d = C.fsub (square m) (secant_correction curve_a x x) in
  reflect_line x y m d

private let tangent_nonzero_at_vertical (u:C.elem)
  : Lemma
      (requires Euclid.is_prime C.prime /\ on_curve (Affine (u, C.zero)))
      (ensures tangent_numerator curve_a u <> C.zero) =
  assert_norm (square C.zero == C.zero);
  assert (curve_rhs curve_a u == C.zero);
  double_numerator_nonzero_at_y_zero u;
  tangent_polynomial curve_a u;
  let correction = C.fadd curve_a (C.fmul two u) in
  let sq = square (C.fsub (square u) C.one) in
  assert_norm (C.fmul four C.zero == C.zero);
  M.lemma_mul_mod_comm #C.prime correction C.zero;
  times_zero correction;
  M.lemma_add_mod_one #C.prime sq

private let reflected_chord_returns_point (x y u v m:C.elem)
  : Lemma
      (requires Euclid.is_prime C.prime /\ line_y x y m u == v /\
        (let d = C.fsub (square m) (secant_correction curve_a x u) in
         d == u ==> v <> C.zero /\ tangent_numerator curve_a u == C.fmul (C.fmul two v) m))
      (ensures
        (let d = C.fsub (square m) (secant_correction curve_a x u) in
         affine_add (Affine (d, opposite (line_y x y m d))) (Affine (u, opposite v)) == Affine (x, y))) =
  let d = C.fsub (square m) (secant_correction curve_a x u) in
  let reflected = opposite (line_y x y m d) in
  abscissas_exchange curve_a x u m;
  reflected_line_returns_y x y m d;
  if d <> u then begin
    negated_line x y m d;
    negated_line x y m u;
    slope_of_two_evaluations x (opposite y) (opposite m) d u
  end else begin
    opposite_involution v;
    assert_norm (opposite C.zero == C.zero);
    assert (opposite v <> C.zero);
    assert (C.fmul (C.fmul two (opposite v)) (opposite m) == C.fmul (C.fmul two v) m) by (ring_eq ());
    doubling_uses_slope u (opposite v) (opposite m);
    reflect_line u (opposite v) (opposite m) x
  end

let cancel_right_addend (p q:curve_point)
  : Lemma
      (requires Euclid.is_prime C.prime /\ on_curve p /\ on_curve q)
      (ensures affine_add (affine_add p q) (affine_negate q) == p) =
  match p, q with
  | _, Infinity -> ()
  | Infinity, _ -> affine_additive_inverse q
  | Affine (x, y), Affine (u, v) ->
    if x <> u then begin
      let m = secant_slope x y u v in
      let d = C.fsub (square m) (secant_correction curve_a x u) in
      slope_endpoint x y u v;
      reflect_line x y m d;
      if d = u then begin
        secant_slope_is_symmetric x y u v;
        assert (secant_correction curve_a x u == secant_correction curve_a u x)
          by (norm [delta_only [`%secant_correction]]; ring_eq ());
        secant_intersection_factorizes u v x y u;
        let prod = C.fmul (C.fmul two v) m in
        subtraction_is_zero d u;
        M.lemma_mul_mod_comm #C.prime (C.fsub x u) C.zero;
        times_zero (C.fsub x u);
        subtraction_is_zero (tangent_numerator curve_a u) prod;
        assert (tangent_numerator curve_a u == prod);
        if v = C.zero then begin
          assert_norm (C.fmul two C.zero == C.zero);
          times_zero m;
          tangent_nonzero_at_vertical u
        end
      end;
      reflected_chord_returns_point x y u v m
    end else if y <> v then begin
      square_roots y v
    end else if v = C.zero then begin
      assert_norm (opposite C.zero == C.zero)
    end else begin
      let denom = C.fmul two v in
      let numerator = tangent_numerator curve_a u in
      let m = C.fmul numerator (C.finv denom) in
      assert_norm (two <> C.zero);
      product_is_zero two v;
      M.lemma_div_mod_eq_mul_mod #C.prime numerator denom m;
      doubling_uses_slope u v m;
      line_through_anchor u v m;
      reflected_chord_returns_point u v u v m
    end

(* A quadratic interpolant gives a symmetric expression for the sum of three points. *)
private let evaluate (a b c x:C.elem) : C.elem = C.fadd (C.fadd (C.fmul a (square x)) (C.fmul b x)) c

private let difference_of_values (a b c x y:C.elem)
  : Lemma (minus (evaluate a b c x) (evaluate a b c y) ==
      C.fmul (minus x y) (C.fadd (C.fmul a (C.fadd x y)) b)) =
  assert (minus (evaluate a b c x) (evaluate a b c y) ==
      C.fmul (minus x y) (C.fadd (C.fmul a (C.fadd x y)) b))
    by (norm [delta_only [`%minus; `%evaluate]]; ring_eq ())

private let zero_difference (x y:C.elem)
  : Lemma (minus x y == C.zero <==> x == y) =
  subtraction x y;
  subtraction_is_zero x y

private let three_roots_force_zero (a b c x y z:C.elem)
  : Lemma
      (requires Euclid.is_prime C.prime /\ x <> y /\ y <> z /\ x <> z /\
        evaluate a b c x == C.zero /\ evaluate a b c y == C.zero /\ evaluate a b c z == C.zero)
      (ensures a == C.zero /\ b == C.zero /\ c == C.zero) =
  let slope_sum_y = C.fadd (C.fmul a (C.fadd x y)) b in
  let slope_sum_z = C.fadd (C.fmul a (C.fadd x z)) b in
  zero_difference C.zero C.zero;
  zero_difference x y;
  zero_difference x z;
  zero_difference y z;
  difference_of_values a b c x y;
  difference_of_values a b c x z;
  product_is_zero (minus x y) slope_sum_y;
  product_is_zero (minus x z) slope_sum_z;
  assert (slope_sum_y == C.zero /\ slope_sum_z == C.zero);
  assert (minus slope_sum_y slope_sum_z == C.fmul a (minus y z))
    by (norm [delta_only [`%minus]]; ring_eq ());
  product_is_zero a (minus y z);
  assert (a == C.zero);
  times_zero (C.fadd x y);
  M.lemma_mul_mod_comm #C.prime C.zero (C.fadd x y);
  M.lemma_add_mod_comm #C.prime C.zero b;
  M.lemma_add_mod_one #C.prime b;
  assert (b == C.zero);
  times_zero (square x);
  times_zero x;
  M.lemma_mul_mod_comm #C.prime C.zero (square x);
  M.lemma_mul_mod_comm #C.prime C.zero x;
  M.lemma_add_mod_comm #C.prime C.zero c;
  M.lemma_add_mod_one #C.prime c;
  assert_norm (C.fadd C.zero C.zero == C.zero)

private let three_evaluations_determine_quadratic (a b c d e f x y z:C.elem)
  : Lemma
      (requires Euclid.is_prime C.prime /\ x <> y /\ y <> z /\ x <> z /\
        evaluate a b c x == evaluate d e f x /\ evaluate a b c y == evaluate d e f y /\
        evaluate a b c z == evaluate d e f z)
      (ensures a == d /\ b == e /\ c == f) =
  let vanishes_at (t:C.elem)
    : Lemma (requires evaluate a b c t == evaluate d e f t)
            (ensures evaluate (minus a d) (minus b e) (minus c f) t == C.zero) =
    assert (evaluate (minus a d) (minus b e) (minus c f) t == minus (evaluate a b c t) (evaluate d e f t))
      by (norm [delta_only [`%evaluate; `%minus]]; ring_eq ());
    zero_difference (evaluate a b c t) (evaluate d e f t) in
  vanishes_at x;
  vanishes_at y;
  vanishes_at z;
  three_roots_force_zero (minus a d) (minus b e) (minus c f) x y z;
  zero_difference a d;
  zero_difference b e;
  zero_difference c f

private let cubic_slope_difference_at_third_root (a x y u m:C.elem)
  : Lemma
      (let d = C.fsub (square m) (secant_correction a x u) in
       let initial = C.fsub (tangent_numerator a x) (C.fmul (C.fmul two y) m) in
       let at_d = C.fsub (tangent_numerator a d) (C.fmul (C.fmul two (line_y x y m d)) m) in
       C.fsub at_d initial == C.fmul (C.fsub d x) (C.fsub (C.fadd d x) (C.fmul two u))) =
  let d = C.fsub (square m) (secant_correction a x u) in
  let initial = C.fsub (tangent_numerator a x) (C.fmul (C.fmul two y) m) in
  let at_d = C.fsub (tangent_numerator a d) (C.fmul (C.fmul two (line_y x y m d)) m) in
  subtraction (square m) (secant_correction a x u);
  subtraction (tangent_numerator a x) (C.fmul (C.fmul two y) m);
  subtraction (tangent_numerator a d) (C.fmul (C.fmul two (line_y x y m d)) m);
  subtraction d x;
  subtraction (C.fadd d x) (C.fmul two u);
  subtraction at_d initial;
  let d = minus (square m) (secant_correction a x u) in
  assert (minus
    (minus (tangent_numerator a d) (C.fmul (C.fmul two (C.fadd y (C.fmul m (minus d x)))) m))
    (minus (tangent_numerator a x) (C.fmul (C.fmul two y) m)) ==
    C.fmul (minus d x) (minus (C.fadd d x) (C.fmul two u)))
    by (norm [delta_only [`%minus; `%tangent_numerator; `%three; `%secant_correction]]; ring_eq ())

private let tangent_residual_at_third_root (a x y u m:C.elem)
  : Lemma
      (requires (let d = C.fsub (square m) (secant_correction a x u) in
         C.fsub (tangent_numerator a x) (C.fmul (C.fmul two y) m) ==
           C.fmul (C.fsub u x) (C.fsub d x)))
      (ensures (let d = C.fsub (square m) (secant_correction a x u) in
         C.fsub (tangent_numerator a d) (C.fmul (C.fmul two (line_y x y m d)) m) ==
           C.fmul (C.fsub d x) (C.fsub d u))) =
  let d = C.fsub (square m) (secant_correction a x u) in
  let initial = C.fsub (tangent_numerator a x) (C.fmul (C.fmul two y) m) in
  let at_d = C.fsub (tangent_numerator a d) (C.fmul (C.fmul two (line_y x y m d)) m) in
  cubic_slope_difference_at_third_root a x y u m;
  subtract_and_restore at_d initial;
  subtraction d x;
  subtraction u x;
  subtraction d u;
  subtraction (C.fadd d x) (C.fmul two u);
  assert (C.fadd (C.fmul (minus d x) (minus (C.fadd d x) (C.fmul two u)))
         (C.fmul (minus u x) (minus d x)) == C.fmul (minus d x) (minus d u))
    by (norm [delta_only [`%minus]]; ring_eq ())

private let eval_through_two_points (x y u v c b a:C.elem)
  : Lemma
      (requires Euclid.is_prime C.prime /\ x <> u /\ evaluate c b a x == y /\ evaluate c b a u == v)
      (ensures secant_slope x y u v == C.fadd (C.fmul c (C.fadd x u)) b) =
  let m = C.fadd (C.fmul c (C.fadd x u)) b in
  difference_of_values c b a u x;
  subtraction v y;
  subtraction u x;
  subtraction_is_zero u x;
  M.lemma_add_mod_comm #C.prime u x;
  M.lemma_div_mod_eq_mul_mod #C.prime (C.fsub v y) (C.fsub u x) m

private let eval_diff_from_line (c b a x y u m t:C.elem)
  : Lemma
      (requires evaluate c b a x == y /\ m == C.fadd (C.fmul c (C.fadd x u)) b)
      (ensures C.fsub (evaluate c b a t) (line_y x y m t) ==
        C.fmul c (C.fmul (C.fsub t x) (C.fsub t u))) =
  subtraction (evaluate c b a t) (line_y x y m t);
  subtraction t x;
  subtraction t u;
  let slope = C.fadd (C.fmul c (C.fadd x u)) b in
  assert (minus (evaluate c b a t) (C.fadd (evaluate c b a x) (C.fmul slope (minus t x))) ==
    C.fmul c (C.fmul (minus t x) (minus t u))) by (norm [delta_only [`%evaluate; `%minus]]; ring_eq ())

private let remaining_line (x y m d inverse t:C.elem) : C.elem =
  C.fsub (C.fmul inverse (C.fsub t d)) (line_y x y m t)

private let remaining_line_as_line (x y m d inverse t:C.elem)
  : Lemma (remaining_line x y m d inverse t ==
     line_y d (opposite (line_y x y m d)) (C.fsub inverse m) t) =
  subtraction (C.fmul inverse (C.fsub t d)) (line_y x y m t);
  subtraction t d;
  subtraction t x;
  subtraction d x;
  subtraction inverse m;
  assert (minus (C.fmul inverse (minus t d)) (C.fadd y (C.fmul m (minus t x))) ==
    C.fadd (opposite (C.fadd y (C.fmul m (minus d x)))) (C.fmul (minus inverse m) (minus t d)))
    by (norm [delta_only [`%minus]]; ring_eq ())

private let product_of_differences (a b:C.elem)
  : Lemma (C.fsub (square a) (square b) == C.fmul (C.fsub a b) (C.fadd a b)) =
  subtraction (square a) (square b);
  subtraction a b;
  assert (minus (square a) (square b) == C.fmul (minus a b) (C.fadd a b))
    by (norm [delta_only [`%minus]]; ring_eq ())

private let quadratic_at_third_point (x y u m r w c b a:C.elem)
  : Lemma
      (requires Euclid.is_prime C.prime /\ r <> x /\ r <> u /\ on_curve (Affine (r, w)) /\
        evaluate c b a r == w /\ evaluate c b a x == y /\ m == C.fadd (C.fmul c (C.fadd x u)) b /\
        (let d = C.fsub (square m) (secant_correction curve_a x u) in
         C.fsub (curve_rhs curve_a r) (square (line_y x y m r)) ==
           C.fmul (C.fmul (C.fsub r x) (C.fsub r u)) (C.fsub r d)))
      (ensures (let d = C.fsub (square m) (secant_correction curve_a x u) in
        C.fmul c (C.fadd w (line_y x y m r)) == C.fsub r d)) =
  let d = C.fsub (square m) (secant_correction curve_a x u) in
  let product = C.fmul (C.fsub r x) (C.fsub r u) in
  let ys = C.fadd w (line_y x y m r) in
  eval_diff_from_line c b a x y u m r;
  product_of_differences w (line_y x y m r);
  assert (C.fmul (C.fmul c product) ys == C.fmul (C.fmul c ys) product) by (ring_eq ());
  M.lemma_mul_mod_comm #C.prime product (C.fsub r d);
  subtraction_is_zero r x;
  subtraction_is_zero r u;
  product_is_zero (C.fsub r x) (C.fsub r u);
  cancel_nonzero_factor (C.fmul c ys) (C.fsub r d) product

private let line_reanchor (x y m r t:C.elem)
  : Lemma (line_y x y m t == line_y r (line_y x y m r) m t) =
  subtraction t x;
  subtraction r x;
  subtraction t r;
  assert (C.fadd y (C.fmul m (minus t x)) == C.fadd (C.fadd y (C.fmul m (minus r x))) (C.fmul m (minus t r)))
    by (norm [delta_only [`%minus]]; ring_eq ())

private let doubled_second_slope (x y u m c inverse r w:C.elem)
  : Lemma
      (requires Euclid.is_prime C.prime /\ r <> x /\ r <> u /\ C.fmul c inverse == C.one /\
        (let d = C.fsub (square m) (secant_correction curve_a x u) in
          r == d /\ w == opposite (line_y x y m r) /\
          C.fsub w (line_y x y m r) == C.fmul c (C.fmul (C.fsub r x) (C.fsub r u)) /\
          C.fsub (tangent_numerator curve_a x) (C.fmul (C.fmul two y) m) ==
             C.fmul (C.fsub u x) (C.fsub d x)))
      (ensures w <> C.zero /\
        tangent_numerator curve_a r == C.fmul (C.fmul two w) (C.fsub inverse m)) =
  let line_r = line_y x y m r in
  let factor = C.fmul (C.fsub r x) (C.fsub r u) in
  let dy = C.fmul two w in
  subtraction w line_r;
  assert (dy == C.fadd w w) by (ring_eq ());
  assert (dy == C.fmul c factor);
  subtraction_is_zero r x;
  subtraction_is_zero r u;
  product_is_zero (C.fsub r x) (C.fsub r u);
  product_is_zero c inverse;
  product_is_zero c factor;
  product_is_zero two w;
  assert (w <> C.zero);
  multiplication_identity factor;
  assert (C.fmul (C.fmul c factor) inverse == C.fmul factor (C.fmul c inverse)) by (ring_eq ());
  assert (C.fmul dy inverse == factor);
  tangent_residual_at_third_root curve_a x y u m;
  subtract_and_restore (tangent_numerator curve_a r) (C.fmul (C.fmul two line_r) m);
  opposite_involution line_r;
  subtraction inverse m;
  assert (C.fadd (C.fmul dy inverse) (C.fmul (C.fmul two (opposite w)) m) ==
     C.fmul dy (minus inverse m)) by (norm [delta_only [`%minus]]; ring_eq ())

private let second_coordinate_formula (x u r m c b inverse:C.elem)
  : Lemma
      (requires m == C.fadd (C.fmul c (C.fadd x u)) b /\ C.fmul c inverse == C.one)
      (ensures
        (let d = C.fsub (square m) (secant_correction curve_a x u) in
         let s = C.fsub inverse m in
         let t = C.fsub (square s) (secant_correction curve_a d r) in
         t == C.fsub (C.fsub (square inverse) (C.fmul (C.fmul two inverse) b)) (C.fadd (C.fadd x u) r) /\
         C.fadd (C.fmul c (C.fadd r t)) b == s)) =
  let d = C.fsub (square m) (secant_correction curve_a x u) in
  let s = C.fsub inverse m in
  let t = C.fsub (square s) (secant_correction curve_a d r) in
  let sum = C.fadd x u in
  let two_inverse = C.fmul two inverse in
  let twice = C.fmul two sum in
  let twice_b = C.fmul two_inverse b in
  let twice_m = C.fmul two_inverse m in
  subtraction (square m) (secant_correction curve_a x u);
  subtraction inverse m;
  subtraction (square s) (secant_correction curve_a d r);
  subtraction (square inverse) twice_m;
  subtraction sum r;
  assert (minus (square (minus inverse m))
      (secant_correction curve_a (minus (square m) (secant_correction curve_a x u)) r) ==
     C.fadd (minus (square inverse) twice_m) (minus sum r))
    by (norm [delta_only [`%minus; `%secant_correction]]; ring_eq ());
  assert (C.fmul two_inverse (C.fadd (C.fmul c sum) b) ==
    C.fadd (C.fmul twice (C.fmul c inverse)) twice_b) by (ring_eq ());
  multiplication_identity twice;
  assert (twice_m == C.fadd twice twice_b);
  subtraction (square inverse) twice_b;
  subtraction (C.fsub (square inverse) twice_b) (C.fadd sum r);
  assert (C.fadd (minus (square inverse) (C.fadd twice twice_b)) (minus sum r) ==
      minus (minus (square inverse) twice_b) (C.fadd sum r))
    by (norm [delta_only [`%minus]]; ring_eq ());
  assert (C.fmul c (C.fadd r (C.fadd (minus (square inverse) twice_m) (minus sum r))) ==
    C.fadd (C.fmul (C.fmul c inverse) (minus inverse (C.fmul two m))) (C.fmul c sum))
    by (norm [delta_only [`%minus]]; ring_eq ());
  multiplication_identity (minus inverse (C.fmul two m));
  M.lemma_add_mod_assoc #C.prime (minus inverse (C.fmul two m)) (C.fmul c sum) b;
  assert (C.fadd (minus inverse (C.fmul two m)) m == minus inverse m)
    by (norm [delta_only [`%minus]]; ring_eq ())

private let third_sum_from_quadratic (x u r c b a:C.elem) : curve_point =
  if c = C.zero then Infinity
  else
    let inverse = C.finv c in
    let t = C.fsub (C.fsub (square inverse) (C.fmul (C.fmul two inverse) b)) (C.fadd (C.fadd x u) r) in
    Affine (t, opposite (evaluate c b a t))

(* The second line passes through the first sum and the third input.
   Reflecting its remaining intersection gives the final sum. *)
private let finish_quadratic_sum (x y u m r w c b a:C.elem)
  : Lemma
      (requires Euclid.is_prime C.prime /\
        evaluate c b a r == w /\ evaluate c b a x == y /\ m == C.fadd (C.fmul c (C.fadd x u)) b /\
        (let d = C.fsub (square m) (secant_correction curve_a x u) in
         C.fmul c (C.fadd w (line_y x y m r)) == C.fsub r d /\
         (d == r /\ c <> C.zero ==>
           w <> C.zero /\ tangent_numerator curve_a r == C.fmul (C.fmul two w) (C.fsub (C.finv c) m))))
      (ensures (let d = C.fsub (square m) (secant_correction curve_a x u) in
        affine_add (Affine (d, opposite (line_y x y m d))) (Affine (r, w)) ==
          third_sum_from_quadratic x u r c b a)) =
  let d = C.fsub (square m) (secant_correction curve_a x u) in
  let first_y = opposite (line_y x y m d) in
  let line_r = line_y x y m r in
  eval_diff_from_line c b a x y u m r;
  if c = C.zero then begin
    times_zero (C.fadd w line_r);
    times_zero (C.fmul (C.fsub r x) (C.fsub r u));
    subtraction_is_zero r d;
    subtraction_is_zero w line_r;
    affine_additive_inverse (Affine (r, w));
    affine_addition_commutes (Affine (r, w)) (affine_negate (Affine (r, w)))
  end else begin
    let inverse = C.finv c in
    let s = C.fsub inverse m in
    let t = C.fsub (square s) (secant_correction curve_a d r) in
    M.lemma_div_mod_prime #C.prime c;
    M.lemma_mul_mod_comm #C.prime c (C.fadd w line_r);
    M.lemma_div_mod_eq_mul_mod #C.prime (C.fsub r d) c (C.fadd w line_r);
    M.lemma_mul_mod_comm #C.prime (C.fsub r d) inverse;
    assert (C.fmul inverse (C.fsub r d) == C.fadd w line_r);
    subtract_added w line_r;
    remaining_line_as_line x y m d inverse r;
    assert (line_y d first_y s r == w);
    second_coordinate_formula x u r m c b inverse;
    line_reanchor d first_y s r t;
    eval_diff_from_line c b a r w t s t;
    subtraction_is_zero t t;
    M.lemma_mul_mod_comm #C.prime (C.fsub t r) C.zero;
    times_zero (C.fsub t r);
    M.lemma_mul_mod_comm #C.prime c C.zero;
    times_zero c;
    subtraction_is_zero (evaluate c b a t) (line_y r w s t);
    assert (line_y d first_y s t == evaluate c b a t);
    if d = r then begin
      line_through_anchor d first_y s;
      assert (w == first_y);
      doubling_uses_slope r w s
    end else begin
      line_through_anchor d first_y s;
      slope_of_two_evaluations d first_y s d r;
      reflect_line d first_y s t
    end
  end

private let finish_quadratic_chord (x y u m r w c b a:C.elem)
  : Lemma
      (requires Euclid.is_prime C.prime /\ r <> x /\ r <> u /\ on_curve (Affine (r, w)) /\
        evaluate c b a r == w /\ evaluate c b a x == y /\ m == C.fadd (C.fmul c (C.fadd x u)) b /\
        (let d = C.fsub (square m) (secant_correction curve_a x u) in
         C.fsub (curve_rhs curve_a r) (square (line_y x y m r)) ==
           C.fmul (C.fmul (C.fsub r x) (C.fsub r u)) (C.fsub r d) /\
         C.fsub (tangent_numerator curve_a x) (C.fmul (C.fmul two y) m) ==
           C.fmul (C.fsub u x) (C.fsub d x)))
      (ensures (let d = C.fsub (square m) (secant_correction curve_a x u) in
        affine_add (Affine (d, opposite (line_y x y m d))) (Affine (r, w)) ==
          third_sum_from_quadratic x u r c b a)) =
  let d = C.fsub (square m) (secant_correction curve_a x u) in
  let line_r = line_y x y m r in
  quadratic_at_third_point x y u m r w c b a;
  if r = d && c <> C.zero then begin
    let inverse = C.finv c in
    M.lemma_div_mod_prime #C.prime c;
    subtraction_is_zero r d;
    product_is_zero c (C.fadd w line_r);
    assert (C.fadd w line_r == C.zero);
    assert (C.fadd (C.fadd w line_r) (opposite line_r) == w) by (ring_eq ());
    M.lemma_add_mod_comm #C.prime C.zero (opposite line_r);
    M.lemma_add_mod_one #C.prime (opposite line_r);
    assert (w == opposite line_r);
    eval_diff_from_line c b a x y u m r;
    doubled_second_slope x y u m c inverse r w
  end;
  finish_quadratic_sum x y u m r w c b a

private let interpolate_through_third (x y u m r w:C.elem)
  : Tot (C.elem & C.elem & C.elem) =
  let product = C.fmul (C.fsub r x) (C.fsub r u) in
  let c = C.fmul (C.fsub w (line_y x y m r)) (C.finv product) in
  let b = C.fsub m (C.fmul c (C.fadd x u)) in
  let a = C.fsub y (C.fadd (C.fmul c (square x)) (C.fmul b x)) in
  c, b, a

private let interpolation_points (x y u m r w:C.elem)
  : Lemma
      (requires Euclid.is_prime C.prime /\ x <> r /\ u <> r)
      (ensures (let c, b, a = interpolate_through_third x y u m r w in
        evaluate c b a x == y /\ evaluate c b a u == line_y x y m u /\ evaluate c b a r == w /\
        m == C.fadd (C.fmul c (C.fadd x u)) b)) =
  let c, b, a = interpolate_through_third x y u m r w in
  let product = C.fmul (C.fsub r x) (C.fsub r u) in
  let term_b = C.fmul c (C.fadd x u) in
  let term_a = C.fadd (C.fmul c (square x)) (C.fmul b x) in
  subtract_and_restore m term_b;
  subtract_and_restore y term_a;
  M.lemma_add_mod_comm #C.prime b term_b;
  M.lemma_add_mod_comm #C.prime a term_a;
  assert (evaluate c b a x == y);
  eval_diff_from_line c b a x y u m u;
  subtraction_is_zero u u;
  M.lemma_mul_mod_comm #C.prime (C.fsub u x) C.zero;
  times_zero (C.fsub u x);
  M.lemma_mul_mod_comm #C.prime c C.zero;
  times_zero c;
  subtraction_is_zero (evaluate c b a u) (line_y x y m u);
  eval_diff_from_line c b a x y u m r;
  subtraction_is_zero r x;
  subtraction_is_zero r u;
  product_is_zero (C.fsub r x) (C.fsub r u);
  M.lemma_div_mod_eq_mul_mod #C.prime (C.fsub w (line_y x y m r)) product c;
  subtract_and_restore (evaluate c b a r) (line_y x y m r);
  subtract_and_restore w (line_y x y m r)

private let sum_of_three_coordinates_rotates (x u r:C.elem)
  : Lemma (C.fadd (C.fadd x u) r == C.fadd (C.fadd u r) x) =
  assert (C.fadd (C.fadd x u) r == C.fadd (C.fadd u r) x) by (ring_eq ())

private let affine_addition_associates_at_distinct_coordinates (x y u v r w:C.elem)
  : Lemma
      (requires Euclid.is_prime C.prime /\ x <> u /\ u <> r /\ r <> x /\
        on_curve (Affine (x, y)) /\ on_curve (Affine (u, v)) /\ on_curve (Affine (r, w)))
      (ensures affine_add (affine_add (Affine (x, y)) (Affine (u, v))) (Affine (r, w)) ==
        affine_add (Affine (x, y)) (affine_add (Affine (u, v)) (Affine (r, w)))) =
  let m = secant_slope x y u v in
  let n = secant_slope u v r w in
  let c, b, a = interpolate_through_third x y u m r w in
  let c_rot, b_rot, a_rot = interpolate_through_third u v r n x y in
  slope_endpoint x y u v;
  slope_endpoint u v r w;
  interpolation_points x y u m r w;
  interpolation_points u v r n x y;
  three_evaluations_determine_quadratic c b a c_rot b_rot a_rot x u r;
  secant_intersection_factorizes x y u v r;
  secant_intersection_factorizes u v r w x;
  finish_quadratic_chord x y u m r w c b a;
  finish_quadratic_chord u v r n x y c_rot b_rot a_rot;
  reflect_line x y m (C.fsub (square m) (secant_correction curve_a x u));
  reflect_line u v n (C.fsub (square n) (secant_correction curve_a u r));
  affine_addition_commutes (affine_add (Affine (u, v)) (Affine (r, w))) (Affine (x, y));
  sum_of_three_coordinates_rotates x u r

(* At a repeated endpoint the derivative replaces cancellation of the
   two distinct x-coordinate differences. *)
private let quadratic_at_repeated_endpoint (x y u m c b tangent:C.elem)
  : Lemma
      (requires Euclid.is_prime C.prime /\ x <> u /\ y <> C.zero /\
        m == C.fadd (C.fmul c (C.fadd x u)) b /\ tangent == C.fadd (C.fmul c (C.fadd x x)) b /\
        tangent_numerator curve_a x == C.fmul (C.fmul two y) tangent /\
        (let d = C.fsub (square m) (secant_correction curve_a x u) in
         C.fsub (tangent_numerator curve_a x) (C.fmul (C.fmul two y) m) ==
           C.fmul (C.fsub u x) (C.fsub d x)))
      (ensures (let d = C.fsub (square m) (secant_correction curve_a x u) in
        C.fmul c (C.fadd y y) == C.fsub x d /\ (c <> C.zero ==> d <> x))) =
  let d = C.fsub (square m) (secant_correction curve_a x u) in
  let dy = C.fmul two y in
  let delta = C.fsub x u in
  let t = C.fsub x d in
  subtraction (tangent_numerator curve_a x) (C.fmul dy m);
  subtraction x u;
  assert (minus (C.fmul dy (C.fadd (C.fmul c (C.fadd x x)) b)) (C.fmul dy (C.fadd (C.fmul c (C.fadd x u)) b)) ==
    C.fmul (C.fmul c dy) (minus x u)) by (norm [delta_only [`%minus]]; ring_eq ());
  reverse_difference u x;
  reverse_difference d x;
  assert (C.fmul (opposite delta) (opposite t) == C.fmul t delta) by (ring_eq ());
  subtraction_is_zero x u;
  cancel_nonzero_factor (C.fmul c dy) t delta;
  assert (dy == C.fadd y y) by (ring_eq ());
  if c <> C.zero && d = x then begin
    subtraction_is_zero x d;
    assert_norm (two <> C.zero);
    product_is_zero c dy;
    product_is_zero two y
  end

private let double_and_add_commute (p r:curve_point)
  : Lemma
      (requires Euclid.is_prime C.prime /\ on_curve p /\ on_curve r /\ point_u p <> point_u r)
      (ensures affine_add (affine_add p p) r == affine_add (affine_add p r) p) =
  match p, r with
  | Infinity, _ | _, Infinity -> ()
  | Affine (x, y), Affine (u, v) ->
    if y = C.zero then begin
      assert_norm (opposite C.zero == C.zero);
      affine_addition_commutes p r;
      cancel_right_addend r p
    end else begin
      let dy = C.fmul two y in
      let tangent = C.fmul (tangent_numerator curve_a x) (C.finv dy) in
      let m = secant_slope x y u v in
      let c, b, a = interpolate_through_third x y x tangent u v in
      let d_tangent = C.fsub (square tangent) (secant_correction curve_a x x) in
      let d_secant = C.fsub (square m) (secant_correction curve_a x u) in
      assert_norm (two <> C.zero);
      product_is_zero two y;
      M.lemma_div_mod_eq_mul_mod #C.prime (tangent_numerator curve_a x) dy tangent;
      doubling_uses_slope x y tangent;
      interpolation_points x y x tangent u v;
      subtraction_is_zero x x;
      M.lemma_mul_mod_comm #C.prime C.zero (C.fsub d_tangent x);
      times_zero (C.fsub d_tangent x);
      subtraction_is_zero (tangent_numerator curve_a x) (C.fmul dy tangent);
      chord_intersection_from_residual x y x tangent u;
      finish_quadratic_chord x y x tangent u v c b a;
      secant_intersection_factorizes x y u v x;
      eval_through_two_points x y u v c b a;
      quadratic_at_repeated_endpoint x y u m c b tangent;
      line_through_anchor x y m;
      finish_quadratic_sum x y u m x y c b a;
      reflect_line x y m d_secant;
      sum_of_three_coordinates_rotates x x u;
      sum_of_three_coordinates_rotates x u x
    end

private let negation_involves_no_loss (p:curve_point)
  : Lemma (affine_negate (affine_negate p) == p) =
  match p with
  | Infinity -> ()
  | Affine (_, y) -> opposite_involution y

private let associate_with_inverse_pair (p q r:curve_point)
  : Lemma
      (requires Euclid.is_prime C.prime /\ on_curve p /\ on_curve q /\ on_curve r /\
        (r == affine_negate q \/ r == affine_negate p \/ q == affine_negate p))
      (ensures affine_add (affine_add p q) r == affine_add p (affine_add q r)) =
  if r = affine_negate q then begin
    affine_additive_inverse q;
    cancel_right_addend p q
  end else if r = affine_negate p then begin
    affine_addition_commutes p q;
    cancel_right_addend q p;
    negation_involves_no_loss p;
    affine_addition_commutes p (affine_add q r);
    cancel_right_addend q r
  end else begin
    affine_additive_inverse p;
    negation_involves_no_loss p;
    affine_addition_commutes q r;
    affine_addition_commutes p (affine_add r q);
    cancel_right_addend r q
  end

let affine_addition_associates (p q r:curve_point)
  : Lemma
      (requires Euclid.is_prime C.prime /\ on_curve p /\ on_curve q /\ on_curve r)
      (ensures affine_add (affine_add p q) r == affine_add p (affine_add q r)) =
  match p, q, r with
  | Infinity, _, _ | _, Infinity, _ | _, _, Infinity -> ()
  | Affine (x, y), Affine (u, v), Affine (t, w) ->
    if r = affine_negate q || r = affine_negate p || q = affine_negate p then
      associate_with_inverse_pair p q r
    else begin
      if x = u then square_roots v y;
      if u = t then square_roots w v;
      if x = t then square_roots w y;
      if x = t then begin
        assert (p == r);
        affine_addition_commutes q p;
        affine_addition_commutes (affine_add p q) p
      end else if x = u then begin
        assert (p == q);
        double_and_add_commute p r;
        affine_addition_commutes (affine_add p r) p
      end else if u = t then begin
        assert (q == r);
        double_and_add_commute q p;
        affine_addition_commutes p q;
        affine_addition_commutes (affine_add q q) p
      end else affine_addition_associates_at_distinct_coordinates x y u v t w
    end
