module Tls.X25519Prime

module C = Spec.Curve25519
module E = FStar.Math.Euclid
open Tls.Primality

#set-options "--fuel 1 --ifuel 1 --split_queries always --z3rlimit 40"

(* Pocklington certificate for the pinned modulus. Small leaves are checked by
   trial division. All modular powers and Bezout equalities are computed in F*. *)
private let p7 : pos = 7
private let p41 : pos = 41
private let p97 : pos = 97
private let p103 : pos = 103
private let p127 : pos = 127
private let p173 : pos = 173
private let p419 : pos = 419
private let p991 : pos = 991
private let p8574133 : pos = 8574133
private let p1919519569386763 : pos = 1919519569386763
private let p569003 : pos = 569003
private let p2773320623 : pos = 2773320623
private let p72106336199 : pos = 72106336199
private let large_inner_factor : pos = 75445702479781427272750846543864801
private let p1723 : pos = 1723
private let p430751 : pos = 430751
private let p4153 : pos = 4153
private let p31757755568855353 : pos = 31757755568855353
private let large_modulus_factor : pos = 74058212732561358302231226437062788676166966415465897661863160754340907
private let curve25519_modulus : pos = C.prime

private let prime_p7 () : Lemma (E.is_prime p7) =
  assert_norm (no_divisor_upto p7 2);
  small_prime_certificate p7 2

private let prime_p41 () : Lemma (E.is_prime p41) =
  assert_norm (no_divisor_upto p41 6);
  small_prime_certificate p41 6

private let prime_p97 () : Lemma (E.is_prime p97) =
  assert_norm (no_divisor_upto p97 9);
  small_prime_certificate p97 9

private let prime_p103 () : Lemma (E.is_prime p103) =
  assert_norm (no_divisor_upto p103 10);
  small_prime_certificate p103 10

private let prime_p127 () : Lemma (E.is_prime p127) =
  assert_norm (no_divisor_upto p127 11);
  small_prime_certificate p127 11

private let prime_p173 () : Lemma (E.is_prime p173) =
  assert_norm (no_divisor_upto p173 13);
  small_prime_certificate p173 13

private let prime_p419 () : Lemma (E.is_prime p419) =
  assert_norm (no_divisor_upto p419 20);
  small_prime_certificate p419 20

private let prime_p991 () : Lemma (E.is_prime p991) =
  assert_norm (no_divisor_upto p991 31);
  small_prime_certificate p991 31

private let prime_p8574133 () : Lemma (E.is_prime p8574133) =
  let r1 = (-406419) in
  let s1 = 1014251 in
  let r2 = (-1779671) in
  let s2 = 3531099 in
  prime_p991 ();
  assert_norm (certificate_arithmetic p8574133 p991 2 r1 s1);
  checked_witness p8574133 p991 2 r1 s1;
  prime_p103 ();
  assert_norm (certificate_arithmetic p8574133 p103 2 r2 s2);
  checked_witness p8574133 p103 2 r2 s2;
  two_factor_certificate p8574133 p991 p103 2 2 r1 s1 r2 s2

private let prime_p1919519569386763 () : Lemma (E.is_prime p1919519569386763) =
  let r1 = (-712619969572013) in
  let s1 = 1290547218147893 in
  let r2 = (-561939919808897) in
  let s2 = 1870148777187772 in
  prime_p8574133 ();
  assert_norm (certificate_arithmetic p1919519569386763 p8574133 2 r1 s1);
  checked_witness p1919519569386763 p8574133 2 r1 s1;
  prime_p127 ();
  assert_norm (certificate_arithmetic p1919519569386763 p127 2 r2 s2);
  checked_witness p1919519569386763 p127 2 r2 s2;
  two_factor_certificate p1919519569386763 p8574133 p127 2 2 r1 s1 r2 s2

private let prime_p569003 () : Lemma (E.is_prime p569003) =
  let r1 = (-221318) in
  let s1 = 533245 in
  let r2 = (-267208) in
  let s2 = 345875 in
  prime_p419 ();
  assert_norm (certificate_arithmetic p569003 p419 2 r1 s1);
  checked_witness p569003 p419 2 r1 s1;
  prime_p97 ();
  assert_norm (certificate_arithmetic p569003 p97 2 r2 s2);
  checked_witness p569003 p97 2 r2 s2;
  two_factor_certificate p569003 p419 p97 2 2 r1 s1 r2 s2

private let prime_p2773320623 () : Lemma (E.is_prime p2773320623) =
  let r1 = (-1794440137) in
  let s1 = 2440407146 in
  prime_p569003 ();
  assert_norm (certificate_arithmetic p2773320623 p569003 2 r1 s1);
  checked_witness p2773320623 p569003 2 r1 s1;
  one_factor_certificate p2773320623 p569003 2 r1 s1

private let prime_p72106336199 () : Lemma (E.is_prime p72106336199) =
  let r1 = (-7584709) in
  let s1 = 8149528284 in
  prime_p2773320623 ();
  assert_norm (certificate_arithmetic p72106336199 p2773320623 2 r1 s1);
  checked_witness p72106336199 p2773320623 2 r1 s1;
  one_factor_certificate p72106336199 p2773320623 2 r1 s1

private let prime_large_inner_factor () : Lemma (E.is_prime large_inner_factor) =
  let r1 = (-56113048138023733339996598108928949) in
  let s1 = 74602835786463724888147869570305675 in
  let r2 = (-53127031540805846987153763991134102) in
  let s2 = 55965016733432503242248684386325671 in
  prime_p1919519569386763 ();
  assert_norm (certificate_arithmetic large_inner_factor p1919519569386763 2 r1 s1);
  checked_witness large_inner_factor p1919519569386763 2 r1 s1;
  prime_p72106336199 ();
  assert_norm (certificate_arithmetic large_inner_factor p72106336199 2 r2 s2);
  checked_witness large_inner_factor p72106336199 2 r2 s2;
  two_factor_certificate large_inner_factor p1919519569386763 p72106336199 2 2 r1 s1 r2 s2

private let prime_p1723 () : Lemma (E.is_prime p1723) =
  let r1 = (-908) in
  let s1 = 1695 in
  let r2 = (-137) in
  let s2 = 747 in
  prime_p41 ();
  assert_norm (certificate_arithmetic p1723 p41 2 r1 s1);
  checked_witness p1723 p41 2 r1 s1;
  prime_p7 ();
  assert_norm (certificate_arithmetic p1723 p7 2 r2 s2);
  checked_witness p1723 p7 2 r2 s2;
  two_factor_certificate p1723 p41 p7 2 2 r1 s1 r2 s2

private let prime_p430751 () : Lemma (E.is_prime p430751) =
  let r1 = (-135274) in
  let s1 = 198753 in
  prime_p1723 ();
  assert_norm (certificate_arithmetic p430751 p1723 2 r1 s1);
  checked_witness p430751 p1723 2 r1 s1;
  one_factor_certificate p430751 p1723 2 r1 s1

private let prime_p4153 () : Lemma (E.is_prime p4153) =
  let r1 = (-2663) in
  let s1 = 3405 in
  prime_p173 ();
  assert_norm (certificate_arithmetic p4153 p173 2 r1 s1);
  checked_witness p4153 p173 2 r1 s1;
  one_factor_certificate p4153 p173 2 r1 s1

private let prime_p31757755568855353 () : Lemma (E.is_prime p31757755568855353) =
  let r1 = (-7419369626816150) in
  let s1 = 15419847897348699 in
  let r2 = (-22348182751067372) in
  let s2 = 25117532289192573 in
  prime_p430751 ();
  assert_norm (certificate_arithmetic p31757755568855353 p430751 2 r1 s1);
  checked_witness p31757755568855353 p430751 2 r1 s1;
  prime_p4153 ();
  assert_norm (certificate_arithmetic p31757755568855353 p4153 2 r2 s2);
  checked_witness p31757755568855353 p4153 2 r2 s2;
  two_factor_certificate p31757755568855353 p430751 p4153 2 2 r1 s1 r2 s2

private let prime_large_modulus_factor () : Lemma (E.is_prime large_modulus_factor) =
  let r1 = (-66117633491858138461393741777649859022484251587227054915412604379442197) in
  let s1 = 70463328703800545008217672123162676565183935400628861884889913886334520 in
  let r2 = (-12399670712182237045161807348470345042472065485440476986607377034942449) in
  let s2 = 18232248056023258384404751131439975669387062239511397558448549501188471 in
  prime_large_inner_factor ();
  assert_norm (certificate_arithmetic large_modulus_factor large_inner_factor 2 r1 s1);
  checked_witness large_modulus_factor large_inner_factor 2 r1 s1;
  prime_p31757755568855353 ();
  assert_norm (certificate_arithmetic large_modulus_factor p31757755568855353 2 r2 s2);
  checked_witness large_modulus_factor p31757755568855353 2 r2 s2;
  two_factor_certificate large_modulus_factor large_inner_factor p31757755568855353 2 2 r1 s1 r2 s2

let curve25519_is_prime () : Lemma (E.is_prime C.prime) =
  let r1 = (-409719996120619553712206717513598108624848060785013849502386565616653579131) in
  let s1 = 55540832096118778044507775605005710249233119951144946814680141076505643269084 in
  prime_large_modulus_factor ();
  assert_norm (certificate_arithmetic curve25519_modulus large_modulus_factor 2 r1 s1);
  checked_witness curve25519_modulus large_modulus_factor 2 r1 s1;
  one_factor_certificate curve25519_modulus large_modulus_factor 2 r1 s1
