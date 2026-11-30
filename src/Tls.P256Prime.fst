module Tls.P256Prime

module P256 = Spec.P256.PointOps
module E = FStar.Math.Euclid
open Tls.Primality

#set-options "--fuel 1 --ifuel 1 --split_queries always --z3rlimit 40"

(* Pocklington certificates for the scalar order and the field modulus. *)
private let p5 : pos = 5
private let p197 : pos = 197
private let p313 : pos = 313
private let p3023 : pos = 3023
private let p3677 : pos = 3677
private let p78283 : pos = 78283
private let p104471 : pos = 104471
private let p155317 : pos = 155317
private let p191039911 : pos = 191039911
private let p208150935158385979 : pos = 208150935158385979
private let large_order_factor : pos = 2624747550333869278416773953
private let p3969899 : pos = 3969899
private let p1002328039319 : pos = 1002328039319
private let curve_order : pos = P256.order
private let p704251 : pos = 704251
private let p46076956964474543 : pos = 46076956964474543
private let p66417393611 : pos = 66417393611
private let p11290956913871 : pos = 11290956913871
private let large_inner_factor : pos = 774023187263532362759620327192479577272145303
private let large_modulus_factor : pos = 835945042244614951780389953367877943453916927241
private let field_modulus : pos = P256.prime

private let prime_p5 () : Lemma (E.is_prime p5) =
  assert_norm (no_divisor_upto p5 2);
  small_prime_certificate p5 2

private let prime_p197 () : Lemma (E.is_prime p197) =
  assert_norm (no_divisor_upto p197 14);
  small_prime_certificate p197 14

private let prime_p313 () : Lemma (E.is_prime p313) =
  assert_norm (no_divisor_upto p313 17);
  small_prime_certificate p313 17

private let prime_p3023 () : Lemma (E.is_prime p3023) =
  assert_norm (no_divisor_upto p3023 54);
  small_prime_certificate p3023 54

private let prime_p3677 () : Lemma (E.is_prime p3677) =
  assert_norm (no_divisor_upto p3677 60);
  small_prime_certificate p3677 60

private let prime_p78283 () : Lemma (E.is_prime p78283) =
  assert_norm (no_divisor_upto p78283 279);
  small_prime_certificate p78283 279

private let prime_p104471 () : Lemma (E.is_prime p104471) =
  assert_norm (no_divisor_upto p104471 323);
  small_prime_certificate p104471 323

private let prime_p155317 () : Lemma (E.is_prime p155317) =
  assert_norm (no_divisor_upto p155317 394);
  small_prime_certificate p155317 394

private let prime_p191039911 () : Lemma (E.is_prime p191039911) =
  let r1 = (-27746025) in
  let s1 = 69522358 in
  prime_p155317 ();
  assert_norm (certificate_arithmetic p191039911 p155317 2 r1 s1);
  checked_witness p191039911 p155317 2 r1 s1;
  one_factor_certificate p191039911 p155317 2 r1 s1

private let prime_p208150935158385979 () : Lemma (E.is_prime p208150935158385979) =
  let r1 = (-57689276452991746) in
  let s1 = 133855595432530999 in
  let r2 = (-59871859561029959) in
  let s2 = 70005499209399486 in
  prime_p191039911 ();
  assert_norm (certificate_arithmetic p208150935158385979 p191039911 2 r1 s1);
  checked_witness p208150935158385979 p191039911 2 r1 s1;
  prime_p3023 ();
  assert_norm (certificate_arithmetic p208150935158385979 p3023 2 r2 s2);
  checked_witness p208150935158385979 p3023 2 r2 s2;
  two_factor_certificate p208150935158385979 p191039911 p3023 2 2 r1 s1 r2 s2

private let prime_large_order_factor () : Lemma (E.is_prime large_order_factor) =
  let r1 = (-7192675947259547095846255) in
  let s1 = 2035673288804527262494271578 in
  prime_p208150935158385979 ();
  assert_norm (certificate_arithmetic large_order_factor p208150935158385979 2 r1 s1);
  checked_witness large_order_factor p208150935158385979 2 r1 s1;
  one_factor_certificate large_order_factor p208150935158385979 2 r1 s1

private let prime_p3969899 () : Lemma (E.is_prime p3969899) =
  let r1 = (-1186951) in
  let s1 = 2243650 in
  prime_p104471 ();
  assert_norm (certificate_arithmetic p3969899 p104471 2 r1 s1);
  checked_witness p3969899 p104471 2 r1 s1;
  one_factor_certificate p3969899 p104471 2 r1 s1

private let prime_p1002328039319 () : Lemma (E.is_prime p1002328039319) =
  let r1 = (-159103877307) in
  let s1 = 718861591819 in
  prime_p3969899 ();
  assert_norm (certificate_arithmetic p1002328039319 p3969899 2 r1 s1);
  checked_witness p1002328039319 p3969899 2 r1 s1;
  one_factor_certificate p1002328039319 p3969899 2 r1 s1

let p256_order_is_prime () : Lemma (E.is_prime P256.order) =
  let r1 = (-39056061057604895623894328425221634065315908529882929548383616334901599789017) in
  let s1 = 51921223869577043025896233410665706485550009771255122920941358412934482395187 in
  let r2 = (-6306846593464998713267894978977654199470285288516574978017596443495004344351) in
  let s2 = 9631013060085677371482002832704039550345574303883859918124457045788451041694 in
  prime_large_order_factor ();
  assert_norm (certificate_arithmetic curve_order large_order_factor 2 r1 s1);
  checked_witness curve_order large_order_factor 2 r1 s1;
  prime_p1002328039319 ();
  assert_norm (certificate_arithmetic curve_order p1002328039319 2 r2 s2);
  checked_witness curve_order p1002328039319 2 r2 s2;
  two_factor_certificate curve_order large_order_factor p1002328039319 2 2 r1 s1 r2 s2

private let prime_p704251 () : Lemma (E.is_prime p704251) =
  let r1 = (-108125) in
  let s1 = 512127 in
  let r2 = (-250229) in
  let s2 = 306580 in
  prime_p313 ();
  assert_norm (certificate_arithmetic p704251 p313 2 r1 s1);
  checked_witness p704251 p313 2 r1 s1;
  prime_p5 ();
  assert_norm (certificate_arithmetic p704251 p5 2 r2 s2);
  checked_witness p704251 p5 2 r2 s2;
  two_factor_certificate p704251 p313 p5 2 2 r1 s1 r2 s2

private let prime_p46076956964474543 () : Lemma (E.is_prime p46076956964474543) =
  let r1 = (-4696304454204081) in
  let s1 = 14499061334772664 in
  let r2 = (-23879896510863973) in
  let s2 = 41560644167870315 in
  prime_p704251 ();
  assert_norm (certificate_arithmetic p46076956964474543 p704251 2 r1 s1);
  checked_witness p46076956964474543 p704251 2 r1 s1;
  prime_p78283 ();
  assert_norm (certificate_arithmetic p46076956964474543 p78283 2 r2 s2);
  checked_witness p46076956964474543 p78283 2 r2 s2;
  two_factor_certificate p46076956964474543 p704251 p78283 2 2 r1 s1 r2 s2

private let prime_p66417393611 () : Lemma (E.is_prime p66417393611) =
  let r1 = (-49298816584) in
  let s1 = 49445954925 in
  let r2 = (-26739653989) in
  let s2 = 51215684949 in
  prime_p3677 ();
  assert_norm (certificate_arithmetic p66417393611 p3677 2 r1 s1);
  checked_witness p66417393611 p3677 2 r1 s1;
  prime_p197 ();
  assert_norm (certificate_arithmetic p66417393611 p197 2 r2 s2);
  checked_witness p66417393611 p197 2 r2 s2;
  two_factor_certificate p66417393611 p3677 p197 2 2 r1 s1 r2 s2

private let prime_p11290956913871 () : Lemma (E.is_prime p11290956913871) =
  let r1 = (-4140268376953) in
  let s1 = 4247528171144 in
  prime_p66417393611 ();
  assert_norm (certificate_arithmetic p11290956913871 p66417393611 2 r1 s1);
  checked_witness p11290956913871 p66417393611 2 r1 s1;
  one_factor_certificate p11290956913871 p66417393611 2 r1 s1

private let prime_large_inner_factor () : Lemma (E.is_prime large_inner_factor) =
  let r1 = (-195894836048269483691189999882415607806979835) in
  let s1 = 632032488684931311808149900400938671518447982 in
  let r2 = (-25848874546239207388856993115695594837749793) in
  let s2 = 320823578353898442153005187681585320549721256 in
  prime_p46076956964474543 ();
  assert_norm (certificate_arithmetic large_inner_factor p46076956964474543 2 r1 s1);
  checked_witness large_inner_factor p46076956964474543 2 r1 s1;
  prime_p11290956913871 ();
  assert_norm (certificate_arithmetic large_inner_factor p11290956913871 2 r2 s2);
  checked_witness large_inner_factor p11290956913871 2 r2 s2;
  two_factor_certificate large_inner_factor p46076956964474543 p11290956913871 2 2 r1 s1 r2 s2

private let prime_large_modulus_factor () : Lemma (E.is_prime large_modulus_factor) =
  let r1 = (-753509359011803945872605034392251507628474740084) in
  let s1 = 829816007257442285709994915664332448456883264405 in
  prime_large_inner_factor ();
  assert_norm (certificate_arithmetic large_modulus_factor large_inner_factor 2 r1 s1);
  checked_witness large_modulus_factor large_inner_factor 2 r1 s1;
  one_factor_certificate large_modulus_factor large_inner_factor 2 r1 s1

let p256_modulus_is_prime () : Lemma (E.is_prime P256.prime) =
  let r1 = (-15448311581982382821756396509525202587693568224294205004967363464185155815691) in
  let s1 = 35893950584104763925847036954507472337811148100266109799856099637894785463246 in
  prime_large_modulus_factor ();
  assert_norm (certificate_arithmetic field_modulus large_modulus_factor 2 r1 s1);
  checked_witness field_modulus large_modulus_factor 2 r1 s1;
  one_factor_certificate field_modulus large_modulus_factor 2 r1 s1
