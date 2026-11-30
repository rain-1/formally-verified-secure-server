module Tls.Primality

(* Pocklington certificates with one or two large prime factors of n - 1. *)
module E = FStar.Math.Euclid
module F = FStar.Math.Fermat
module L = FStar.Math.Lemmas
module N = Lib.NatMod
module P = Lib.Exponentiation.Definition
module Classical = FStar.Classical
open FStar.Mul

#set-options "--fuel 1 --ifuel 1 --split_queries always --z3rlimit 40"

let repeat_period (#t:Type) (m:P.comm_monoid t) (base:t) (period:pos) (n:nat)
  : Lemma
      (requires P.pow m base period == m.P.one)
      (ensures P.pow m base n == P.pow m base (n % period)) =
  let quotient = n / period in
  let remainder = n % period in
  L.lemma_div_mod n period;
  P.lemma_pow_mul m base period quotient;
  P.lemma_pow_one m quotient;
  P.lemma_pow_add m base (period * quotient) remainder;
  m.P.lemma_mul_comm m.P.one (P.pow m base remainder);
  m.P.lemma_one (P.pow m base remainder)

private let rec gcd_of_periods (#t:Type) (m:P.comm_monoid t) (base:t)
    (left:nat{P.pow m base left == m.P.one}) (right:nat{P.pow m base right == m.P.one})
  : Tot (d:nat{E.is_gcd left right d /\ P.pow m base d == m.P.one}) (decreases right) =
  if right = 0 then (E.is_gcd_0 left; left)
  else begin
    let remainder = left % right in
    repeat_period m base right left;
    let d = gcd_of_periods m base right remainder in
    E.is_gcd_plus right remainder (left / right) d;
    L.lemma_div_mod left right;
    E.is_gcd_symmetric right left d;
    d
  end

let prime_period_divides (#t:Type) (m:P.comm_monoid t) (base:t) (q:pos{E.is_prime q}) (n:nat)
  : Lemma
      (requires base =!= m.P.one /\ P.pow m base q == m.P.one /\ P.pow m base n == m.P.one)
      (ensures q `E.divides` n) =
  let d = gcd_of_periods m base q n in
  P.lemma_pow1 m base;
  assert (d `E.divides` q);
  assert (d <> 1);
  assert (d == q)

private let rec same_power (a:nat) (n:nat)
  : Lemma (ensures F.pow a n == N.pow a n) (decreases n) =
  if n = 0 then () else same_power a (n - 1)

private let reduce_power (n:pos{n > 1}) (p:pos{p > 1}) (a:N.nat_mod n) (e:nat)
  : Lemma
      (requires n % p == 0)
      (ensures N.pow_mod #n a e % p == P.pow (N.mk_nat_mod_comm_monoid p) (a % p) e) =
  N.lemma_pow_mod #n a e;
  L.lemma_div_mod n p;
  L.modulo_modulo_lemma (N.pow a e) p (n / p);
  N.lemma_pow_mod_base a e p;
  N.lemma_pow_nat_mod_is_pow #p (a % p) e

private let factor_witness (n:pos{n > 1}) (q:pos{q > 1}) (a:N.nat_mod n)
    (r s:int) : prop =
  (n - 1) % q == 0 /\ N.pow_mod #n a (n - 1) == 1 /\
  r * n + s * (N.pow_mod #n a ((n - 1) / q) - 1) == 1

(* A certified prime factor of n - 1 divides p - 1 for every prime divisor p of n. *)
private let certified_factor_divides_prime_divisor_minus_one (n:pos{n > 1})
    (p:pos{E.is_prime p}) (q:pos{E.is_prime q}) (a:N.nat_mod n) (r s:int)
  : Lemma
      (requires p `E.divides` n /\ factor_witness n q a r s)
      (ensures q `E.divides` (p - 1)) =
  let m = N.mk_nat_mod_comm_monoid p in
  let exponent = (n - 1) / q in
  let reduced_base = a % p in
  let b = P.pow m reduced_base exponent in
  let b_n = N.pow_mod #n a exponent in
  E.divides_mod n p;
  reduce_power n p a exponent;
  reduce_power n p a (n - 1);
  L.small_mod 1 p;
  L.lemma_div_mod (n - 1) q;
  P.lemma_pow_mul m reduced_base exponent q;
  assert (P.pow m b q == 1);
  if b = 0 then begin
    N.lemma_pow_nat_mod_is_pow #p b q;
    N.lemma_pow_zero q
  end;
  if b = 1 then begin
    L.lemma_div_mod b_n p;
    assert ((b_n - 1) == (b_n / p) * p);
    assert (p `E.divides` (b_n - 1));
    E.divides_mult_right r n p;
    E.divides_mult_right s (b_n - 1) p;
    E.divides_plus (r * n) (s * (b_n - 1)) p;
    E.divides_1 p
  end;
  L.small_mod b p;
  F.fermat_alt p b;
  same_power b (p - 1);
  N.lemma_pow_nat_mod_is_pow #p b (p - 1);
  prime_period_divides m b q (p - 1)

private let proper_divisor (n:pos{n > 1})
  : Lemma
      (requires ~(E.is_prime n))
      (ensures exists (d:pos). 1 < d /\ d < n /\ d `E.divides` n) =
  let violates (d:int) = d `E.divides` n /\ d <> 1 /\ d <> -1 /\ d <> n /\ d <> -n in
  let goal = exists (d:pos). 1 < d /\ d < n /\ d `E.divides` n in
  assert (exists (d:int). violates d);
  Classical.exists_elim goal #int #violates () (fun d ->
    let a = if d < 0 then (E.divides_opp d n; -d) else d in
    assert (a `E.divides` n);
    assert (a <> 0);
    E.divides_mod n a;
    L.lemma_div_mod n a;
    assert (n / a > 0);
    assert (1 < a /\ a < n);
    ())

private let rec prime_divisor_exists (n:pos{n > 1})
  : Lemma
      (ensures exists (p:pos). p <= n /\ E.is_prime p /\ p `E.divides` n)
      (decreases n) =
  let goal = exists (p:pos). p <= n /\ E.is_prime p /\ p `E.divides` n in
  Classical.excluded_middle (E.is_prime n);
  Classical.or_elim #(E.is_prime n) #(~(E.is_prime n)) #(fun _ -> goal)
    (fun _ -> E.divides_reflexive n)
    (fun _ ->
      proper_divisor n;
      Classical.exists_elim goal #pos #(fun d -> 1 < d /\ d < n /\ d `E.divides` n) () (fun d ->
        prime_divisor_exists d;
        Classical.exists_elim goal #pos #(fun p -> p <= d /\ E.is_prime p /\ p `E.divides` d) () (fun p ->
          E.divides_transitive p d n;
          ());
        ()))

private let small_prime_divisor (n:pos{n > 1})
  : Lemma
      (requires ~(E.is_prime n))
      (ensures exists (p:pos). p * p <= n /\ E.is_prime p /\ p `E.divides` n) =
  let goal = exists (p:pos). p * p <= n /\ E.is_prime p /\ p `E.divides` n in
  proper_divisor n;
  Classical.exists_elim goal #pos #(fun d -> 1 < d /\ d < n /\ d `E.divides` n) () (fun d ->
    E.divides_mod n d;
    L.lemma_div_mod n d;
    let k = n / d in
    assert (1 < k /\ n == k * d);
    let factor = if d <= k then d else k in
    assert (factor `E.divides` n /\ factor * factor <= n);
    prime_divisor_exists factor;
    Classical.exists_elim goal #pos #(fun p -> p <= factor /\ E.is_prime p /\ p `E.divides` factor) () (fun p ->
      E.divides_transitive p factor n;
      assert (p * p <= n);
      ());
    ())

private let primality_by_divisors (n:pos{n > 1})
    (excludes: (p:pos{p * p <= n /\ E.is_prime p /\ p `E.divides` n}) -> Lemma False)
  : Lemma (E.is_prime n) =
  Classical.excluded_middle (E.is_prime n);
  Classical.or_elim #(E.is_prime n) #(~(E.is_prime n)) #(fun _ -> E.is_prime n)
    (fun _ -> ())
    (fun _ ->
      small_prime_divisor n;
      Classical.exists_elim False #pos #(fun p -> p * p <= n /\ E.is_prime p /\ p `E.divides` n) () (fun p ->
        excludes p;
        ()))

private let edge_of_multiple (value:pos) (factor:pos)
  : Lemma (requires factor `E.divides` value) (ensures value >= factor) =
  E.divides_mod value factor;
  L.lemma_div_mod value factor

private let product_divides (value:pos) (q1:pos{E.is_prime q1}) (q2:pos{E.is_prime q2 /\ q1 <> q2})
  : Lemma
      (requires q1 `E.divides` value /\ q2 `E.divides` value)
      (ensures (q1 * q2) `E.divides` value) =
  E.divides_mod value q1;
  E.divides_mod value q2;
  L.lemma_div_mod value q1;
  let quotient = value / q1 in
  assert (quotient * q1 == value);
  E.euclid_prime q2 quotient q1;
  assert (~(q2 `E.divides` q1));
  if q1 % q2 = 0 then E.mod_divides q1 q2;
  assert (quotient % q2 == 0);
  L.lemma_div_mod quotient q2;
  let cofactor = quotient / q2 in
  L.paren_mul_right cofactor q2 q1;
  assert (value == cofactor * (q1 * q2));
  Classical.exists_intro (fun (k:int) -> value = k * (q1 * q2)) cofactor

(* A product of certified factors greater than the square root of n excludes
   every candidate small prime divisor of n. *)
let one_factor_certificate (n:pos{n > 1}) (q:pos{E.is_prime q /\ q * q > n})
    (a:N.nat_mod n) (r s:int)
  : Lemma (requires factor_witness n q a r s) (ensures E.is_prime n) =
  primality_by_divisors n (fun p ->
    certified_factor_divides_prime_divisor_minus_one n p q a r s;
    edge_of_multiple (p - 1) q;
    L.lemma_mult_lt_sqr q q p)

let two_factor_certificate (n:pos{n > 1}) (q1:pos{E.is_prime q1})
    (q2:pos{E.is_prime q2 /\ q1 <> q2 /\ (q1 * q2) * (q1 * q2) > n})
    (a1 a2:N.nat_mod n) (r1 s1 r2 s2:int)
  : Lemma
      (requires factor_witness n q1 a1 r1 s1 /\ factor_witness n q2 a2 r2 s2)
      (ensures E.is_prime n) =
  primality_by_divisors n (fun p ->
    certified_factor_divides_prime_divisor_minus_one n p q1 a1 r1 s1;
    certified_factor_divides_prime_divisor_minus_one n p q2 a2 r2 s2;
    product_divides (p - 1) q1 q2;
    let combined = q1 * q2 in
    edge_of_multiple (p - 1) combined;
    L.lemma_mult_lt_sqr combined combined p)

let rec no_divisor_upto (n:pos{n > 1}) (bound:nat) : Tot bool (decreases bound) =
  if bound <= 1 then true
  else n % bound <> 0 && no_divisor_upto n (bound - 1)

private let rec no_divisor_upto_is_sound (n:pos{n > 1}) (bound:nat) (p:pos{1 < p /\ p <= bound})
  : Lemma
      (requires no_divisor_upto n bound)
      (ensures n % p <> 0)
      (decreases bound) =
  if p = bound then () else no_divisor_upto_is_sound n (bound - 1) p

let small_prime_certificate (n:pos{n > 1}) (bound:nat{(bound + 1) * (bound + 1) > n})
  : Lemma (requires no_divisor_upto n bound) (ensures E.is_prime n) =
  primality_by_divisors n (fun p ->
    if p > bound then
      (L.lemma_mult_le_left (bound + 1) (bound + 1) p;
       L.lemma_mult_le_right p (bound + 1) p);
    E.divides_mod n p;
    no_divisor_upto_is_sound n bound p)

let certificate_arithmetic (n:pos{n > 1}) (q:pos{q > 1}) (a:N.nat_mod n)
    (r s:int) : prop =
  (n - 1) % q == 0 /\ N.pow_mod_ #n a (n - 1) == 1 /\
  r * n + s * (N.pow_mod_ #n a ((n - 1) / q) - 1) == 1

let checked_witness (n:pos{n > 1}) (q:pos{q > 1}) (a:N.nat_mod n) (r s:int)
  : Lemma (requires certificate_arithmetic n q a r s) (ensures factor_witness n q a r s) =
  N.pow_mod_def #n a (n - 1);
  N.pow_mod_def #n a ((n - 1) / q)
