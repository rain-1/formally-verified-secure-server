module Tls.Sequence

(* Numeric interpretation of the record layer's eight big-endian sequence bytes. *)
module S = FStar.Seq
module U8 = FStar.UInt8
module UInt = FStar.UInt
module Math = FStar.Math.Lemmas
module Spec = Tls.Spec
open FStar.Mul
open Tls.Crypto

#set-options "--fuel 1 --ifuel 1 --z3rlimit 200"

type record_sequence = bytes:S.seq U8.t{S.length bytes = 8}

let sequence_zero : record_sequence = S.create 8 0uy
let sequence_one : record_sequence = S.append (S.create 7 0uy) (S.create 1 1uy)
let sequence_limit : nat = pow2 48

private let suffix_bound (i:nat{i <= 8}) : pos = pow2 (8 * (8 - i))

private let rec suffix_value (s:record_sequence) (i:nat{i <= 8})
  : Tot (value:nat{value < suffix_bound i}) (decreases (8 - i)) =
  if i = 8 then 0
  else begin
    Math.pow2_plus (8 * (7 - i)) 8;
    let digit = U8.v (S.index s i) in
    let base = suffix_bound (i + 1) in
    let tail = suffix_value s (i + 1) in
    digit * base + tail
  end

let sequence_value (s:record_sequence) : value:nat{value < pow2 64} = suffix_value s 0

let sequence_in_range (s:record_sequence) : prop =
  S.index s 0 == 0uy /\ S.index s 1 == 0uy

private let full_suffix (s:record_sequence) (i:nat{i <= 8}) : prop =
  forall (j:nat). i <= j /\ j < 8 ==> S.index s j == 255uy

private let full_suffix_cons (s:record_sequence) (i:nat{i < 8})
  : Lemma (full_suffix s i <==> U8.v (S.index s i) == 255 /\ full_suffix s (i + 1)) =
  let forward () : Lemma (requires full_suffix s i)
    (ensures U8.v (S.index s i) == 255 /\ full_suffix s (i + 1)) =
    assert (S.index s i == 255uy);
    let tail (j:nat) : Lemma (i + 1 <= j /\ j < 8 ==> S.index s j == 255uy) = () in
    FStar.Classical.forall_intro tail in
  let backward () : Lemma (requires U8.v (S.index s i) == 255 /\ full_suffix s (i + 1))
    (ensures full_suffix s i) =
    U8.v_inj (S.index s i) 255uy;
    let byte (j:nat) : Lemma (i <= j /\ j < 8 ==> S.index s j == 255uy) =
      if j <> i then assert (i + 1 <= j \/ j < i) in
    FStar.Classical.forall_intro byte in
  FStar.Classical.move_requires forward ();
  FStar.Classical.move_requires backward ()

#push-options "--split_queries always --fuel 2 --z3rlimit 300"
private let rec increment_suffix (old next:record_sequence) (i:nat{i <= 8})
  : Lemma
    (requires incremented_prefix old next 8)
    (ensures
      (full_suffix old i ==> suffix_value old i + 1 == suffix_bound i /\ suffix_value next i == 0) /\
      (~ (full_suffix old i) ==> suffix_value next i == suffix_value old i + 1))
    (decreases (8 - i)) =
  if i = 8 then ()
  else begin
    increment_suffix old next (i + 1);
    Math.pow2_plus (8 * (7 - i)) 8;
    reveal_opaque (`%incremented_prefix) (incremented_prefix old next 8);
    let before = U8.v (S.index old i) in
    let after = U8.v (S.index next i) in
    let base = suffix_bound (i + 1) in
    assert_norm (pow2 8 == 256);
    assert (suffix_bound i == 256 * base);
    full_suffix_cons old i;
    assert (full_suffix old (i + 1) ==> S.index next i == U8.add_mod (S.index old i) 1uy);
    assert (~ (full_suffix old (i + 1)) ==> before == after);
    assert (full_suffix old (i + 1) ==> after == (before + 1) % 256);
    assert (full_suffix old (i + 1) /\ before == 255 ==> after == 0);
    assert (full_suffix old (i + 1) /\ before < 255 ==> after == before + 1);
    assert (suffix_value old i == before * base + suffix_value old (i + 1));
    assert (suffix_value next i == after * base + suffix_value next (i + 1));
    let inherited_carry () : Lemma
      (requires full_suffix old (i + 1))
      (ensures suffix_value old (i + 1) + 1 == base /\ suffix_value next (i + 1) == 0) = () in
    FStar.Classical.move_requires inherited_carry ();
    Math.distributivity_add_left 255 1 base;
    assert (full_suffix old (i + 1) /\ before == 255 ==>
      suffix_value old i + 1 == 256 * base /\ suffix_value next i == 0);
    Math.distributivity_add_left before 1 base;
    assert (full_suffix old (i + 1) /\ before < 255 ==>
      suffix_value next i == suffix_value old i + 1);
    assert (~ (full_suffix old (i + 1)) ==> suffix_value next i == suffix_value old i + 1)
  end
#pop-options

#push-options "--fuel 3 --split_queries always"
private let expose_suffix_digit (s:record_sequence) (i:nat{i < 8})
  : Lemma (suffix_value s i == U8.v (S.index s i) * suffix_bound (i + 1) + suffix_value s (i + 1)) =
  Math.pow2_plus (8 * (7 - i)) 8

let sequence_guard (s:record_sequence)
  : Lemma (sequence_in_range s <==> sequence_value s < sequence_limit) =
  expose_suffix_digit s 0;
  expose_suffix_digit s 1;
  assert_norm (suffix_bound 2 == sequence_limit);
  assert_norm (suffix_bound 1 == 256 * sequence_limit);
  let high = S.index s 0 in
  let low = S.index s 1 in
  if high = 0uy && low = 0uy then
    assert (sequence_value s == suffix_value s 2)
  else
    assert (sequence_value s >= sequence_limit)

private let rec zero_suffix_value (i:nat{i <= 8})
  : Lemma (ensures suffix_value sequence_zero i == 0) (decreases (8 - i)) =
  if i < 8 then begin
    expose_suffix_digit sequence_zero i;
    zero_suffix_value (i + 1)
  end

let sequence_starts_at_zero () : Lemma (sequence_value sequence_zero == 0) =
  zero_suffix_value 0

#pop-options

let advance_sequence (old next:record_sequence)
  : Lemma (requires sequence_in_range old /\ incremented_prefix old next 8)
          (ensures sequence_value next == sequence_value old + 1 /\ sequence_value next <= sequence_limit) =
  sequence_guard old;
  assert (~ (full_suffix old 0));
  increment_suffix old next 0

let record_nonce_injective (iv:Spec.bytes{S.length iv = 12}) (left right:record_sequence)
  : Lemma (requires Spec.record_nonce iv left == Spec.record_nonce iv right)
          (ensures left == right) =
  let same_byte (i:nat) : Lemma (i < 8 ==> S.index left i == S.index right i) =
    if i < 8 then begin
      let j = i + 4 in
      S.init_index_ 12 (fun k -> U8.uint_to_t (Spec.nonce_byte iv left k)) j;
      S.init_index_ 12 (fun k -> U8.uint_to_t (Spec.nonce_byte iv right k)) j;
      let iv_byte = U8.v (S.index iv j) in
      let a = U8.v (S.index left i) in
      let b = U8.v (S.index right i) in
      assert (UInt.logxor #8 iv_byte a == UInt.logxor #8 iv_byte b);
      UInt.logxor_commutative #8 iv_byte a;
      UInt.logxor_commutative #8 iv_byte b;
      UInt.logxor_inv #8 a iv_byte;
      UInt.logxor_inv #8 b iv_byte;
      U8.v_inj (S.index left i) (S.index right i)
    end in
  FStar.Classical.forall_intro same_byte;
  S.lemma_eq_intro left right

let write_sequence_limit (suite:U8.t) : nat = if suite = 1uy then pow2 24 else sequence_limit

#push-options "--split_queries always"
let write_sequence_guard (suite:U8.t) (s:record_sequence)
  : Lemma (write_sequence_in_range suite s <==> sequence_value s < write_sequence_limit suite) =
  sequence_guard s;
  if suite = 1uy then begin
    expose_suffix_digit s 0;
    expose_suffix_digit s 1;
    expose_suffix_digit s 2;
    expose_suffix_digit s 3;
    expose_suffix_digit s 4;
    assert_norm (suffix_bound 1 == 72057594037927936 /\ suffix_bound 2 == 281474976710656 /\
      suffix_bound 3 == 1099511627776 /\ suffix_bound 4 == 4294967296 /\
      suffix_bound 5 == 16777216 /\ write_sequence_limit 1uy == 16777216)
  end

let write_sequence_starts_at_zero (suite:U8.t)
  : Lemma (write_sequence_in_range suite sequence_zero /\ 0 < write_sequence_limit suite) =
  sequence_starts_at_zero ();
  write_sequence_guard suite sequence_zero;
  assert_norm (write_sequence_limit 1uy == 16777216 /\ write_sequence_limit 3uy == 281474976710656)
#pop-options

let advance_write_sequence (suite:U8.t) (old next:record_sequence)
  : Lemma (requires write_sequence_in_range suite old /\ incremented_prefix old next 8)
          (ensures sequence_value next == sequence_value old + 1 /\
            sequence_value next <= write_sequence_limit suite) =
  advance_sequence old next;
  write_sequence_guard suite old
