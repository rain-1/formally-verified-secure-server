module Tls.X25519Ladder

module C = Spec.Curve25519
module Loops = Lib.LoopCombinators
module LI = Lib.IntTypes
module RI = Lib.RawIntTypes
module Scalar = Tls.X25519Scalar
module Arithmetic = Tls.X25519Arithmetic
module U = FStar.UInt
open FStar.Mul
open Lib.IntTypes

#set-options "--fuel 2 --ifuel 1 --z3rlimit 350 --split_queries always"

type point_pair = C.proj_point & C.proj_point
type swapped_pair = C.proj_point & C.proj_point & LI.uint64

private let swap_if (swap:bool) (pair:point_pair) : point_pair =
  if swap then (snd pair, fst pair) else pair

private let swaps_compose (left right:bool) (pair:point_pair)
  : Lemma (swap_if (left <> right) pair == swap_if right (swap_if left pair)) =
  let _, _ = pair in ()

private let next_pair (q:C.proj_point) (bit:bool) (pair:point_pair) : point_pair =
  let left, right = swap_if bit pair in
  swap_if bit (C.add_and_double q left right)

noextract let rec ladder_prefix (u:C.elem) (k:C.scalar) (n:nat{n <= 255})
  : Tot point_pair (decreases n) =
  let q = (u, C.one) in
  if n = 0 then ((C.one, C.zero), q)
  else next_pair q (Scalar.scalar_bit k (255 - n)) (ladder_prefix u k (n - 1))

private let unswapped (acc:swapped_pair) : point_pair =
  let left, right, swap = acc in
  C.cswap2 swap left right

private let xor_bits (a b:LI.uint64)
  : Lemma (requires LI.v a <= 1 /\ LI.v b <= 1)
          (ensures LI.v (LI.logxor a b) == (if LI.v a = LI.v b then 0 else 1)) =
  LI.logxor_spec a b;
  if LI.v a = LI.v b then U.logxor_self #64 (LI.v a)
  else if LI.v a = 0 then begin
    U.logxor_commutative #64 (LI.v a) (LI.v b);
    U.logxor_lemma_1 #64 (LI.v b)
  end else U.logxor_lemma_1 #64 (LI.v a)

private let swap_rule (bit:LI.uint64) (left right:C.proj_point)
  : Lemma (C.cswap2 bit left right == (if LI.v bit = 1 then (right, left) else (left, right))) =
  let v = RI.uint_to_nat bit in
  assert (v == LI.v bit)

private let vendor_step_parts (k:C.scalar) (q:C.proj_point) (i:nat{i < 251})
    (left right:C.proj_point) (previous:LI.uint64)
  : Lemma
      (C.ladder_step k q i (left, right, previous) ==
        (let bit = C.ith_bit k (253 - i) in
         let x, z = C.cswap2 (previous ^. bit) left right in
         let a, b = C.add_and_double q x z in
         (a, b, bit))) =
  ()

(* These steps only rearrange points. Their arithmetic stays abstract during SMT checking. *)
#push-options "--fuel 1 --z3rlimit 100 --using_facts_from '* -Spec.Curve25519.add_and_double -Spec.Curve25519.double -Spec.Curve25519.fadd -Spec.Curve25519.fsub -Spec.Curve25519.fmul -Spec.Curve25519.ith_bit -Lib.NatMod -FStar.UInt.logxor'"
private let normalize_step (u:C.elem) (k:C.scalar) (i:nat{i < 251}) (acc:swapped_pair)
  : Lemma
      (requires (let _, _, swap = acc in LI.v swap <= 1))
      (ensures (let q = (u, C.one) in
        let updated = C.ladder_step k q i acc in
        let _, _, swap = updated in
        LI.v swap <= 1 /\
        unswapped updated == next_pair q (Scalar.scalar_bit k (253 - i)) (unswapped acc))) =
  let q = (u, C.one) in
  let left, right, previous = acc in
  let next = C.ith_bit k (253 - i) in
  let word = LI.logxor previous next in
  let prev_bit = LI.v previous = 1 in
  let next_bit = LI.v next = 1 in
  Scalar.vendor_bit_value k (253 - i);
  xor_bits previous next;
  assert ((LI.v word = 1) == (prev_bit <> next_bit));
  swap_rule previous left right;
  swap_rule word left right;
  swaps_compose prev_bit next_bit (left, right);
  let x, z = C.cswap2 word left right in
  assert ((x, z) == swap_if next_bit (unswapped acc));
  let a, b = C.add_and_double q x z in
  swap_rule next a b;
  vendor_step_parts k q i left right previous;
  assert (acc == (left, right, previous));
  assert (C.ladder_step k q i acc == (a, b, next));
  assert (unswapped (a, b, next) == swap_if next_bit (a, b));
  assert (Scalar.scalar_bit k (253 - i) == next_bit)
#pop-options

private let starting_pair (u:C.elem) : swapped_pair =
  let q = (u, C.one) in
  let left, right = C.add_and_double q q (C.one, C.zero) in
  (left, right, LI.u64 1)

#push-options "--using_facts_from '* -Spec.Curve25519.add_and_double -Spec.Curve25519.double -Spec.Curve25519.fadd -Spec.Curve25519.fsub -Spec.Curve25519.fmul -Spec.Curve25519.ith_bit -Lib.NatMod -FStar.UInt.logxor'"
private let rec normalize_prefix (u:C.elem) (k:C.scalar) (i:nat{i <= 251})
  : Lemma
      (ensures (let acc = Loops.repeati i (C.ladder_step k (u, C.one)) (starting_pair u) in
                let _, _, bit = acc in
                LI.v bit <= 1 /\ unswapped acc == ladder_prefix u k (i + 1)))
      (decreases i) =
  let step = C.ladder_step k (u, C.one) in
  let start = starting_pair u in
  if i = 0 then begin
    let left, right, bit = start in
    swap_rule bit left right;
    Loops.eq_repeati0 251 step start
  end else begin
    normalize_prefix u k (i - 1);
    Loops.unfold_repeati 251 step start (i - 1);
    normalize_step u k (i - 1) (Loops.repeati (i - 1) step start)
  end

#pop-options

#push-options "--using_facts_from '* -Lib.NatMod -Spec.Curve25519.fadd -Spec.Curve25519.fsub -Spec.Curve25519.fmul'"
private let doubling_component (q left right:C.proj_point)
  : Lemma (fst (C.add_and_double q left right) == C.double left) =
  ()
#pop-options

private let trailing_zero_step (u:C.elem) (k:C.scalar) (n:nat{252 <= n /\ n < 255})
  : Lemma (fst (ladder_prefix u k (n + 1)) == C.double (fst (ladder_prefix u k n))) =
  let left, right = ladder_prefix u k n in
  doubling_component (u, C.one) left right

let ladder_follows_scalar_bits (u:C.elem) (k:C.scalar)
  : Lemma (C.montgomery_ladder u k == fst (ladder_prefix u k 255)) =
  normalize_prefix u k 251;
  trailing_zero_step u k 252;
  trailing_zero_step u k 253;
  trailing_zero_step u k 254

let prefix_uses_doubling_and_differential_addition (u:C.elem) (k:C.scalar) (n:nat{n < 255})
  : Lemma
      (let q = (u, C.one) in
       let left, right = ladder_prefix u k n in
       let added = snd (C.add_and_double q left right) in
       let set = Scalar.clamped_scalar k / pow2 (254 - n) % 2 = 1 in
       ladder_prefix u k (n + 1) ==
         (if set then (added, C.double right) else (C.double left, added))) =
  let q = (u, C.one) in
  let left, right = ladder_prefix u k n in
  Scalar.clamped_scalar_bit k (254 - n);
  if Scalar.scalar_bit k (254 - n) then begin
    doubling_component q right left;
    Arithmetic.differential_add_symmetric u left right
  end else doubling_component q left right
