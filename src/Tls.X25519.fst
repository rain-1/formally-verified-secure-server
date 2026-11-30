module Tls.X25519

module C = Spec.Curve25519
module BS = Lib.ByteSequence
module L = Lib.Sequence
module S = FStar.Seq
module LI = Lib.IntTypes
module Spec = Tls.Spec
open FStar.Mul

#set-options "--fuel 2 --ifuel 1 --z3rlimit 300 --split_queries always"

type scalar_bytes = b:Spec.bytes{S.length b == 32}

private let affine_u (p:C.proj_point) : C.elem =
  let x, z = p in C.fmul x (C.finv z)

private let encoded_x_coordinate (p:C.proj_point)
  : Lemma (C.decodePoint (C.encodePoint p) == affine_u p) =
  let u = affine_u p in
  let bytes = C.encodePoint p in
  assert_norm (C.prime < pow2 255 /\ pow2 255 < pow2 256);
  assert (bytes == BS.nat_to_bytes_le 32 u);
  BS.lemma_nat_to_from_bytes_le_preserves_value bytes 32 u;
  FStar.Math.Lemmas.small_mod u (pow2 255);
  FStar.Math.Lemmas.small_mod u C.prime

noextract let scalar_mult_u (u:C.elem) (s:C.scalar) : C.elem =
  affine_u (C.montgomery_ladder u s)

private let basepoint_u : C.elem = C.decodePoint (L.map LI.secret C.basepoint_lseq)

private let shared_over_public_key (local remote:scalar_bytes)
  : Lemma
      (Spec.x25519_shared local (Spec.x25519_public remote) ==
        Spec.unlift (C.encodePoint (C.montgomery_ladder (scalar_mult_u basepoint_u (Spec.lift remote)) (Spec.lift local)))) =
  let public = Spec.x25519_public remote in
  let shared = Spec.x25519_shared local public in
  reveal_opaque (`%Spec.x25519_public) public;
  reveal_opaque (`%Spec.x25519_shared) shared;
  let ladder = C.montgomery_ladder basepoint_u (Spec.lift remote) in
  assert (public == Spec.unlift (C.encodePoint ladder));
  Tls.Credentials.lift_unlift (C.encodePoint ladder);
  encoded_x_coordinate ladder

private let rec zeros (n:nat) : Tot (l:list LI.byte_t{List.Tot.length l == n}) (decreases n) =
  if n = 0 then [] else 0uy :: zeros (n - 1)

private let rec zeros_index (n:nat) (i:nat{i < n})
  : Lemma (ensures List.Tot.index (zeros n) i == 0uy) (decreases n) =
  if i > 0 then zeros_index (n - 1) (i - 1)

private let basepoint_decodes_to_nine () : Lemma (basepoint_u == 9) =
  let encoded = BS.nat_to_bytes_le #LI.SEC 32 9 in
  let original = C.basepoint_lseq in
  let lifted = L.map LI.secret original in
  assert_norm (C.basepoint_list == 9uy :: zeros 31);
  let same_byte (i:nat{i < 32}) : Lemma (S.index lifted i == S.index encoded i) =
    L.of_list_index C.basepoint_list i;
    BS.index_nat_to_intseq_le #LI.U8 #LI.SEC 32 9 i;
    let input_byte = L.index original i in
    let left = L.index lifted i in
    assert (left == LI.secret input_byte);
    assert (input_byte == List.Tot.index C.basepoint_list i);
    let right = S.index encoded i in
    assert (LI.v left == LI.v (List.Tot.index C.basepoint_list i));
    assert (LI.v right == 9 / pow2 (8 * i) % pow2 8);
    if i = 0 then begin
      assert (List.Tot.index C.basepoint_list i == 9uy);
      assert_norm (9 / pow2 0 % pow2 8 == 9)
    end else begin
      zeros_index 31 (i - 1);
      assert (List.Tot.index C.basepoint_list i == 0uy);
      let exponent = 8 * i in
      FStar.Math.Lemmas.pow2_lt_compat exponent 4;
      assert_norm (pow2 4 == 16);
      assert (9 < pow2 exponent);
      FStar.Math.Lemmas.small_div 9 (pow2 exponent)
    end;
    LI.v_injective left in
  FStar.Classical.forall_intro same_byte;
  S.lemma_eq_intro lifted encoded;
  BS.lemma_nat_to_from_bytes_le_preserves_value encoded 32 9;
  assert_norm ((9 % pow2 255) % C.prime == 9)

(* The remaining agreement obligation concerns only the nested ladder coordinates. *)
let agreement_is_coordinate_equality (local remote:scalar_bytes)
  : Lemma
      (Spec.x25519_shared local (Spec.x25519_public remote) ==
        Spec.x25519_shared remote (Spec.x25519_public local) <==>
       scalar_mult_u (scalar_mult_u 9 (Spec.lift remote)) (Spec.lift local) ==
        scalar_mult_u (scalar_mult_u 9 (Spec.lift local)) (Spec.lift remote)) =
  basepoint_decodes_to_nine ();
  shared_over_public_key local remote;
  shared_over_public_key remote local;
  let left = C.montgomery_ladder (scalar_mult_u 9 (Spec.lift remote)) (Spec.lift local) in
  let right = C.montgomery_ladder (scalar_mult_u 9 (Spec.lift local)) (Spec.lift remote) in
  Tls.Credentials.lift_unlift (C.encodePoint left);
  Tls.Credentials.lift_unlift (C.encodePoint right);
  encoded_x_coordinate left;
  encoded_x_coordinate right;
  assert_norm (C.prime < pow2 256);
  assert (C.encodePoint left == BS.nat_to_bytes_le 32 (affine_u left));
  assert (C.encodePoint right == BS.nat_to_bytes_le 32 (affine_u right))

module Ladder = Tls.X25519Ladder
module Arithmetic = Tls.X25519Arithmetic
module NL = Lib.NatMod
module Math = FStar.Math.Lemmas

private let double_on_axis (x z:C.elem)
  : Lemma (requires x == 0 \/ z == 0)
          (ensures snd (C.double (x, z)) == 0) =
  Arithmetic.double_coordinates x z;
  NL.lemma_mul_mod_comm #C.prime x z;
  Arithmetic.times_zero x;
  Arithmetic.times_zero z;
  assert_norm (C.fmul 4 0 == 0);
  Arithmetic.times_zero (C.fadd (C.fadd (Arithmetic.square x) (C.fmul 486662 (C.fmul x z))) (Arithmetic.square z))

#push-options "--using_facts_from '* -Spec.Curve25519.add_and_double -Spec.Curve25519.double -Lib.NatMod.pow_mod'"
private let rec zero_input_has_zero_denominators (k:C.scalar) (n:pos{n <= 255})
  : Lemma
      (ensures
        (let left, right = Ladder.ladder_prefix 0 k n in
         snd left == 0 /\ snd right == 0))
      (decreases n) =
  let left, right = Ladder.ladder_prefix 0 k (n - 1) in
  let x, z = left in
  let y, w = right in
  Ladder.prefix_uses_doubling_and_differential_addition 0 k (n - 1);
  Arithmetic.differential_add_coordinates 0 x z y w;
  assert_norm (C.fmul 4 0 == 0);
  Arithmetic.times_zero (Arithmetic.square (C.fsub (C.fmul x w) (C.fmul z y)));
  if n > 1 then zero_input_has_zero_denominators k (n - 1);
  assert ((x == 0 \/ z == 0) /\ (y == 0 \/ w == 0));
  double_on_axis x z;
  double_on_axis y w
#pop-options

let zero_input_has_zero_coordinate (k:C.scalar) : Lemma (scalar_mult_u 0 k == 0) =
  zero_input_has_zero_denominators k 255;
  Ladder.ladder_follows_scalar_bits 0 k;
  let x, z = C.montgomery_ladder 0 k in
  assert_norm (1 < C.prime /\ 0 < C.prime - 2);
  NL.lemma_pow_mod #C.prime 0 (C.prime - 2);
  NL.lemma_pow_zero (C.prime - 2);
  assert (C.finv z == 0);
  Math.small_mod 0 C.prime;
  NL.lemma_mul_mod_comm #C.prime x 0;
  Arithmetic.times_zero x
