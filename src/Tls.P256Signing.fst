module Tls.P256Signing

module B = Lib.ByteSequence
module LS = Lib.Sequence
module P = Spec.P256
module I = Lib.IntTypes
module M = Lib.NatMod
module E = FStar.Math.Euclid
module Enc = Tls.P256PointEncoding
module Pri = Tls.P256Prime
module Group = Tls.P256Group

#set-options "--fuel 1 --ifuel 1 --split_queries always --z3rlimit 60"

(* ECDSA verification reconstructs the signing nonce in the scalar field. *)
private let verification_scalar_matches_nonce (m r key nonce:P.qelem)
  : Lemma
      (requires E.is_prime P.order /\ nonce <> 0 /\
        P.qmul (P.qinv nonce) (P.qadd m (P.qmul r key)) <> 0)
      (ensures (
        let s = P.qmul (P.qinv nonce) (P.qadd m (P.qmul r key)) in
        let u1 = P.qmul (P.qinv s) m in
        let u2 = P.qmul (P.qinv s) r in
        P.qadd u1 (P.qmul u2 key) == nonce)) =
  let e = P.qadd m (P.qmul r key) in
  let s = P.qmul (P.qinv nonce) e in
  let inverse_s = P.qinv s in
  let u1 = P.qmul inverse_s m in
  let u2 = P.qmul inverse_s r in
  M.lemma_mul_mod_comm #P.order (P.qinv nonce) e;
  M.lemma_div_mod_eq_mul_mod #P.order e nonce s;
  assert (P.qmul s nonce == e);
  M.lemma_div_mod_prime #P.order s;
  M.lemma_mul_mod_comm #P.order s inverse_s;
  assert (P.qmul inverse_s s == 1);
  M.lemma_mul_mod_assoc #P.order inverse_s r key;
  M.lemma_mod_distributivity_add_right #P.order inverse_s m (P.qmul r key);
  assert (P.qadd u1 (P.qmul u2 key) == P.qmul inverse_s e);
  M.lemma_mul_mod_assoc #P.order inverse_s s nonce;
  M.lemma_mul_mod_comm #P.order 1 nonce;
  M.lemma_mul_mod_one #P.order nonce

#set-options "--fuel 1 --ifuel 1 --split_queries always --z3rlimit 100"

private let same_finite_affine_point (p q:P.proj_point_c)
  : Lemma
      (requires P.is_on_curve (P.to_aff_point p) /\ P.to_aff_point p == P.to_aff_point q)
      (ensures not (P.is_point_at_inf q) /\
        (let x, _, z = p in
         let u, _, w = q in
         P.fmul x (P.finv z) % P.order == P.fmul u (P.finv w) % P.order)) =
  let affine = P.to_aff_point p in
  let x, y, z = p in
  let u, v, w = q in
  assert (affine == (P.fmul x (P.finv z), P.fmul y (P.finv z)));
  assert (P.to_aff_point q == (P.fmul u (P.finv w), P.fmul v (P.finv w)));
  assert (P.fmul x (P.finv z) == P.fmul u (P.finv w));
  assert_norm (not (P.is_on_curve P.aff_point_at_inf));
  if P.is_aff_point_at_inf affine then assert (affine == P.aff_point_at_inf);
  if P.is_point_at_inf q then Group.infinity_projects_to_identity q

private let signature_x (point:P.proj_point) : P.qelem =
  let x, _, z = point in
  P.fmul x (P.finv z) % P.order

private let verifier_accepts_nonce_point (m:P.qelem) (r s:P.qelem{r > 0 /\ s > 0})
    (public:B.lbytes 64) (rb sb:B.lbytes 32) (point nonce_point:P.proj_point_c)
  : Lemma
      (requires P.load_point public == Some point /\ B.nat_from_bytes_be rb == r /\ B.nat_from_bytes_be sb == s /\
        P.is_on_curve (P.to_aff_point nonce_point) /\ signature_x nonce_point == r /\
        P.to_aff_point_c (P.point_mul_double_g (P.qmul (P.qinv s) m) (P.qmul (P.qinv s) r) point) ==
          P.to_aff_point_c nonce_point)
      (ensures P.ecdsa_verify_msg_as_qelem m public rb sb) =
  let computed = P.point_mul_double_g (P.qmul (P.qinv s) m) (P.qmul (P.qinv s) r) point in
  same_finite_affine_point nonce_point computed;
  let _, _, _ = nonce_point in
  let _, _, _ = computed in
  assert (signature_x computed == r)

private let nonzero_scalar_is_positive (value:P.qelem)
  : Lemma (requires value <> 0) (ensures 0 < value) = ()

let signed_scalars_verify (m:P.qelem) (key nonce:B.lbytes 32) (public raw:B.lbytes 64)
  : Lemma
      (requires P.ecdsa_sign_msg_as_qelem m key nonce == Some raw /\ P.secret_to_public key == Some public)
      (ensures P.ecdsa_verify_msg_as_qelem m public (LS.sub raw 0 32) (LS.sub raw 32 32)) =
  let d = B.nat_from_bytes_be key in
  let k = B.nat_from_bytes_be nonce in
  assert (0 < d /\ d < P.order /\ 0 < k /\ k < P.order);
  let public_proj = P.point_mul_g d in
  let nonce_proj = P.point_mul_g k in
  let r = signature_x nonce_proj in
  let s = P.qmul (P.qinv k) (P.qadd m (P.qmul r d)) in
  assert (r <> 0 /\ s <> 0);
  nonzero_scalar_is_positive r;
  nonzero_scalar_is_positive s;
  assert (raw == LS.concat #I.uint8 #32 #32 (B.nat_to_bytes_be 32 r) (B.nat_to_bytes_be 32 s));
  assert (public == P.point_store public_proj);
  Pri.p256_order_is_prime ();
  verification_scalar_matches_nonce m r d k;
  Enc.encoded_scalars_round_trip r s;
  Group.valid_multiple_is_finite d;
  Group.valid_multiple_is_finite k;
  Enc.public_key_coordinate_round_trip public_proj;
  match P.load_point public with
  | None -> ()
  | Some point ->
      let u1 = P.qmul (P.qinv s) m in
      let u2 = P.qmul (P.qinv s) r in
      Group.order_annihilates_base_point ();
      Group.double_pow_matches_nonce u1 u2 d k point;
      verifier_accepts_nonce_point m r s public (LS.sub raw 0 32) (LS.sub raw 32 32) point nonce_proj

let agile_signature_verifies (algorithm:P.hash_alg_ecdsa)
    (length:I.size_nat{length >= P.min_input_length algorithm}) (message:B.lbytes length)
    (key nonce:B.lbytes 32) (public raw:B.lbytes 64)
  : Lemma
      (requires P.ecdsa_signature_agile algorithm length message key nonce == Some raw /\
        P.secret_to_public key == Some public)
      (ensures P.ecdsa_verification_agile algorithm length message public (LS.sub raw 0 32) (LS.sub raw 32 32)) =
  let hash = P.hash_ecdsa algorithm length message in
  let m = B.nat_from_bytes_be (LS.sub hash 0 32) % P.order in
  signed_scalars_verify m key nonce public raw
