module Tls.ChaChaRoundTrip

(* Functional correctness of opening a record sealed with the same inputs. *)
module S = FStar.Seq
module UInt = FStar.UInt
module U8 = FStar.UInt8
module I = Lib.IntTypes
module L = Lib.Sequence
module B = Lib.ByteSequence
module C = Spec.Chacha20
module A = Spec.Chacha20Poly1305
open FStar.Mul

#set-options "--fuel 1 --ifuel 1 --z3rlimit 240"

private let word_byte (word:I.uint32) (i:nat{i < 4}) : I.uint8 =
  L.index (B.uint_to_bytes_le word) i

private let xor_word_byte (x y:I.uint32) (i:nat{i < 4})
  : Lemma (word_byte (I.logxor x y) i == I.logxor (word_byte x i) (word_byte y i)) =
  I.logxor_spec x y;
  B.index_uint_to_bytes_le x;
  B.index_uint_to_bytes_le y;
  B.index_uint_to_bytes_le (I.logxor x y);
  Tls.ByteXor.project_word_xor (I.v x) (I.v y) i;
  I.logxor_spec (word_byte x i) (word_byte y i);
  I.v_injective (word_byte (I.logxor x y) i);
  I.v_injective (I.logxor (word_byte x i) (word_byte y i))

private let xor_block_byte (key:C.state) (plain:C.block) (i:nat{i < 64})
  : Lemma (S.index (C.xor_block key plain) i ==
      I.logxor (S.index plain i) (S.index (B.uints_to_bytes_le #I.U32 #I.SEC #16 key) i)) =
  let words = B.uints_from_bytes_le #I.U32 #I.SEC #16 plain in
  let encrypted = L.map2 (I.logxor #I.U32 #I.SEC) words key in
  let j = i / 4 in
  let k = i % 4 in
  let word = L.index words j in
  let mask = L.index key j in
  let chunk = L.sub plain (4 * j) 4 in
  B.index_uints_from_bytes_le #I.U32 #I.SEC #16 plain j;
  B.lemma_uint_from_to_bytes_le_preserves_value #I.U32 chunk;
  L.eq_elim (B.uint_to_bytes_le word) chunk;
  FStar.Math.Lemmas.lemma_div_mod i 4;
  S.lemma_index_slice plain (4 * j) (4 * j + 4) k;
  B.index_uints_to_bytes_le #I.U32 #I.SEC #16 encrypted i;
  B.index_uints_to_bytes_le #I.U32 #I.SEC #16 key i;
  assert (L.index encrypted j == I.logxor word mask);
  assert_norm (C.xor_block key plain == B.uints_to_bytes_le #I.U32 #I.SEC #16 encrypted);
  xor_word_byte word mask k

private let stream_byte (ctx:C.state) (i:nat{i <= 16640}) : I.uint8 =
  let mask = C.chacha20_core (i / 64) ctx in
  S.index (B.uints_to_bytes_le #I.U32 #I.SEC #16 mask) (i % 64)

#push-options "--split_queries always --z3rlimit 400"
private let update_byte (ctx:C.state) (msg:B.bytes{S.length msg <= 16640})
    (i:nat{i < S.length msg})
  : Lemma (S.index (C.chacha20_update ctx msg) i == I.logxor (S.index msg i) (stream_byte ctx i)) =
  let n = S.length msg in
  let j = i / 64 in
  let k = i % 64 in
  let full = n / 64 in
  let leftover = n % 64 in
  let whole = 64 * full in
  L.index_map_blocks 64 msg (C.chacha20_encrypt_block ctx) (C.chacha20_encrypt_last ctx) i;
  FStar.Math.Lemmas.lemma_div_mod i 64;
  FStar.Math.Lemmas.lemma_div_mod n 64;
  if i < whole then begin
    L.div_mul_lt 64 i full;
    let block = S.slice msg (64 * j) (64 * (j + 1)) in
    let mask = C.chacha20_core j ctx in
    S.lemma_index_slice msg (64 * j) (64 * (j + 1)) k;
    xor_block_byte mask block k
  end else begin
    L.mod_div_lt 64 i n;
    assert (j == full);
    let last = S.slice msg whole n in
    let mask = C.chacha20_core full ctx in
    let padded = L.update_sub (L.create 64 (I.u8 0)) 0 leftover last in
    S.lemma_index_slice msg whole n k;
    assert (L.sub padded 0 leftover == last);
    S.lemma_index_slice padded 0 leftover k;
    S.lemma_index_slice (C.xor_block mask padded) 0 leftover k;
    xor_block_byte mask padded k
  end
#pop-options

private let xor_byte_twice (x k:I.uint8)
  : Lemma (I.logxor (I.logxor x k) k == x) =
  I.logxor_spec x k;
  I.logxor_spec (I.logxor x k) k;
  UInt.logxor_inv #8 (I.v x) (I.v k);
  I.v_injective (I.logxor (I.logxor x k) k);
  I.v_injective x

private let stream_inverts (key:C.key) (nonce:C.nonce) (msg:B.bytes{S.length msg <= 16640})
  : Lemma (C.chacha20_encrypt_bytes key nonce 1 (C.chacha20_encrypt_bytes key nonce 1 msg) == msg) =
  let ctx = C.chacha20_init key nonce 1 in
  let cipher = C.chacha20_encrypt_bytes key nonce 1 msg in
  let reopened = C.chacha20_encrypt_bytes key nonce 1 cipher in
  let same_byte (i:nat) : Lemma (i < S.length msg ==> S.index reopened i == S.index msg i) =
    if i < S.length msg then begin
      update_byte ctx msg i;
      update_byte ctx cipher i;
      xor_byte_twice (S.index msg i) (stream_byte ctx i)
    end in
  FStar.Classical.forall_intro same_byte;
  S.lemma_eq_intro reopened msg

private let opens_hacl_seal (key:C.key) (nonce:C.nonce)
    (plain:B.bytes{S.length plain <= 16624}) (aad:B.lbytes 5)
  : Lemma
      (let sealed = A.aead_encrypt key nonce plain aad in
       let n = S.length plain in
       A.aead_decrypt key nonce (S.slice sealed 0 n) (S.slice sealed n (n + 16)) aad ==
         Some plain) =
  let cipher = C.chacha20_encrypt_bytes key nonce 1 plain in
  let tag = A.poly1305_do (L.sub #I.uint8 #64 (C.chacha20_encrypt_bytes key nonce 0 (L.create 64 (I.u8 0))) 0 32)
    cipher aad in
  let sealed = A.aead_encrypt key nonce plain aad in
  assert (sealed == S.append cipher tag);
  S.lemma_eq_intro (S.slice sealed 0 (S.length plain)) cipher;
  S.lemma_eq_intro (S.slice sealed (S.length plain) (S.length sealed)) tag;
  stream_inverts key nonce plain;
  assert (B.lbytes_eq #16 tag tag)

module T = Tls.Spec
module R = Lib.RawIntTypes

private let lift_unlift (x:S.seq I.uint8)
  : Lemma (T.lift (T.unlift x) == x) =
  let bytes = T.unlift x in
  let lifted = T.lift bytes in
  let same (i:nat) : Lemma (i < S.length x ==> S.index lifted i == S.index x i) =
    if i < S.length x then begin
      S.init_index_ (S.length x) (fun j -> R.u8_to_UInt8 (S.index x j)) i;
      S.init_index_ (S.length bytes) (fun j -> R.u8_from_UInt8 (S.index bytes j)) i;
      I.v_injective (S.index lifted i);
      I.v_injective (S.index x i)
    end in
  FStar.Classical.forall_intro same;
  S.lemma_eq_intro lifted x

private let unlift_lift (x:T.bytes)
  : Lemma (T.unlift (T.lift x) == x) =
  let lifted = T.lift x in
  let bytes = T.unlift lifted in
  let same (i:nat) : Lemma (i < S.length x ==> S.index bytes i == S.index x i) =
    if i < S.length x then begin
      S.init_index_ (S.length x) (fun j -> R.u8_from_UInt8 (S.index x j)) i;
      S.init_index_ (S.length lifted) (fun j -> R.u8_to_UInt8 (S.index lifted j)) i;
      U8.v_inj (S.index bytes i) (S.index x i)
    end in
  FStar.Classical.forall_intro same;
  S.lemma_eq_intro bytes x

#push-options "--split_queries always --z3rlimit 400"
let opens_own_seal
    (key:T.bytes{S.length key = 32}) (nonce:T.bytes{S.length nonce = 12})
    (aad:T.bytes{S.length aad = 5}) (plain:T.bytes{S.length plain <= 16624})
  : Lemma
      (let alg = T.ChaCha20Poly1305 in
       T.record_decrypt alg key nonce aad (T.record_encrypt alg key nonce aad plain) == Some plain) =
  let alg = T.ChaCha20Poly1305 in
  let sealed = T.record_encrypt alg key nonce aad plain in
  let native = A.aead_encrypt (T.lift key) (T.lift nonce) (T.lift plain) (T.lift aad) in
  reveal_opaque (`%T.record_encrypt) sealed;
  reveal_opaque (`%T.record_decrypt) (T.record_decrypt alg key nonce aad sealed);
  lift_unlift native;
  unlift_lift plain;
  Tls.ByteSequence.lift_slice sealed 0 (S.length plain);
  Tls.ByteSequence.lift_slice sealed (S.length plain) (S.length sealed);
  opens_hacl_seal (T.lift key) (T.lift nonce) (T.lift plain) (T.lift aad)
#pop-options
