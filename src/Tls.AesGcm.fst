module Tls.AesGcm

(* The pinned x86-64 Vale GCM wrappers specify the two little-endian
   operations below. TLS supplies a 96-bit nonce, a five-byte record header
   as additional data, and a combined ciphertext and 16-byte tag. *)
open Vale.AES.AES_s
open Vale.AES.GCTR_s
open Vale.AES.GCM_s
open Vale.Def.Types_s
open Vale.Def.Words_s
open Vale.Def.Words.Seq_s
module S = FStar.Seq
module U8 = FStar.UInt8

open Tls.AesCounter

#push-options "--z3rlimit 40"
noextract let encrypt_lengths (k:aes_key AES_128) (iv:supported_iv_LE)
    (plain:gcm_plain_LE) (aad:gcm_auth_LE)
    : Lemma (let c, tag = gcm_encrypt_LE AES_128 k iv plain aad in
             S.length c = S.length plain /\ S.length tag = 16) =
  gcm_encrypt_LE_reveal ();
  let key_words = seq_nat8_to_seq_nat32_LE k in
  let hash_key = aes_encrypt_LE AES_128 key_words (Mkfour 0 0 0 0) in
  let initial_counter = compute_iv_BE hash_key iv in
  counter_bytes_length (inc32 initial_counter 1) plain AES_128 key_words;
  let _, tag = gcm_encrypt_LE AES_128 k iv plain aad in
  assert (S.length tag = 16)

noextract let decrypt_length (k:aes_key AES_128) (iv:supported_iv_LE)
    (cipher:gcm_plain_LE) (aad:gcm_auth_LE) (tag:S.seq nat8)
    : Lemma (let p, _ = gcm_decrypt_LE AES_128 k iv cipher aad tag in
             S.length p = S.length cipher) =
  gcm_decrypt_LE_reveal ();
  let key_words = seq_nat8_to_seq_nat32_LE k in
  let hash_key = aes_encrypt_LE AES_128 key_words (Mkfour 0 0 0 0) in
  let initial_counter = compute_iv_BE hash_key iv in
  counter_bytes_length (inc32 initial_counter 1) cipher AES_128 key_words
#pop-options

let encrypt k iv aad plain =
  let k = seq_uint8_to_seq_nat8 k in
  let iv = seq_uint8_to_seq_nat8 iv in
  let aad = seq_uint8_to_seq_nat8 aad in
  let plain = seq_uint8_to_seq_nat8 plain in
  let cipher, tag = gcm_encrypt_LE AES_128 k iv plain aad in
  encrypt_lengths k iv plain aad;
  S.append (seq_nat8_to_seq_uint8 cipher) (seq_nat8_to_seq_uint8 tag)

let decrypt k iv aad c =
  let k = seq_uint8_to_seq_nat8 k in
  let iv = seq_uint8_to_seq_nat8 iv in
  let aad = seq_uint8_to_seq_nat8 aad in
  let pos = S.length c - 16 in
  let cipher = seq_uint8_to_seq_nat8 (S.slice c 0 pos) in
  let tag = seq_uint8_to_seq_nat8 (S.slice c pos (S.length c)) in
  let plain, authenticated = gcm_decrypt_LE AES_128 k iv cipher aad tag in
  decrypt_length k iv cipher aad tag;
  if authenticated then Some (seq_nat8_to_seq_uint8 plain) else None

private let decode_native_bytes (b:S.seq nat8)
  : Lemma (seq_uint8_to_seq_nat8 (seq_nat8_to_seq_uint8 b) == b) =
  let out = seq_nat8_to_seq_uint8 b in
  let same (i:nat) : Lemma
    (i < S.length b ==> S.index (seq_uint8_to_seq_nat8 out) i == S.index b i) =
    if i < S.length b then begin
      S.init_index_ (S.length b) (fun j -> U8.uint_to_t (S.index b j)) i;
      S.init_index_ (S.length out) (fun j -> U8.v (S.index out j)) i
    end in
  FStar.Classical.forall_intro same;
  S.lemma_eq_intro (seq_uint8_to_seq_nat8 out) b

private let encode_native_bytes (b:bytes)
  : Lemma (seq_nat8_to_seq_uint8 (seq_uint8_to_seq_nat8 b) == b) =
  let native = seq_uint8_to_seq_nat8 b in
  let same (i:nat) : Lemma
    (i < S.length b ==> S.index (seq_nat8_to_seq_uint8 native) i == S.index b i) =
    if i < S.length b then begin
      S.init_index_ (S.length b) (fun j -> U8.v (S.index b j)) i;
      S.init_index_ (S.length native) (fun j -> U8.uint_to_t (S.index native j)) i;
      U8.v_inj (S.index (seq_nat8_to_seq_uint8 native) i) (S.index b i)
    end in
  FStar.Classical.forall_intro same;
  S.lemma_eq_intro (seq_nat8_to_seq_uint8 native) b

private let opens_gcm_seal (k:aes_key AES_128) (iv:supported_iv_LE)
    (plain:gcm_plain_LE) (aad:gcm_auth_LE)
  : Lemma (let cipher, tag = gcm_encrypt_LE AES_128 k iv plain aad in
           encrypt_lengths k iv plain aad;
           gcm_decrypt_LE AES_128 k iv cipher aad tag == (plain, true)) =
  encrypt_lengths k iv plain aad;
  gcm_encrypt_LE_reveal ();
  gcm_decrypt_LE_reveal ();
  let words = seq_nat8_to_seq_nat32_LE k in
  let hash_key = aes_encrypt_LE AES_128 words (Mkfour 0 0 0 0) in
  let counter = inc32 (compute_iv_BE hash_key iv) 1 in
  counter_mode_inverts counter AES_128 words plain

#push-options "--split_queries always --z3rlimit 300"
let opens_own_seal k iv aad plain =
  let native_key = seq_uint8_to_seq_nat8 k in
  let native_iv = seq_uint8_to_seq_nat8 iv in
  let native_aad = seq_uint8_to_seq_nat8 aad in
  let native_plain = seq_uint8_to_seq_nat8 plain in
  let cipher, tag = gcm_encrypt_LE AES_128 native_key native_iv native_plain native_aad in
  let encoded_cipher = seq_nat8_to_seq_uint8 cipher in
  let encoded_tag = seq_nat8_to_seq_uint8 tag in
  let sealed = encrypt k iv aad plain in
  encrypt_lengths native_key native_iv native_plain native_aad;
  assert (sealed == S.append encoded_cipher encoded_tag);
  S.lemma_eq_intro (S.slice sealed 0 (S.length plain)) encoded_cipher;
  S.lemma_eq_intro (S.slice sealed (S.length plain) (S.length sealed)) encoded_tag;
  decode_native_bytes cipher;
  decode_native_bytes tag;
  opens_gcm_seal native_key native_iv native_plain native_aad;
  assert (gcm_decrypt_LE AES_128 native_key native_iv
    (seq_uint8_to_seq_nat8 (S.slice sealed 0 (S.length sealed - 16))) native_aad
    (seq_uint8_to_seq_nat8 (S.slice sealed (S.length sealed - 16) (S.length sealed))) ==
    (native_plain, true));
  assert (decrypt k iv aad sealed == Some (seq_nat8_to_seq_uint8 native_plain));
  encode_native_bytes plain
#pop-options
