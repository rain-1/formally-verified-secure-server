module Tls.AesCounter

open FStar.Mul
open Vale.Def.Words_s
open Vale.Def.Words.Four_s
open Vale.Def.Words.Seq_s
open Vale.Def.Types_s
open Vale.AES.AES_s
open Vale.AES.GCTR_s
module S = FStar.Seq
module UInt = FStar.UInt

#set-options "--fuel 1 --ifuel 1 --z3rlimit 250 --split_queries always"

private let word_byte (w:nat32) (i:nat2) : nat8 =
  w / pow2 (8 * i) % 256

private let word_bytes (w:nat32) (i:nat2)
  : Lemma (four_select (nat_to_four 8 w) i == word_byte w i) =
  reveal_opaque (`%nat_to_four) (nat_to_four 8 w);
  if i = 0 then assert_norm (pow2 (8 * 0) == 1)
  else if i = 1 then assert_norm (pow2 (8 * 1) == 256)
  else if i = 2 then assert_norm (pow2 (8 * 2) == 65536)
  else assert_norm (pow2 (8 * 3) == 16777216)

private let word_decode_byte (b:four nat8) (i:nat2)
  : Lemma (word_byte (four_to_nat 8 b) i == four_select b i) =
  reveal_opaque (`%four_to_nat) (four_to_nat 8 b);
  let Mkfour a0 a1 a2 a3 = b in
  let n = a0 + 256 * a1 + 65536 * a2 + 16777216 * a3 in
  assert_norm (pow2 (4 * 8) == 4294967296);
  assert (four_to_nat 8 b == n);
  if i = 0 then assert_norm (pow2 (8 * 0) == 1)
  else if i = 1 then assert_norm (pow2 (8 * 1) == 256)
  else if i = 2 then assert_norm (pow2 (8 * 2) == 65536)
  else assert_norm (pow2 (8 * 3) == 16777216)

private let flat_index (#a:Type) (blocks:S.seq (four a)) (i:nat{i < S.length blocks * 4})
  : Lemma (S.index (seq_four_to_seq_LE blocks) i == four_select (S.index blocks (i / 4)) (i % 4)) =
  reveal_opaque (`%seq_four_to_seq_LE) (seq_four_to_seq_LE blocks);
  S.init_index_ (S.length blocks * 4)
    (fun j -> four_select (S.index blocks (j / 4)) (j % 4)) i

private let group_index (#a:Type) (s:S.seq a{S.length s % 4 == 0})
    (j:nat{j < S.length s / 4})
  : Lemma (S.index (seq_to_seq_four_LE s) j == seq_to_four_LE (S.slice s (4 * j) (4 * j + 4))) =
  reveal_opaque (`%seq_to_seq_four_LE) (seq_to_seq_four_LE s);
  S.init_index_ (S.length s / 4)
    (fun j -> Mkfour (S.index s (j * 4)) (S.index s (j * 4 + 1))
      (S.index s (j * 4 + 2)) (S.index s (j * 4 + 3))) j;
  S.lemma_index_slice s (4 * j) (4 * j + 4) 0;
  S.lemma_index_slice s (4 * j) (4 * j + 4) 1;
  S.lemma_index_slice s (4 * j) (4 * j + 4) 2;
  S.lemma_index_slice s (4 * j) (4 * j + 4) 3

private let word_seq_byte (words:S.seq nat32) (i:nat{i < S.length words * 4})
  : Lemma (S.index (seq_nat32_to_seq_nat8_LE words) i == word_byte (S.index words (i / 4)) (i % 4)) =
  let native = Vale.Lib.Seqs_s.seq_map (nat_to_four 8) words in
  flat_index native i;
  S.init_index_ (S.length words) (fun j -> nat_to_four 8 (S.index words j)) (i / 4);
  word_bytes (S.index words (i / 4)) (i % 4)

private let byte_seq_word (bytes:S.seq nat8{S.length bytes % 4 == 0}) (j:nat{j < S.length bytes / 4})
  : Lemma (S.index (seq_nat8_to_seq_nat32_LE bytes) j ==
    four_to_nat 8 (seq_to_four_LE (S.slice bytes (4 * j) (4 * j + 4)))) =
  let grouped = seq_to_seq_four_LE bytes in
  group_index bytes j;
  S.init_index_ (S.length grouped) (fun k -> four_to_nat 8 (S.index grouped k)) j

private let select_from_four (#a:Type) (s:S.seq a{S.length s == 4}) (i:nat2)
  : Lemma (four_select (seq_to_four_LE s) i == S.index s i) =
  if i = 0 then () else if i = 1 then () else if i = 2 then () else ()

private let quad_byte (q:quad32) (i:nat{i < 16}) : nat8 =
  word_byte (four_select q (i / 4)) (i % 4)

private let quad_encoded_byte (q:quad32) (i:nat{i < 16})
  : Lemma (S.index (le_quad32_to_bytes q) i == quad_byte q i) =
  let words = four_to_seq_LE q in
  reveal_opaque (`%le_quad32_to_bytes) (le_quad32_to_bytes q);
  word_seq_byte words i;
  let j = i / 4 in
  assert (j < 4);
  if j = 0 then () else if j = 1 then () else if j = 2 then () else ()

private let quad_seq_byte (quads:S.seq quad32) (i:nat{i < 16 * S.length quads})
  : Lemma (S.index (le_seq_quad32_to_bytes quads) i ==
     quad_byte (S.index quads (i / 16)) (i % 16)) =
  let words = seq_four_to_seq_LE quads in
  le_seq_quad32_to_bytes_reveal ();
  word_seq_byte words i;
  flat_index quads (i / 4);
  assert ((i / 4) / 4 == i / 16);
  assert ((i / 4) % 4 == (i % 16) / 4);
  assert (i % 4 == (i % 16) % 4)

private let decoded_quad_byte (block:S.seq nat8{S.length block == 16}) (i:nat{i < 16})
  : Lemma (quad_byte (le_bytes_to_quad32 block) i == S.index block i) =
  let words = seq_nat8_to_seq_nat32_LE block in
  let j = i / 4 in
  let k = i % 4 in
  let bytes = S.slice block (4*j) (4*j+4) in
  le_bytes_to_quad32_reveal ();
  select_from_four words j;
  byte_seq_word block j;
  word_decode_byte (seq_to_four_LE bytes) k;
  select_from_four bytes k;
  FStar.Math.Lemmas.lemma_div_mod i 4;
  S.lemma_index_slice block (4*j) (4*j+4) k

private let decoded_quad_seq_byte (bytes:S.seq nat8{S.length bytes % 16 == 0})
    (i:nat{i < S.length bytes})
  : Lemma (let decoded = le_bytes_to_seq_quad32 bytes in
           S.length decoded == S.length bytes / 16 /\
           quad_byte (S.index decoded (i / 16)) (i % 16) == S.index bytes i) =
  reveal_opaque (`%le_bytes_to_seq_quad32) le_bytes_to_seq_quad32;
  let words = seq_nat8_to_seq_nat32_LE bytes in
  let j = i / 16 in
  let w = (i / 4) % 4 in
  let k = i % 4 in
  let a = 4 * (i / 4) in
  let chunk = S.slice bytes a (a + 4) in
  assert (i / 4 == 4 * j + w);
  group_index words j;
  select_from_four (S.slice words (4*j) (4*j+4)) w;
  S.lemma_index_slice words (4*j) (4*j+4) w;
  byte_seq_word bytes (i / 4);
  word_decode_byte (seq_to_four_LE chunk) k;
  select_from_four chunk k;
  FStar.Math.Lemmas.lemma_div_mod i 4;
  S.lemma_index_slice bytes a (a + 4) k

private let xor_word_byte (a b:nat32) (i:nat2)
  : Lemma (word_byte (nat32_xor a b) i == UInt.logxor #8 (word_byte a i) (word_byte b i)) =
  Vale.Def.TypesNative_s.reveal_ixor 32 a b;
  Tls.ByteXor.project_word_xor a b i

private let select_quad_xor (a b:quad32) (i:nat2)
  : Lemma (four_select (quad32_xor a b) i == nat32_xor (four_select a i) (four_select b i)) =
  quad32_xor_reveal ();
  if i = 0 then () else if i = 1 then () else if i = 2 then () else ()

private let xor_quad_byte (a b:quad32) (i:nat{i < 16})
  : Lemma (quad_byte (quad32_xor a b) i == UInt.logxor #8 (quad_byte a i) (quad_byte b i)) =
  select_quad_xor a b (i / 4);
  xor_word_byte (four_select a (i / 4)) (four_select b (i / 4)) (i % 4)

private let counter_mask (counter:quad32) (alg:algorithm) (key:aes_key_LE alg) (i:int) : quad32 =
  aes_encrypt_LE alg key (reverse_bytes_quad32 (inc32 counter i))

#push-options "--fuel 2"
private let rec counter_quad (counter:quad32) (quads:S.seq quad32)
    (alg:algorithm) (key:aes_key_LE alg) (start:int) (i:nat{i < S.length quads})
  : Lemma
      (ensures (let cipher = gctr_encrypt_recursive counter quads alg key start in
        S.length cipher == S.length quads /\
        S.index cipher i == quad32_xor (S.index quads i) (counter_mask counter alg key (start + i))))
      (decreases (S.length quads)) =
  if S.length quads > 1 then
    let next = if i = 0 then 0 else i - 1 in
    counter_quad counter (S.tail quads) alg key (start + 1) next
#pop-options

private let ctr_full_byte (counter:quad32) (alg:algorithm) (key:aes_key_LE alg)
    (plain:S.seq nat8{S.length plain % 16 == 0}) (i:nat{i < S.length plain})
  : Lemma
      (ensures
        (let quads = le_bytes_to_seq_quad32 plain in
         let cipher = le_seq_quad32_to_bytes (gctr_encrypt_recursive counter quads alg key 0) in
         S.length cipher == S.length plain /\
         S.index cipher i == UInt.logxor #8 (S.index plain i) (quad_byte (counter_mask counter alg key (i / 16)) (i % 16)))) =
  let quads = le_bytes_to_seq_quad32 plain in
  let cipher = gctr_encrypt_recursive counter quads alg key 0 in
  let j = i / 16 in
  let k = i % 16 in
  decoded_quad_seq_byte plain i;
  counter_quad counter quads alg key 0 j;
  le_seq_quad32_to_bytes_length cipher;
  quad_seq_byte cipher i;
  xor_quad_byte (S.index quads j) (counter_mask counter alg key j) k

#push-options "--max_ifuel 1"
private let rec counter_blocks_length (counter:quad32) (plain:gctr_plain_internal_LE)
    (alg:algorithm) (k:aes_key_LE alg) (i:int)
    : Lemma (ensures S.length (gctr_encrypt_recursive counter plain alg k i) = S.length plain)
      (decreases (S.length plain)) =
  if S.length plain = 0 then ()
  else counter_blocks_length counter (S.tail plain) alg k (i + 1)
#pop-options

#push-options "--z3rlimit 40"
noextract let counter_bytes_length (counter:quad32) (plain:gctr_plain_LE)
    (alg:algorithm) (k:aes_key_LE alg)
    : Lemma (S.length (gctr_encrypt_LE counter plain alg k) = S.length plain)
      [SMTPat (S.length (gctr_encrypt_LE counter plain alg k))] =
  reveal_opaque (`%le_bytes_to_seq_quad32) le_bytes_to_seq_quad32;
  gctr_encrypt_LE_reveal ();
  let tail_len = S.length plain % 16 in
  let full_blocks = S.slice plain 0 (S.length plain - tail_len) in
  if tail_len = 0 then
    counter_blocks_length counter (le_bytes_to_seq_quad32 plain) alg k 0
  else
    counter_blocks_length counter (le_bytes_to_seq_quad32 full_blocks) alg k 0

#pop-options

private let counter_mode_byte (counter:quad32) (alg:algorithm) (key:aes_key_LE alg)
    (plain:gctr_plain_LE) (i:nat{i < S.length plain})
  : Lemma
      (ensures
        (let cipher = gctr_encrypt_LE counter plain alg key in
         counter_bytes_length counter plain alg key;
         S.index cipher i == UInt.logxor #8 (S.index plain i) (quad_byte (counter_mask counter alg key (i / 16)) (i % 16)))) =
  let n = S.length plain in
  let tail_len = n % 16 in
  let full_len = n - tail_len in
  let cipher = gctr_encrypt_LE counter plain alg key in
  gctr_encrypt_LE_reveal ();
  counter_bytes_length counter plain alg key;
  if tail_len = 0 then ctr_full_byte counter alg key plain i
  else begin
    let full = S.slice plain 0 full_len in
    let tail = S.slice plain full_len n in
    let padded = pad_to_128_bits tail in
    let full_q = le_bytes_to_seq_quad32 full in
    let full_enc = gctr_encrypt_recursive counter full_q alg key 0 in
    let full_bytes = le_seq_quad32_to_bytes full_enc in
    let q = le_bytes_to_quad32 padded in
    let encrypted = gctr_encrypt_block counter q alg key (full_len / 16) in
    let trailing = S.slice (le_quad32_to_bytes encrypted) 0 tail_len in
    assert (cipher == S.append full_bytes trailing);
    if i < full_len then begin
      ctr_full_byte counter alg key full i;
      S.lemma_index_app1 full_bytes trailing i;
      S.lemma_index_slice plain 0 full_len i
    end else begin
      let k = i - full_len in
      assert (i / 16 == full_len / 16 /\ k == i % 16);
      assert (S.length padded == 16);
      assert (padded == S.append tail (S.create (16 - tail_len) 0));
      decoded_quad_byte padded k;
      let mask = counter_mask counter alg key (full_len / 16) in
      xor_quad_byte q mask k;
      quad_encoded_byte encrypted k;
      reveal_opaque (`%le_bytes_to_seq_quad32) le_bytes_to_seq_quad32;
      counter_blocks_length counter full_q alg key 0;
      le_seq_quad32_to_bytes_length full_enc;
      assert (S.length full_bytes == full_len);
      S.lemma_index_app2 full_bytes trailing i;
      S.lemma_index_slice (le_quad32_to_bytes encrypted) 0 tail_len k;
      S.lemma_index_app1 tail (S.create (16 - tail_len) 0) k;
      S.lemma_index_slice plain full_len n k
    end
  end

let counter_mode_inverts (counter:quad32) (alg:algorithm) (key:aes_key_LE alg) (plain:gctr_plain_LE)
  : Lemma
      (ensures
        (let cipher = gctr_encrypt_LE counter plain alg key in
         counter_bytes_length counter plain alg key;
         gctr_encrypt_LE counter cipher alg key == plain)) =
  let cipher = gctr_encrypt_LE counter plain alg key in
  counter_bytes_length counter plain alg key;
  let recovered = gctr_encrypt_LE counter cipher alg key in
  counter_bytes_length counter cipher alg key;
  let same (i:nat) : Lemma (i < S.length plain ==> S.index recovered i == S.index plain i) =
    if i < S.length plain then begin
      counter_mode_byte counter alg key plain i;
      counter_mode_byte counter alg key cipher i;
      UInt.logxor_inv #8 (S.index plain i) (quad_byte (counter_mask counter alg key (i / 16)) (i % 16))
    end in
  FStar.Classical.forall_intro same;
  S.lemma_eq_intro recovered plain
