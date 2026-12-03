module Rust.MlKem768

(* Trusted binding to the portable Rust/libcrux ML-KEM-768 primitive. The
   encapsulation key check is part of the call, before any output is written. *)
open FStar.HyperStack.ST
module B = LowStar.Buffer
module S = FStar.Seq
module U8 = FStar.UInt8

type bytes (n:nat) = b:S.seq U8.t{S.length b == n}

noextract assume val valid_key : bytes 1184 -> bool
noextract assume val encapsulation : key:bytes 1184{valid_key key} -> bytes 32 -> GTot (bytes 1088 & bytes 32)

assume val encapsulate : key:B.buffer U8.t{B.length key = 1184}
  -> randomness:B.buffer U8.t{B.length randomness = 32}
  -> ciphertext:B.buffer U8.t{B.length ciphertext = 1088}
  -> secret:B.buffer U8.t{B.length secret = 32}
  -> Stack bool
     (requires fun h -> B.live h key /\ B.live h randomness /\ B.live h ciphertext /\ B.live h secret /\
       B.disjoint ciphertext secret /\ B.disjoint ciphertext key /\ B.disjoint ciphertext randomness /\
       B.disjoint secret key /\ B.disjoint secret randomness)
     (ensures fun h0 ok h1 ->
       ok == valid_key (B.as_seq h0 key) /\
       (if ok then
          B.modifies (B.loc_union (B.loc_buffer ciphertext) (B.loc_buffer secret)) h0 h1 /\
          (let expected_ciphertext, expected_secret = encapsulation (B.as_seq h0 key) (B.as_seq h0 randomness) in
           B.as_seq h1 ciphertext == expected_ciphertext /\ B.as_seq h1 secret == expected_secret)
        else h0 == h1))

assume val wipe_shared : shared:B.buffer U8.t{B.length shared = 64} -> Stack unit
  (requires fun h -> B.live h shared)
  (ensures fun h0 _ h1 -> B.modifies (B.loc_buffer shared) h0 h1 /\
    B.as_seq h1 shared == S.create 64 0uy)
