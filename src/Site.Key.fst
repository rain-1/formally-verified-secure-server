module Site.Key

open FStar.HyperStack.ST
module B = LowStar.Buffer
module H = Http.Spec
module S = FStar.Seq
module U32 = FStar.UInt32

#set-options "--fuel 1 --ifuel 1 --z3rlimit 100"

noextract let segment_ok (name:H.bytes) : prop =
  S.length name > 0 /\ S.index name 0 <> H.dot /\
  (forall (i:nat{i < S.length name}). H.is_seg_char (S.index name i))

noextract let segment_end_result (name:H.bytes) (prefix capacity result:nat) : prop =
  (result <> 0 <==> segment_ok name /\ prefix + S.length name < capacity) /\
  (result <> 0 ==> result == prefix + S.length name)

private val scan_chars : name:B.buffer H.byte -> n:U32.t{B.length name == U32.v n} ->
  i:U32.t{U32.v i <= U32.v n} -> Stack bool
    (requires fun h -> B.live h name)
    (ensures fun h0 r h1 -> h0 == h1 /\
      (r <==> (forall (j:nat{U32.v i <= j /\ j < U32.v n}).
        H.is_seg_char (S.index (B.as_seq h0 name) j))))
    (decreases (U32.v n - U32.v i))
let rec scan_chars name n i =
  if i = n then true
  else if H.is_seg_char (B.index name i) then scan_chars name n (U32.add i 1ul)
  else false

(* Zero rejects the segment. An admitted segment fits with a byte to spare
   for an optional directory separator. The function reads only the name. *)
val segment_end : name:B.buffer H.byte -> n:U32.t{B.length name == U32.v n} ->
  prefix:U32.t -> capacity:U32.t -> Stack U32.t
    (requires fun h -> B.live h name)
    (ensures fun h0 r h1 -> h0 == h1 /\
      segment_end_result (B.as_seq h0 name) (U32.v prefix) (U32.v capacity) (U32.v r))
let segment_end name n prefix capacity =
  if n = 0ul || U32.gte prefix capacity || U32.gte n (U32.sub capacity prefix) then 0ul
  else if B.index name 0ul = H.dot then 0ul
  else if scan_chars name n 0ul then U32.add prefix n
  else 0ul
