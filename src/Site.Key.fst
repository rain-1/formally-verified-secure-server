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
private val segment_end : name:B.buffer H.byte -> n:U32.t{B.length name == U32.v n} ->
  prefix:U32.t -> capacity:U32.t -> Stack U32.t
    (requires fun h -> B.live h name)
    (ensures fun h0 r h1 -> h0 == h1 /\
      segment_end_result (B.as_seq h0 name) (U32.v prefix) (U32.v capacity) (U32.v r))
let segment_end name n prefix capacity =
  if n = 0ul || U32.gte prefix capacity || U32.gte n (U32.sub capacity prefix) then 0ul
  else if B.index name 0ul = H.dot then 0ul
  else if scan_chars name n 0ul then U32.add prefix n
  else 0ul

noextract let prepared_key_result (before name after:H.bytes) (prefix result:nat) : prop =
  segment_end_result name prefix (S.length before) result /\
  S.length after == S.length before /\
  (if result = 0 then after == before
   else
     prefix < result /\ result < S.length before /\
     S.slice after 0 prefix == S.slice before 0 prefix /\
     S.slice after 0 result == S.append (S.slice before 0 prefix) name /\
     S.slice after 0 (result + 1) == S.append (S.slice after 0 result) (S.create 1 H.slash) /\
     S.slice after (result + 1) (S.length after) == S.slice before (result + 1) (S.length before))

(* On acceptance the file key ends at the returned offset, and the directory
   prefix includes the slash at that offset. Rejection leaves memory unchanged. *)
val prepare : name:B.buffer H.byte -> n:U32.t{B.length name == U32.v n} ->
  key:B.buffer H.byte -> capacity:U32.t{B.length key == U32.v capacity} -> prefix:U32.t -> Stack U32.t
    (requires fun h -> B.live h name /\ B.live h key /\ B.disjoint key name)
    (ensures fun h0 r h1 -> B.modifies (B.loc_buffer key) h0 h1 /\
      B.as_seq h1 name == B.as_seq h0 name /\
      (r == 0ul ==> h0 == h1) /\
      prepared_key_result (B.as_seq h0 key) (B.as_seq h0 name) (B.as_seq h1 key) (U32.v prefix) (U32.v r))
let prepare name n key capacity prefix =
  let h0 = get () in
  let stop = segment_end name n prefix capacity in
  if stop = 0ul then 0ul
  else begin
    B.blit name 0ul key prefix n;
    let copied = get () in
    B.upd key stop H.slash;
    let h1 = get () in
    S.lemma_eq_intro (S.slice (B.as_seq h1 key) 0 (U32.v prefix)) (S.slice (B.as_seq h0 key) 0 (U32.v prefix));
    S.lemma_eq_intro (S.slice (B.as_seq h1 key) 0 (U32.v stop))
      (S.append (S.slice (B.as_seq h0 key) 0 (U32.v prefix)) (B.as_seq h0 name));
    S.lemma_eq_intro (S.slice (B.as_seq h1 key) 0 (U32.v stop + 1))
      (S.append (S.slice (B.as_seq h1 key) 0 (U32.v stop)) (S.create 1 H.slash));
    S.slice_slice (B.as_seq copied key) (U32.v stop) (B.length key) 1 (B.length key - U32.v stop);
    S.slice_slice (B.as_seq h0 key) (U32.v stop) (B.length key) 1 (B.length key - U32.v stop);
    S.lemma_eq_intro (S.slice (B.as_seq h1 key) (U32.v stop + 1) (B.length key))
      (S.slice (B.as_seq copied key) (U32.v stop + 1) (B.length key));
    stop
  end
