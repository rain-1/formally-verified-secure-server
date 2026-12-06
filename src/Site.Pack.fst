module Site.Pack

open FStar.HyperStack.ST
module B = LowStar.Buffer
module H = Http.Spec
module S = FStar.Seq
module U32 = FStar.UInt32

#set-options "--fuel 1 --ifuel 1 --z3rlimit 100"

noextract let blob_limit : nat = 2147483647

noextract let row_words (start key_size:nat) (body_size:nat{start + key_size + body_size <= blob_limit})
  : S.seq U32.t =
  S.seq_of_list [U32.uint_to_t start; U32.uint_to_t key_size;
                 U32.uint_to_t (start + key_size); U32.uint_to_t body_size]

(* The buffers already include space for the new row and key. The body has
   been read into its final position. Publishing changes only that row and key. *)
noextract let published_entry (old_table table:S.seq U32.t) (old_blob blob name:H.bytes)
    (start:nat{start + S.length name <= S.length old_blob /\ S.length old_blob <= blob_limit}) : prop =
  S.length old_table >= 4 /\
  (let body_start = start + S.length name in
   let body = S.slice old_blob body_start (S.length old_blob) in
   table == S.append (S.slice old_table 0 (S.length old_table - 4))
              (row_words start (S.length name) (S.length body)) /\
   blob == S.append (S.append (S.slice old_blob 0 start) name) body)

val publish : name:B.buffer H.byte -> key_size:U32.t{B.length name == U32.v key_size} ->
  blob:B.buffer H.byte -> start:U32.t -> blob_size:U32.t{
    B.length blob == U32.v blob_size /\ U32.v start + U32.v key_size <= U32.v blob_size /\
    U32.v blob_size <= blob_limit} ->
  table:B.buffer U32.t -> words:U32.t{B.length table == U32.v words /\ U32.v words >= 4} -> Stack unit
    (requires fun h -> B.live h table /\
      (key_size <> 0ul ==> B.live h name) /\ (blob_size <> 0ul ==> B.live h blob) /\
      B.disjoint name blob /\ B.disjoint name table /\ B.disjoint table blob)
    (ensures fun before _ after -> B.modifies (B.loc_union (B.loc_buffer table) (B.loc_buffer blob)) before after /\
      published_entry (B.as_seq before table) (B.as_seq after table)
        (B.as_seq before blob) (B.as_seq after blob) (B.as_seq before name) (U32.v start))
let publish name key_size blob start blob_size table words =
  let before = get () in
  if key_size <> 0ul then B.blit name 0ul blob start key_size;
  let copied = get () in
  let body_start = U32.add start key_size in
  let body_size = U32.sub blob_size body_start in
  let row = U32.sub words 4ul in
  B.upd table row start;
  B.upd table (U32.add row 1ul) key_size;
  B.upd table (U32.add row 2ul) body_start;
  B.upd table (U32.add row 3ul) body_size;
  let after = get () in
  B.modifies_buffer_elim table (B.loc_buffer blob) before copied;
  (if blob_size <> 0ul then B.modifies_buffer_elim blob (B.loc_buffer table) copied after);
  S.lemma_eq_intro (B.as_seq after table)
    (S.append (S.slice (B.as_seq before table) 0 (U32.v row))
      (row_words (U32.v start) (U32.v key_size) (U32.v body_size)));
  S.lemma_eq_intro (B.as_seq after blob)
    (S.append (S.append (S.slice (B.as_seq before blob) 0 (U32.v start)) (B.as_seq before name))
      (S.slice (B.as_seq before blob) (U32.v body_start) (U32.v blob_size)))
