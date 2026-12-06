module Site.Snapshot

module S = FStar.Seq
module L = FStar.List.Tot
module H = Http.Spec
module Core = Http.Core
module HTTP = Http.Server
module Walk = Site.Traversal
module Pack = Site.Pack
module B = LowStar.Buffer
module HS = FStar.HyperStack
module U32 = FStar.UInt32
open FStar.HyperStack.ST
open FStar.Mul

#set-options "--fuel 1 --ifuel 1 --z3rlimit 100"

private let blob_limit : nat = Pack.blob_limit
private let word_limit : nat = 4294967295

type file_bytes = {
  key: H.bytes;
  body: H.bytes;
}

type snapshot = {
  table: S.seq U32.t;
  blob: H.bytes;
}

private type entry = {
  key_start: nat;
  key_size: nat;
  body_start: nat;
  body_size: nat;
}

private let entry_at (s:snapshot) (i:nat{4 * i + 3 < S.length s.table}) : entry = {
  key_start = U32.v (S.index s.table (4 * i));
  key_size = U32.v (S.index s.table (4 * i + 1));
  body_start = U32.v (S.index s.table (4 * i + 2));
  body_size = U32.v (S.index s.table (4 * i + 3));
}

private let body_end (e:entry) : nat = e.body_start + e.body_size

private let matches_file (s:snapshot) (i:nat{4 * i + 3 < S.length s.table}) (file:file_bytes) : prop =
  let e = entry_at s i in
  e.key_start + e.key_size == e.body_start /\ body_end e <= S.length s.blob /\
  S.slice s.blob e.key_start e.body_start == file.key /\
  S.slice s.blob e.body_start (body_end e) == file.body /\
  e.key_start == (if i = 0 then 0 else body_end (entry_at s (i - 1)))

(* Each row names the exact next key and body, starting at the previous end.
   The table and blob also fit the native handler's 32-bit length arguments. *)
let represents (s:snapshot) (files:S.seq file_bytes) : prop =
  S.length s.table == 4 * S.length files /\ S.length s.table <= word_limit /\
  S.length s.blob <= blob_limit /\
  (forall (i:nat{i < S.length files}). matches_file s i (S.index files i)) /\
  S.length s.blob == (if S.length files = 0 then 0 else body_end (entry_at s (S.length files - 1)))

let empty : snapshot = { table = S.empty; blob = S.empty }

let append_fits (s:snapshot) (file:file_bytes) : bool =
  S.length s.table + 4 <= word_limit &&
  S.length s.blob + S.length file.key + S.length file.body <= blob_limit

private let new_words (s:snapshot) (file:file_bytes{append_fits s file}) : S.seq U32.t =
  Pack.row_words (S.length s.blob) (S.length file.key) (S.length file.body)

let append (s:snapshot) (file:file_bytes{append_fits s file}) : snapshot = {
  table = S.append s.table (new_words s file);
  blob = S.append (S.append s.blob file.key) file.body;
}

private let append_keeps_slice (earlier later:H.bytes) (lo:nat)
    (hi:nat{lo <= hi /\ hi <= S.length earlier})
  : Lemma (S.slice (S.append earlier later) lo hi == S.slice earlier lo hi) =
  S.lemma_eq_intro (S.slice (S.append earlier later) lo hi) (S.slice earlier lo hi)

private let appended_entry (s:snapshot{S.length s.table % 4 == 0})
    (file:file_bytes{append_fits s file})
  : Lemma (entry_at (append s file) (S.length s.table / 4) == {
             key_start = S.length s.blob; key_size = S.length file.key;
             body_start = S.length s.blob + S.length file.key; body_size = S.length file.body }) =
  let start = S.length s.blob in
  let klen = S.length file.key in
  let words = [U32.uint_to_t start; U32.uint_to_t klen;
               U32.uint_to_t (start + klen); U32.uint_to_t (S.length file.body)] in
  S.lemma_seq_of_list_index words 0;
  S.lemma_seq_of_list_index words 1;
  S.lemma_seq_of_list_index words 2;
  S.lemma_seq_of_list_index words 3

let append_represents (s:snapshot) (files:S.seq file_bytes) (file:file_bytes{append_fits s file})
  : Lemma (requires represents s files)
          (ensures represents (append s file) (S.append files (S.create 1 file))) =
  let next = append s file in
  let index = S.length files in
  let all_files = S.append files (S.create 1 file) in
  appended_entry s file;
  let e = entry_at next index in
  let with_key = S.append s.blob file.key in
  S.lemma_eq_intro (S.slice with_key e.key_start e.body_start) file.key;
  append_keeps_slice with_key file.body e.key_start e.body_start;
  S.lemma_eq_intro (S.slice next.blob e.body_start (body_end e)) file.body;
  let entry_matches (i:nat{i < S.length all_files}) : Lemma (matches_file next i (S.index all_files i)) =
    if i = index then ()
    else begin
      let old = entry_at s i in
      assert (entry_at next i == old);
      assert (matches_file s i (S.index files i));
      append_keeps_slice s.blob file.key old.key_start old.body_start;
      append_keeps_slice s.blob file.key old.body_start (body_end old);
      append_keeps_slice with_key file.body old.key_start old.body_start;
      append_keeps_slice with_key file.body old.body_start (body_end old)
    end in
  FStar.Classical.forall_intro entry_matches

private let prior_to_publish (table:S.seq U32.t{S.length table >= 4})
    (blob:H.bytes) (start:nat{start <= S.length blob}) : snapshot =
  { table = S.slice table 0 (S.length table - 4); blob = S.slice blob 0 start }

private let staged_file (blob name:H.bytes) (start:nat{start + S.length name <= S.length blob}) : file_bytes =
  { key = name; body = S.slice blob (start + S.length name) (S.length blob) }

(* Apply the native publication result to the snapshot before Rust reserved
   space for the row and read the file body into the staged blob. *)
let native_publish_preserves_layout (staged_table:S.seq U32.t{4 <= S.length staged_table /\
        S.length staged_table <= word_limit}) (staged_blob:H.bytes{S.length staged_blob <= blob_limit})
    (name:H.bytes) (start:nat{start + S.length name <= S.length staged_blob})
    (published:snapshot) (files:S.seq file_bytes)
  : Lemma
      (requires represents (prior_to_publish staged_table staged_blob start) files /\
        Pack.published_entry staged_table published.table staged_blob published.blob name start)
      (ensures represents published (S.append files (S.create 1 (staged_file staged_blob name start)))) =
  let prior = prior_to_publish staged_table staged_blob start in
  let file = staged_file staged_blob name start in
  assert (published == append prior file);
  append_represents prior files file

(* The fold returns a complete snapshot only if every append fits. *)
let rec file_bytes_total (files:list file_bytes) : Tot nat (decreases files) =
  match files with
  | [] -> 0
  | file :: rest -> S.length file.key + S.length file.body + file_bytes_total rest

private let all_fit (s:snapshot) (rest:list file_bytes) : bool =
  S.length s.table + 4 * L.length rest <= word_limit &&
  S.length s.blob + file_bytes_total rest <= blob_limit

let rec encode_from (s:snapshot) (files:S.seq file_bytes{represents s files}) (rest:list file_bytes)
  : Tot (result:option (next:snapshot{represents next (S.append files (S.seq_of_list rest))}){
          Some? result <==> all_fit s rest}) (decreases rest) =
  match rest with
  | [] -> Some s
  | file :: later ->
    if append_fits s file then begin
      append_represents s files file;
      S.append_assoc files (S.create 1 file) (S.seq_of_list later);
      encode_from (append s file) (S.append files (S.create 1 file)) later
    end else None

let encode (files:list file_bytes)
  : Tot (result:option (s:snapshot{represents s (S.seq_of_list files)}){
          Some? result <==> 4 * L.length files <= word_limit /\ file_bytes_total files <= blob_limit}) =
  encode_from empty S.empty files

let encode_no_remaining_files (before:snapshot) (prefix:S.seq file_bytes{represents before prefix})
  : Lemma (encode_from before prefix [] == Some before) =
  assert_norm (encode_from before prefix [] == Some before)

type file_read = {
  descriptor: nat;
  contents: H.bytes;
}

let matches_read (report:Walk.file_report) (read:file_read) (file:file_bytes) : prop =
  report.Walk.descriptor == read.descriptor /\ report.Walk.size == S.length read.contents /\
  file.key == report.Walk.key /\ file.body == read.contents

let follows_reads (reports:list Walk.file_report) (reads:list file_read) (files:list file_bytes) : prop =
  L.length reports == L.length reads /\ L.length files == L.length reports /\
  (forall (i:nat{i < L.length reports}). matches_read (L.index reports i) (L.index reads i) (L.index files i))

let prepend_read (report:Walk.file_report) (read:file_read) (file:file_bytes)
    (reports:list Walk.file_report) (reads:list file_read) (files:list file_bytes)
  : Lemma (requires matches_read report read file /\ follows_reads reports reads files)
          (ensures follows_reads (report :: reports) (read :: reads) (file :: files)) =
  let check (i:nat{i < L.length (report :: reports)})
    : Lemma (matches_read (L.index (report :: reports) i) (L.index (read :: reads) i)
                         (L.index (file :: files) i)) =
    if i > 0 then assert (matches_read (L.index reports (i - 1))
                          (L.index reads (i - 1)) (L.index files (i - 1))) in
  FStar.Classical.forall_intro check

let rec match_reads (reports:list Walk.file_report) (reads:list file_read)
  : Tot (option (files:list file_bytes{follows_reads reports reads files})) (decreases reports) =
  match reports, reads with
  | [], [] -> Some []
  | report :: later, read :: rest ->
    if report.Walk.descriptor <> read.descriptor || report.Walk.size <> S.length read.contents then None
    else begin
      match match_reads later rest with
      | None -> None
      | Some files ->
        let file = { key = report.Walk.key; body = read.contents } in
        prepend_read report read file later rest files;
        Some (file :: files)
    end
  | _, _ -> None

let match_no_reads () : Lemma (match_reads [] [] == Some []) =
  assert_norm (match_reads [] [] == Some [])

(* Publish only after a successful traversal and one exact read for every
   reported descriptor, in callback order. The read results are model inputs. *)
let install (tree:Walk.directory) (reads:list file_read)
  : Tot (option (s:snapshot{
          let traversal = Walk.walk 0 S.empty tree in
          traversal.Walk.failure == None /\
          (exists (files:list file_bytes). follows_reads traversal.Walk.files reads files /\
            represents s (S.seq_of_list files))})) =
  let traversal = Walk.walk 0 S.empty tree in
  match traversal.Walk.failure with
  | Some _ -> None
  | None ->
    match match_reads traversal.Walk.files reads with
    | None -> None
    | Some files ->
      match encode files with
      | None -> None
      | Some s ->
        FStar.Classical.exists_intro
          (fun files -> follows_reads traversal.Walk.files reads files /\ represents s (S.seq_of_list files)) files;
        Some s

private noextract let snapshot_at (h:HS.mem) (table:B.buffer U32.t) (blob:Core.ibuf) : GTot snapshot =
  { table = B.as_seq h table; blob = B.as_seq h blob }

noextract
val publish_snapshot : name:Core.ibuf -> key_size:U32.t{B.length name == U32.v key_size} ->
  blob:Core.ibuf -> start:U32.t -> blob_size:U32.t{
    B.length blob == U32.v blob_size /\ U32.v start + U32.v key_size <= U32.v blob_size /\
    U32.v blob_size <= blob_limit} ->
  table:B.buffer U32.t -> words:U32.t{B.length table == U32.v words /\ U32.v words >= 4} ->
  files:S.seq file_bytes -> Stack unit
    (requires fun h -> B.live h table /\
      (key_size <> 0ul ==> B.live h name) /\ (blob_size <> 0ul ==> B.live h blob) /\
      B.disjoint name blob /\ B.disjoint name table /\ B.disjoint table blob /\
      represents (prior_to_publish (B.as_seq h table) (B.as_seq h blob) (U32.v start)) files)
    (ensures fun before _ after ->
      B.modifies (B.loc_union (B.loc_buffer table) (B.loc_buffer blob)) before after /\
      represents (snapshot_at after table blob)
        (S.append files (S.create 1 (staged_file (B.as_seq before blob) (B.as_seq before name) (U32.v start)))))
let publish_snapshot name key_size blob start blob_size table words files =
  let before = get () in
  Pack.publish name key_size blob start blob_size table words;
  let after = get () in
  native_publish_preserves_layout (B.as_seq before table) (B.as_seq before blob) (B.as_seq before name)
    (U32.v start) (snapshot_at after table blob) files

(* Apply the deployed lookup function to any table represented by the model.
   The returned row supplies the exact installed key and body for that row. *)
noextract
val lookup_snapshot : table:B.buffer U32.t -> count:U32.t{B.length table == 4 * U32.v count} ->
  blob:Core.ibuf -> size:U32.t{B.length blob == U32.v size} ->
  key:Core.ibuf -> key_size:U32.t{B.length key == U32.v key_size} ->
  files:S.seq file_bytes{S.length files == U32.v count} -> Stack U32.t
    (requires fun h -> B.live h table /\ B.live h blob /\ B.live h key /\
      represents (snapshot_at h table blob) files)
    (ensures fun h0 r h1 -> h0 == h1 /\ U32.v r <= U32.v count /\
      (if r = count then
         (forall (i:nat{i < S.length files}). ~ ((S.index files i).key == B.as_seq h0 key))
       else
         (let file = S.index files (U32.v r) in
          let e = entry_at (snapshot_at h0 table blob) (U32.v r) in
          e.body_size == S.length file.body /\ body_end e <= U32.v size /\
          file.key == B.as_seq h0 key /\
          S.slice (B.as_seq h0 blob) e.body_start (body_end e) == file.body)))
let lookup_snapshot table count blob size key key_size files =
  let before = get () in
  let result = Core.lookup table count blob size key key_size 0ul in
  if result = count then begin
    let absent (i:nat{i < S.length files}) : Lemma (~ ((S.index files i).key == B.as_seq before key)) =
      let s = snapshot_at before table blob in
      let e = entry_at s i in
      assert (matches_file s i (S.index files i));
      assert (Core.entry_in_bounds before table size i);
      let cannot_match ()
        : Lemma (requires (S.index files i).key == B.as_seq before key) (ensures False) =
        S.lemma_eq_refl (S.slice s.blob e.key_start e.body_start) (B.as_seq before key) in
      FStar.Classical.move_requires cannot_match () in
    FStar.Classical.forall_intro absent;
    result
  end else begin
    let selected () : Lemma ((S.index files (U32.v result)).key == B.as_seq before key) =
      let s = snapshot_at before table blob in
      let e = entry_at s (U32.v result) in
      assert (matches_file s (U32.v result) (S.index files (U32.v result)));
      S.lemma_eq_elim (S.slice s.blob e.key_start e.body_start) (B.as_seq before key) in
    selected ();
    result
  end

(* The public handler's certified hit selects the installed file and reports
   its exact body for GET. A HEAD request reports an empty body. *)
noextract let served_snapshot_body (h:HS.mem) (req header:Core.ibuf)
    (n:U32.t{B.length req == U32.v n}) (table:B.buffer U32.t)
    (count:U32.t{B.length table == 4 * U32.v count})
    (blob:Core.ibuf) (size:U32.t{B.length blob == U32.v size})
    (res:HTTP.res10) (files:S.seq file_bytes{S.length files == U32.v count})
  : Lemma
      (requires represents (snapshot_at h table blob) files /\
        HTTP.routed h req n table count blob size res /\ HTTP.response h req header table res /\
        B.get h res 8 == 1ul)
      (ensures
        (let i = U32.v (B.get h res 9) in
         let first = U32.v (B.get h res 3) in
         let length = U32.v (B.get h res 4) in
         let toff = U32.v (B.get h res 6) in
         let tlen = U32.v (B.get h res 7) in
         i < S.length files /\ first + length <= B.length blob /\ toff + tlen <= B.length req /\
         (let file = S.index files i in
          file.key == H.key_of (HTTP.target_path h req toff tlen) /\
          (exists (meth:U32.t). HTTP.routed_response h req header table res meth /\
            S.slice (B.as_seq h blob) first (first + length) == (if meth = 1ul then S.empty else file.body))))) =
  let s = snapshot_at h table blob in
  let i = U32.v (B.get h res 9) in
  let e = entry_at s i in
  let file = S.index files i in
  let length = U32.v (B.get h res 4) in
  let target = HTTP.target_path h req (U32.v (B.get h res 6)) (U32.v (B.get h res 7)) in
  assert (matches_file s i file);
  S.lemma_eq_elim (HTTP.entry_key h table blob i) (H.key_of target);
  let matches_method (meth:U32.t) : prop =
    HTTP.routed_response h req header table res meth /\
    S.slice s.blob e.body_start (e.body_start + length) == (if meth = 1ul then S.empty else file.body) in
  reveal_opaque (`%HTTP.response) (HTTP.response h req header table res);
  FStar.Classical.exists_elim (exists (meth:U32.t). matches_method meth)
    #U32.t #(HTTP.routed_response h req header table res) () (fun meth ->
      if meth = 1ul then S.slice_is_empty s.blob e.body_start;
      FStar.Classical.exists_intro matches_method meth)
