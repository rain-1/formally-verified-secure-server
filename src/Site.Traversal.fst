module Site.Traversal

(* Descriptor-relative traversal of a finite filesystem observation tree.
   Descriptors and errors are opaque identities chosen by the filesystem model. *)
module L = FStar.List.Tot
module S = FStar.Seq
module H = Http.Spec
module Key = Site.Key
open FStar.List.Tot

#set-options "--fuel 2 --ifuel 1 --z3rlimit 100"

type bytes = list H.byte
type fault = nat

type file_report = {
  descriptor: nat;
  key: H.bytes;
  size: nat;
}

type file_status =
  | Replaced
  | MetadataFailure of fault
  | OpenRegular : descriptor:nat -> size:nat -> callback_error:option fault -> file_status

type directory =
  | End
  | ReadFailure of fault
  | SkipEntry : rest:directory -> directory
  | FileEntry : name:bytes -> status:file_status -> rest:directory -> directory
  | DirectoryEntry : name:bytes -> enter_error:option fault -> child:directory -> rest:directory -> directory

type outcome = {
  files: list file_report;
  failure: option fault;
}

private let max_depth : nat = 16
private let key_capacity : nat = H.max_path

let admitted (name:bytes) : bool =
  match name with
  | [] -> false
  | first :: _ -> first <> H.dot && L.for_all H.is_seg_char name

private let key_fits (prefix:H.bytes) (name:bytes) : bool =
  S.length prefix + L.length name < key_capacity

private let rec all_chars_from_indices (name:bytes)
  : Lemma (requires forall (i:nat{i < L.length name}). H.is_seg_char (L.index name i))
          (ensures L.for_all H.is_seg_char name)
          (decreases name) =
  match name with
  | [] -> ()
  | first :: rest ->
    assert (H.is_seg_char (L.index name 0));
    let rest_char (i:nat{i < L.length rest}) : Lemma (H.is_seg_char (L.index rest i)) =
      assert (L.index rest i == L.index name (i + 1)) in
    FStar.Classical.forall_intro rest_char;
    all_chars_from_indices rest

private let admitted_matches_native (name:bytes)
  : Lemma (admitted name <==> Key.segment_ok (S.seq_of_list name)) =
  match name with
  | [] -> ()
  | _ :: _ ->
    let seq_name = S.seq_of_list name in
    let agree (i:nat{i < L.length name}) : Lemma (S.index seq_name i == L.index name i) =
      S.lemma_seq_of_list_index name i in
    FStar.Classical.forall_intro agree;
    (if admitted name then H.forall_index H.is_seg_char name);
    let backwards () : Lemma (requires Key.segment_ok seq_name) (ensures admitted name) =
      all_chars_from_indices name in
    FStar.Classical.move_requires backwards ()

private let extend (prefix:H.bytes) (name:bytes) : H.bytes = S.append prefix (S.seq_of_list name)
private let descend (prefix:H.bytes) (name:bytes) : H.bytes = S.append (extend prefix name) (S.create 1 H.slash)

let native_key_guard_matches_model (prefix:H.bytes) (name:bytes) (result:nat)
  : Lemma (requires Key.segment_end_result (S.seq_of_list name) (S.length prefix) key_capacity result)
          (ensures (result <> 0 <==> admitted name && key_fits prefix name) /\
                   (result <> 0 ==> result == S.length (extend prefix name))) =
  admitted_matches_native name

let native_prepared_key_matches_model (before:H.bytes{S.length before == key_capacity})
    (after:H.bytes) (name:bytes) (prefix:nat{prefix <= S.length before}) (result:nat)
  : Lemma (requires Key.prepared_key_result before (S.seq_of_list name) after prefix result)
          (ensures
            (let parent = S.slice before 0 prefix in
             S.slice after 0 prefix == parent /\
             (result <> 0 <==> admitted name && key_fits parent name) /\
             (result <> 0 ==>
               S.slice after 0 result == extend parent name /\
               S.slice after 0 (result + 1) == descend parent name))) =
  native_key_guard_matches_model (S.slice before 0 prefix) name result

private let empty : outcome = { files = []; failure = None }
private let fail (error:fault) : outcome = { files = []; failure = Some error }

private let report (key:H.bytes) (status:file_status) : outcome =
  match status with
  | Replaced -> empty
  | MetadataFailure error -> fail error
  | OpenRegular descriptor size callback_error ->
    { files = [{ descriptor; key; size }]; failure = callback_error }

private let followed_by (earlier later:outcome) : outcome =
  match earlier.failure with
  | Some _ -> earlier
  | None -> { files = earlier.files @ later.files; failure = later.failure }

(* The walk keeps the current key prefix and visits the children of an opened
   directory before moving on to the next name in the parent stream. *)
let rec walk (depth:nat) (prefix:H.bytes) (tree:directory)
  : Tot outcome (decreases tree) =
  if depth > max_depth then empty
  else match tree with
  | End -> empty
  | ReadFailure error -> fail error
  | SkipEntry rest -> walk depth prefix rest
  | FileEntry name status rest ->
    if admitted name && key_fits prefix name then
      followed_by (report (extend prefix name) status) (walk depth prefix rest)
    else walk depth prefix rest
  | DirectoryEntry name enter_error child rest ->
    if admitted name && key_fits prefix name && depth < max_depth then
      let earlier = match enter_error with
        | Some error -> fail error
        | None -> walk (depth + 1) (descend prefix name) child in
      followed_by earlier (walk depth prefix rest)
    else walk depth prefix rest

(* The reference listing attaches each event to its ancestor names. It lists
   the entire tree in directory order before applying any path or depth rule. *)
type candidate =
  | AtFile : ancestors:list bytes -> name:bytes -> status:file_status -> candidate
  | AtFault : ancestors:list bytes -> error:fault -> candidate

let rec listing (ancestors:list bytes) (tree:directory)
  : Tot (list candidate) (decreases tree) =
  match tree with
  | End -> []
  | ReadFailure error -> [AtFault ancestors error]
  | SkipEntry rest -> listing ancestors rest
  | FileEntry name status rest -> AtFile ancestors name status :: listing ancestors rest
  | DirectoryEntry name enter_error child rest ->
    let location = name :: ancestors in
    let inside = match enter_error with
      | Some error -> [AtFault location error]
      | None -> listing location child in
    inside @ listing ancestors rest

private let rec prefix_of (ancestors:list bytes) : Tot H.bytes (decreases ancestors) =
  match ancestors with
  | [] -> S.empty
  | name :: parent -> descend (prefix_of parent) name

private let reachable (ancestors:list bytes) : bool =
  L.length ancestors <= max_depth && L.for_all admitted ancestors &&
  S.length (prefix_of ancestors) <= key_capacity

private let reachable_extension (ancestors:list bytes) (name:bytes)
  : Lemma (reachable (name :: ancestors) ==
           (reachable ancestors && L.length ancestors < max_depth &&
            admitted name && key_fits (prefix_of ancestors) name)) =
  ()

private let select (row:candidate) : outcome =
  match row with
  | AtFault ancestors error -> if reachable ancestors then fail error else empty
  | AtFile ancestors name status ->
    let prefix = prefix_of ancestors in
    if reachable ancestors && admitted name && key_fits prefix name then
      report (extend prefix name) status
    else empty

let rec scan (rows:list candidate) : Tot outcome (decreases rows) =
  match rows with
  | [] -> empty
  | row :: later -> followed_by (select row) (scan later)

private let concat_outcomes (earlier middle later:outcome)
  : Lemma (followed_by (followed_by earlier middle) later ==
           followed_by earlier (followed_by middle later)) =
  match earlier.failure, middle.failure with
  | None, None -> FStar.List.Tot.Properties.append_assoc earlier.files middle.files later.files
  | _, _ -> ()

private let rec scan_append (first second:list candidate)
  : Lemma (ensures scan (first @ second) == followed_by (scan first) (scan second))
          (decreases first) =
  match first with
  | [] -> ()
  | row :: later ->
    scan_append later second;
    concat_outcomes (select row) (scan later) (scan second)

(* An ineligible directory suppresses every event under it, including faults. *)
private let rec unreachable_listing (ancestors:list bytes) (tree:directory)
  : Lemma (requires not (reachable ancestors))
          (ensures scan (listing ancestors tree) == empty)
          (decreases tree) =
  match tree with
  | End | ReadFailure _ -> ()
  | SkipEntry rest | FileEntry _ _ rest -> unreachable_listing ancestors rest
  | DirectoryEntry name enter_error child rest ->
    reachable_extension ancestors name;
    let location = name :: ancestors in
    let inside = match enter_error with
      | Some error -> [AtFault location error]
      | None ->
        unreachable_listing location child;
        listing location child in
    unreachable_listing ancestors rest;
    scan_append inside (listing ancestors rest)

private let rec walk_matches_reachable_listing (ancestors:list bytes) (tree:directory)
  : Lemma (requires reachable ancestors)
          (ensures walk (L.length ancestors) (prefix_of ancestors) tree == scan (listing ancestors tree))
          (decreases tree) =
  match tree with
  | End | ReadFailure _ -> ()
  | SkipEntry rest | FileEntry _ _ rest -> walk_matches_reachable_listing ancestors rest
  | DirectoryEntry name enter_error child rest ->
    reachable_extension ancestors name;
    let location = name :: ancestors in
    let inside = match enter_error with
      | Some error -> [AtFault location error]
      | None ->
        if reachable location then walk_matches_reachable_listing location child
        else unreachable_listing location child;
        listing location child in
    walk_matches_reachable_listing ancestors rest;
    scan_append inside (listing ancestors rest)

let walk_matches_listing (tree:directory)
  : Lemma (walk 0 S.empty tree == scan (listing [] tree)) =
  walk_matches_reachable_listing [] tree

let request_target (file:file_report) : H.bytes = S.cons H.slash file.key

let accessible (file:file_report) : prop =
  let target = request_target file in
  H.path_of target == target /\ H.path_ok target /\ H.key_of target == file.key

private let origin_prefix (p:H.bytes) : prop =
  S.length p > 0 /\
  (forall (i:nat{i < S.length p}). H.check_at p i /\ S.index p i <> H.qmark)

private let last_is (p:H.bytes) (c:H.byte) : prop =
  S.length p > 0 /\ S.index p (S.length p - 1) == c

private let with_name (p:H.bytes) (name:bytes)
  : Lemma (requires origin_prefix p /\ last_is p H.slash /\ admitted name)
          (ensures origin_prefix (extend p name) /\
                   ~ (last_is (extend p name) H.slash)) =
  let suffix = S.seq_of_list name in
  let full = extend p name in
  H.forall_index H.is_seg_char name;
  let check (i:nat{i < S.length full})
    : Lemma (H.check_at full i /\ S.index full i <> H.qmark) =
    if i < S.length p then ()
    else begin
      let j = i - S.length p in
      S.lemma_seq_of_list_index name j;
      assert (H.is_seg_char (S.index full i));
      if j = 0 then assert (S.index full i <> H.dot)
      else begin
        S.lemma_seq_of_list_index name (j - 1);
        assert (H.is_seg_char (S.index full (i - 1)))
      end
    end in
  FStar.Classical.forall_intro check;
  S.lemma_seq_of_list_index name (S.length suffix - 1)

private let with_slash (p:H.bytes)
  : Lemma (requires origin_prefix p /\ ~ (last_is p H.slash))
          (ensures origin_prefix (S.append p (S.create 1 H.slash)) /\
                   last_is (S.append p (S.create 1 H.slash)) H.slash) =
  let full = S.append p (S.create 1 H.slash) in
  let check (i:nat{i < S.length full})
    : Lemma (H.check_at full i /\ S.index full i <> H.qmark) = () in
  FStar.Classical.forall_intro check

private let rec reachable_origin (ancestors:list bytes)
  : Lemma (requires reachable ancestors)
          (ensures origin_prefix (S.cons H.slash (prefix_of ancestors)) /\
                   last_is (S.cons H.slash (prefix_of ancestors)) H.slash)
          (decreases ancestors) =
  match ancestors with
  | [] ->
    let root = S.cons H.slash S.empty in
    let check (i:nat{i < S.length root}) : Lemma (H.check_at root i /\ S.index root i <> H.qmark) = () in
    FStar.Classical.forall_intro check
  | name :: parent ->
    reachable_extension parent name;
    reachable_origin parent;
    let p = prefix_of parent in
    S.append_assoc (S.create 1 H.slash) p (S.seq_of_list name);
    S.append_assoc (S.create 1 H.slash) (extend p name) (S.create 1 H.slash);
    with_name (S.cons H.slash p) name;
    with_slash (extend (S.cons H.slash p) name)

private let rec origin_accepted (p:H.bytes) (i:nat{i <= S.length p})
  : Lemma (requires origin_prefix p)
          (ensures H.ok_from p i /\ H.qpos_from p i == S.length p)
          (decreases (S.length p - i)) =
  if i < S.length p then origin_accepted p (i + 1)

private let reachable_file_accessible (ancestors:list bytes) (name:bytes) (descriptor size:nat)
  : Lemma (requires reachable ancestors /\ admitted name /\ key_fits (prefix_of ancestors) name)
          (ensures accessible { descriptor; size; key = extend (prefix_of ancestors) name }) =
  reachable_origin ancestors;
  let prefix = prefix_of ancestors in
  let key = extend prefix name in
  let target = S.cons H.slash key in
  S.append_assoc (S.create 1 H.slash) prefix (S.seq_of_list name);
  with_name (S.cons H.slash prefix) name;
  origin_accepted target 0;
  let path = H.path_of target in
  let body = S.slice target 1 (S.length target) in
  S.lemma_eq_intro path target;
  S.lemma_eq_elim path target;
  S.lemma_eq_intro body key;
  S.lemma_eq_elim body key

private let rec scan_accessible (rows:list candidate)
  : Lemma (ensures forall (file:file_report). L.memP file (scan rows).files ==> accessible file)
          (decreases rows) =
  match rows with
  | [] -> ()
  | row :: rest ->
    scan_accessible rest;
    (match row with
    | AtFile ancestors name (OpenRegular descriptor size _) ->
      if reachable ancestors && admitted name && key_fits (prefix_of ancestors) name then
        reachable_file_accessible ancestors name descriptor size
    | _ -> ());
    FStar.List.Tot.Properties.append_memP_forall (select row).files (scan rest).files

let walk_files_accessible (tree:directory)
  : Lemma (forall (file:file_report). L.memP file (walk 0 S.empty tree).files ==> accessible file) =
  walk_matches_listing tree;
  scan_accessible (listing [] tree)
