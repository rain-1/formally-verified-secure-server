module Site.Replay

module S = FStar.Seq
module L = FStar.List.Tot
module H = Http.Spec
module U32 = FStar.UInt32
module Walk = Site.Traversal
module Snap = Site.Snapshot
module Pack = Site.Pack

#set-options "--fuel 2 --ifuel 1 --z3rlimit 100"

type callback =
  | Read : descriptor:int -> key:H.bytes -> size:nat -> body:H.bytes -> callback
  | Published : descriptor:int -> words:S.seq U32.t -> key:H.bytes -> body:H.bytes -> callback
  | Finished : site:Snap.snapshot -> callback

type publication = {
  report: Walk.file_report;
  body: H.bytes;
  row: S.seq U32.t;
}

let file_of (p:publication) : Snap.file_bytes = { Snap.key = p.report.Walk.key; Snap.body = p.body }

let read_of (p:publication) : Snap.file_read = { Snap.descriptor = p.report.Walk.descriptor; Snap.contents = p.body }

let rec callbacks (publications:list publication) (loaded:Snap.snapshot)
  : Tot (events:list callback{Cons? events /\ L.last events == Finished loaded}) (decreases publications) =
  match publications with
  | [] -> [Finished loaded]
  | p :: rest ->
    let file = p.report in
    Read file.Walk.descriptor file.Walk.key file.Walk.size p.body ::
    Published file.Walk.descriptor p.row file.Walk.key p.body :: callbacks rest loaded

noextract noeq type checked_suffix (before:Snap.snapshot) (prefix:S.seq Snap.file_bytes{Snap.represents before prefix})
    (expected:list Walk.file_report)
    (input:list callback) = {
  publications: list publication;
  loaded: Snap.snapshot;
  valid: proof:unit{
    Snap.follows_reads expected (L.map read_of publications) (L.map file_of publications) /\
    (match Snap.match_reads expected (L.map read_of publications) with
     | Some files -> files == L.map file_of publications
     | None -> False) /\
    input == callbacks publications loaded /\
    Snap.represents loaded (S.append prefix (S.seq_of_list (L.map file_of publications))) /\
    (match Snap.encode_from before prefix (L.map file_of publications) with
     | Some encoded -> encoded == loaded
     | None -> False)};
}

private let rec check_suffix (before:Snap.snapshot) (prefix:S.seq Snap.file_bytes{Snap.represents before prefix})
    (expected:list Walk.file_report) (input:list callback)
  : Tot (option (checked_suffix before prefix expected input)) (decreases expected) =
  match expected, input with
  | [], [Finished loaded] ->
    if S.eq before.Snap.table loaded.Snap.table && S.eq before.Snap.blob loaded.Snap.blob then begin
      S.lemma_eq_elim before.Snap.table loaded.Snap.table;
      S.lemma_eq_elim before.Snap.blob loaded.Snap.blob;
      assert (expected == []);
      Snap.match_no_reads ();
      Snap.encode_no_remaining_files before prefix;
      assert (L.map read_of [] == [] /\ L.map file_of [] == []);
      Some { publications = []; loaded; valid = () }
    end else None
  | report :: later, Read fd key size body :: Published published_fd words published_key published_body :: rest ->
    if fd <> report.Walk.descriptor || size <> report.Walk.size || size <> S.length body ||
       published_fd <> fd || not (S.eq key report.Walk.key) ||
       not (S.eq published_key key) || not (S.eq published_body body) then None
    else begin
      let file = { Snap.key = key; Snap.body = body } in
      if not (Snap.append_fits before file) then None
      else begin
        let row = Pack.row_words (S.length before.Snap.blob) (S.length key) (S.length body) in
        if not (S.eq words row) then None
        else begin
          S.lemma_eq_elim key report.Walk.key;
          S.lemma_eq_elim published_key key;
          S.lemma_eq_elim published_body body;
          Snap.append_represents before prefix file;
          let prefix' = S.append prefix (S.create 1 file) in
          match check_suffix (Snap.append before file) prefix' later rest with
          | None -> None
          | Some next ->
            let current = { report; body; row = words } in
            let tail = S.seq_of_list (L.map file_of next.publications) in
            Snap.prepend_read report (read_of current) (file_of current)
              later (L.map read_of next.publications) (L.map file_of next.publications);
            S.append_assoc prefix (S.create 1 file) tail;
            Some { publications = current :: next.publications; loaded = next.loaded; valid = () }
        end
      end
    end
  | _, _ -> None

noextract noeq type checked_load (tree:Walk.directory) (input:list callback) = {
  traversal_succeeded: proof:unit{(Walk.scan (Walk.listing [] tree)).Walk.failure == None};
  replay: checked_suffix Snap.empty S.empty (Walk.scan (Walk.listing [] tree)).Walk.files input;
}

let check_load (tree:Walk.directory) (input:list callback) : Tot (option (checked_load tree input)) =
  Walk.walk_matches_listing tree;
  let expected = Walk.walk 0 S.empty tree in
  match expected.Walk.failure with
  | Some _ -> None
  | None ->
    match check_suffix Snap.empty S.empty expected.Walk.files input with
    | None -> None
    | Some replay -> Some { traversal_succeeded = (); replay }

(* A server startup report can reuse this certificate only for the very same
   table and blob, after the complete startup callback stream was checked. *)
let check_started_site (tree:Walk.directory) (input:list callback) (site:Snap.snapshot)
  : Tot (option (checked:checked_load tree input{checked.replay.loaded == site /\
      (match Snap.install tree (L.map read_of checked.replay.publications) with
       | Some installed -> installed == site
       | None -> False) /\
      Snap.represents site (S.seq_of_list (L.map file_of checked.replay.publications))})) =
  match check_load tree input with
  | None -> None
  | Some checked ->
    let loaded = checked.replay.loaded in
    if S.eq site.Snap.table loaded.Snap.table && S.eq site.Snap.blob loaded.Snap.blob then begin
      S.lemma_eq_elim site.Snap.table loaded.Snap.table;
      S.lemma_eq_elim site.Snap.blob loaded.Snap.blob;
      let publications = checked.replay.publications in
      Walk.walk_matches_listing tree;
      S.append_empty_l (S.seq_of_list (L.map file_of publications));
      Some checked
    end else None

(* An exact trace uses the modeled row at each step and completes with the
   final append result. Every such trace is accepted by the checker. *)
noextract noeq type exact_publications : Snap.snapshot -> list Walk.file_report -> list publication -> Snap.snapshot -> Type0 =
  | Complete : before:Snap.snapshot -> exact_publications before [] [] before
  | Commit : before:Snap.snapshot -> report:Walk.file_report ->
      body:H.bytes{S.length body == report.Walk.size /\ Snap.append_fits before {Snap.key = report.Walk.key; Snap.body = body}} ->
      reports:list Walk.file_report -> publications:list publication -> loaded:Snap.snapshot ->
      exact_publications (Snap.append before {Snap.key = report.Walk.key; Snap.body = body}) reports publications loaded ->
      exact_publications before (report :: reports)
        ({report; body; row = Pack.row_words (S.length before.Snap.blob) (S.length report.Walk.key) (S.length body)} :: publications)
        loaded

private let rec checks_exact_suffix (#before:Snap.snapshot) (prefix:S.seq Snap.file_bytes{Snap.represents before prefix})
    (#expected:list Walk.file_report) (#publications:list publication) (#loaded:Snap.snapshot)
    (trace:exact_publications before expected publications loaded)
  : Lemma (ensures
      (match check_suffix before prefix expected (callbacks publications loaded) with
       | Some checked -> checked.loaded == loaded
       | None -> False)) (decreases trace) =
  match trace with
  | Complete _ ->
    S.lemma_eq_refl before.Snap.table before.Snap.table;
    S.lemma_eq_refl before.Snap.blob before.Snap.blob
  | Commit _ report body _ _ _ rest ->
    let key = report.Walk.key in
    let file = {Snap.key = key; Snap.body = body} in
    let row = Pack.row_words (S.length before.Snap.blob) (S.length key) (S.length body) in
    S.lemma_eq_refl key key;
    S.lemma_eq_refl body body;
    S.lemma_eq_refl row row;
    Snap.append_represents before prefix file;
    checks_exact_suffix (S.append prefix (S.create 1 file)) rest

let accepts_exact_startup (tree:Walk.directory) (publications:list publication) (loaded:Snap.snapshot)
    (trace:exact_publications Snap.empty (Walk.walk 0 S.empty tree).Walk.files publications loaded)
  : Lemma (requires (Walk.walk 0 S.empty tree).Walk.failure == None)
          (ensures Some? (check_started_site tree (callbacks publications loaded) loaded)) =
  checks_exact_suffix S.empty trace;
  S.lemma_eq_refl loaded.Snap.table loaded.Snap.table;
  S.lemma_eq_refl loaded.Snap.blob loaded.Snap.blob
