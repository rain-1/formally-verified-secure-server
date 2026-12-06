module Site.DirectoryReplay

module L = FStar.List.Tot
module S = FStar.Seq
module H = Http.Spec
module U32 = FStar.UInt32
module Walk = Site.Traversal
module Snap = Site.Snapshot
module Replay = Site.Replay
open FStar.List.Tot

#set-options "--fuel 2 --ifuel 1 --z3rlimit 100"

type observation =
  | Entered of int
  | Name of H.bytes
  | Kind of (option U32.t)
  | Opened of (option int)
  | FileLength of (option nat)
  | Ended of int
  | Snapshot of Replay.callback

(* fstatat reports the Linux file-type bits, with other bits masked off. *)
private let directory_kind : option U32.t = Some 16384ul
private let regular_kind : option U32.t = Some 32768ul

private let eligible (prefix name:H.bytes) : bool =
  let segment = S.seq_to_list name in
  Walk.admitted segment && Walk.key_fits prefix segment

(* A derivation accounts for every consumed event, including entries that
   were skipped and directories whose depth prevented a stream from opening. *)
noextract noeq type directory_trace : int -> H.bytes -> nat -> list observation -> Walk.directory -> Type0 =
  | EOF : fd:int -> prefix:H.bytes -> depth:nat ->
      directory_trace fd prefix depth [Ended fd] Walk.End
  | RejectedName : fd:int -> prefix:H.bytes -> depth:nat -> name:H.bytes{not (eligible prefix name)} ->
      #rest:list observation -> #tree:Walk.directory -> directory_trace fd prefix depth rest tree ->
      directory_trace fd prefix depth (Name name :: rest) (Walk.SkipEntry tree)
  | RejectedKind : fd:int -> prefix:H.bytes -> depth:nat -> name:H.bytes{eligible prefix name} ->
      kind:option U32.t{kind <> directory_kind /\ kind <> regular_kind} ->
      #rest:list observation -> #tree:Walk.directory -> directory_trace fd prefix depth rest tree ->
      directory_trace fd prefix depth (Name name :: Kind kind :: rest) (Walk.SkipEntry tree)
  | OpenFailed : fd:int -> prefix:H.bytes -> depth:nat -> name:H.bytes{eligible prefix name} ->
      kind:option U32.t{kind = directory_kind \/ kind = regular_kind} ->
      #rest:list observation -> #tree:Walk.directory -> directory_trace fd prefix depth rest tree ->
      directory_trace fd prefix depth (Name name :: Kind kind :: Opened None :: rest) (Walk.SkipEntry tree)
  | DepthLimit : fd:int -> prefix:H.bytes -> name:H.bytes{eligible prefix name} -> opened:nat ->
      #rest:list observation -> #tree:Walk.directory -> directory_trace fd prefix Walk.max_depth rest tree ->
      directory_trace fd prefix Walk.max_depth (Name name :: Kind directory_kind :: Opened (Some opened) :: rest)
        (Walk.DirectoryEntry (S.seq_to_list name) None Walk.End tree)
  | Descended : fd:int -> prefix:H.bytes -> depth:nat{depth < Walk.max_depth} ->
      name:H.bytes{eligible prefix name} -> opened:nat ->
      #inside:list observation -> #child:Walk.directory ->
      directory_trace opened (Walk.descend prefix (S.seq_to_list name)) (depth + 1) inside child ->
      #rest:list observation -> #tree:Walk.directory -> directory_trace fd prefix depth rest tree ->
      directory_trace fd prefix depth
        (([Name name; Kind directory_kind; Opened (Some opened)] @ [Entered opened] @ inside) @ rest)
        (Walk.DirectoryEntry (S.seq_to_list name) None child tree)
  | ReplacedFile : fd:int -> prefix:H.bytes -> depth:nat -> name:H.bytes{eligible prefix name} -> opened:nat ->
      #rest:list observation -> #tree:Walk.directory -> directory_trace fd prefix depth rest tree ->
      directory_trace fd prefix depth ([Name name; Kind regular_kind; Opened (Some opened)] @ [FileLength None] @ rest)
        (Walk.FileEntry (S.seq_to_list name) Walk.Replaced tree)
  | ReadFile : fd:int -> prefix:H.bytes -> depth:nat -> name:H.bytes{eligible prefix name} -> opened:nat -> size:nat ->
      read:Replay.callback{Replay.Read? read} -> published:Replay.callback{Replay.Published? published} ->
      #rest:list observation -> #tree:Walk.directory -> directory_trace fd prefix depth rest tree ->
      directory_trace fd prefix depth
        (([Name name; Kind regular_kind; Opened (Some opened)] @ [FileLength (Some size); Snapshot read; Snapshot published]) @ rest)
        (Walk.FileEntry (S.seq_to_list name) (Walk.OpenRegular opened size None) tree)

noextract noeq type parsed_prefix (descriptor:int) (prefix:H.bytes) (depth:nat) (input:list observation) = {
  tree: Walk.directory;
  consumed: list observation;
  remaining: list observation;
  trace: directory_trace descriptor prefix depth consumed tree;
  checked: proof:unit{input == consumed @ remaining /\ L.length remaining < L.length input};
}

(* Consume an entire directory stream through its EOF. Every accepted name
   accounts for the type lookup and the applicable open, stat, and read. *)
#push-options "--fuel 5 --ifuel 2 --z3rlimit 300"
private let rec parse_entries (descriptor:int) (prefix:H.bytes) (depth:nat{depth <= Walk.max_depth})
    (input:list observation) : Tot (option (parsed_prefix descriptor prefix depth input)) (decreases (L.length input)) =
  let continue (head:list observation) (tail:list observation{
        input == head @ tail /\ L.length tail < L.length input})
      (prepend:Walk.directory -> Walk.directory)
      (derive:(rest:list observation) -> (subtree:Walk.directory) -> directory_trace descriptor prefix depth rest subtree ->
        Tot (directory_trace descriptor prefix depth (head @ rest) (prepend subtree)))
      : Tot (option (parsed_prefix descriptor prefix depth input)) =
    match parse_entries descriptor prefix depth tail with
    | None -> None
    | Some rest ->
      L.append_assoc head rest.consumed rest.remaining;
      Some {tree = prepend rest.tree; consumed = head @ rest.consumed; remaining = rest.remaining;
            trace = derive rest.consumed rest.tree rest.trace; checked = ()} in
  match input with
  | Ended fd :: tail ->
    if fd = descriptor then Some {tree = Walk.End; consumed = [Ended fd]; remaining = tail;
                                  trace = EOF descriptor prefix depth; checked = ()}
    else None
  | Name name :: tail ->
    let segment = S.seq_to_list name in
    if not (eligible prefix name) then
      continue [Name name] tail Walk.SkipEntry (fun _ _ t -> RejectedName descriptor prefix depth name t)
    else begin
      match tail with
      | Kind kind :: after_kind ->
        if kind <> directory_kind && kind <> regular_kind then
          continue [Name name; Kind kind] after_kind Walk.SkipEntry (fun _ _ t -> RejectedKind descriptor prefix depth name kind t)
        else begin
          match after_kind with
          | Opened None :: after_open ->
            continue [Name name; Kind kind; Opened None] after_open Walk.SkipEntry
              (fun _ _ t -> OpenFailed descriptor prefix depth name kind t)
          | Opened (Some child_fd) :: after_open ->
            let opening = [Name name; Kind kind; Opened (Some child_fd)] in
            if child_fd < 0 then None
            else if kind = directory_kind then begin
              if depth = Walk.max_depth then
                continue opening after_open (fun rest -> Walk.DirectoryEntry segment None Walk.End rest)
                  (fun _ _ t -> DepthLimit descriptor prefix name child_fd t)
              else begin
                match after_open with
                | Entered entered_fd :: inside ->
                  if entered_fd <> child_fd then None
                  else (match parse_entries child_fd (Walk.descend prefix segment) (depth + 1) inside with
                   | None -> None
                   | Some child ->
                     let head = opening @ [Entered entered_fd] @ child.consumed in
                     L.append_assoc opening [Entered entered_fd] inside;
                     L.append_assoc [Entered entered_fd] child.consumed child.remaining;
                     L.append_assoc opening ([Entered entered_fd] @ child.consumed) child.remaining;
                     continue head child.remaining (fun rest -> Walk.DirectoryEntry segment None child.tree rest)
                       (fun _ _ t -> Descended descriptor prefix depth name child_fd child.trace t))
                | _ -> None
              end
            end else begin
              match after_open with
              | FileLength None :: rest ->
                continue (opening @ [FileLength None]) rest (fun tail -> Walk.FileEntry segment Walk.Replaced tail)
                  (fun _ _ t -> ReplacedFile descriptor prefix depth name child_fd t)
              | FileLength (Some size) :: Snapshot (Replay.Read fd key offered body) ::
                  Snapshot (Replay.Published published_fd row published_key published_body) :: rest ->
                let reads = [FileLength (Some size); Snapshot (Replay.Read fd key offered body);
                  Snapshot (Replay.Published published_fd row published_key published_body)] in
                let head = opening @ reads in
                L.append_assoc opening reads rest;
                L.append_length head rest;
                continue head rest (fun tail -> Walk.FileEntry segment (Walk.OpenRegular child_fd size None) tail)
                  (fun _ _ t -> ReadFile descriptor prefix depth name child_fd size (Replay.Read fd key offered body)
                    (Replay.Published published_fd row published_key published_body) t)
              | _ -> None
            end
          | _ -> None
        end
      | _ -> None
    end
  | _ -> None
#pop-options

let rec snapshot_callbacks (input:list observation) : Tot (list Replay.callback) (decreases input) =
  match input with
  | [] -> []
  | Snapshot event :: rest -> event :: snapshot_callbacks rest
  | _ :: rest -> snapshot_callbacks rest

private let rec snapshot_callbacks_append (prior suffix:list observation)
  : Lemma (ensures snapshot_callbacks (prior @ suffix) == snapshot_callbacks prior @ snapshot_callbacks suffix)
    (decreases prior) =
  match prior with
  | [] -> ()
  | _ :: rest -> snapshot_callbacks_append rest suffix

noextract noeq type checked_startup (input:list observation) (site:Snap.snapshot) = {
  root_descriptor: int;
  tree: Walk.directory;
  directory_callbacks: list observation;
  completed: reported:Snap.snapshot{reported == site};
  syntax: proof:unit{input == Entered root_descriptor :: (directory_callbacks @ [Snapshot (Replay.Finished completed)])};
  directory: directory_trace root_descriptor S.empty 0 directory_callbacks tree;
  checked: load:Replay.checked_load tree (snapshot_callbacks input){
    load.replay.loaded == site /\
    (match Snap.install tree (L.map Replay.read_of load.replay.publications) with
     | Some installed -> installed == site
     | None -> False) /\
    Snap.represents site (S.seq_of_list (L.map Replay.file_of load.replay.publications))};
}

let check_started_site (input:list observation) (site:Snap.snapshot) : Tot (option (checked_startup input site)) =
  match input with
  | Entered fd :: rest ->
    if fd < 0 then None
    else (match parse_entries fd S.empty 0 rest with
     | Some parsed ->
       (match parsed.remaining with
        | [Snapshot (Replay.Finished completed)] ->
          (match Replay.check_started_site parsed.tree (snapshot_callbacks input) site with
           | None -> None
           | Some checked ->
             snapshot_callbacks_append parsed.consumed [Snapshot (Replay.Finished completed)];
             L.lemma_append_last (snapshot_callbacks parsed.consumed) [Replay.Finished completed];
             assert (L.last (snapshot_callbacks input) == Replay.Finished completed);
             Some {root_descriptor = fd; tree = parsed.tree;
                   directory_callbacks = parsed.consumed; completed; syntax = ();
                   directory = parsed.trace; checked})
        | _ -> None)
     | None -> None)
  | _ -> None

private let parses_as (fd:int) (prefix:H.bytes) (depth:nat{depth <= Walk.max_depth})
    (events tail:list observation) (tree:Walk.directory) : prop =
  match parse_entries fd prefix depth (events @ tail) with
  | Some parsed -> parsed.consumed == events /\ parsed.remaining == tail /\ parsed.tree == tree
  | None -> False

(* Each constructor gives the parser the next observation and the exact
   remainder for its recursive call. *)
#push-options "--fuel 7 --ifuel 2 --z3rlimit 200 --split_queries always"
private let rec parses_directory (#fd:int) (#prefix:H.bytes) (#depth:nat{depth <= Walk.max_depth})
    (#events:list observation) (#tree:Walk.directory) (trace:directory_trace fd prefix depth events tree)
    (tail:list observation)
  : Lemma (ensures (parses_as fd prefix depth events tail tree)) (decreases trace) =
  match trace with
  | EOF _ _ _ -> assert_spinoff (parses_as fd prefix depth events tail tree)
  | RejectedName _ _ _ _ rest ->
    parses_directory rest tail;
    assert_spinoff (parses_as fd prefix depth events tail tree)
  | RejectedKind _ _ _ _ _ rest ->
    parses_directory rest tail;
    assert_spinoff (parses_as fd prefix depth events tail tree)
  | OpenFailed _ _ _ _ _ rest ->
    parses_directory rest tail;
    assert_spinoff (parses_as fd prefix depth events tail tree)
  | DepthLimit _ _ _ _ rest ->
    parses_directory rest tail;
    assert_spinoff (parses_as fd prefix depth events tail tree)
  | Descended _ _ _ name opened #inside #_ child #outside #_ rest ->
    let opening = [Name name; Kind directory_kind; Opened (Some opened); Entered opened] in
    L.append_assoc [Name name; Kind directory_kind; Opened (Some opened)] [Entered opened] inside;
    L.append_assoc opening inside outside;
    L.append_assoc opening (inside @ outside) tail;
    L.append_assoc inside outside tail;
    parses_directory child (outside @ tail);
    parses_directory rest tail;
    assert_spinoff (parses_as fd prefix depth events tail tree)
  | ReplacedFile _ _ _ name opened #rest_events #_ rest ->
    L.append_assoc ([Name name; Kind regular_kind; Opened (Some opened)] @ [FileLength None]) rest_events tail;
    parses_directory rest tail;
    assert_spinoff (parses_as fd prefix depth events tail tree)
  | ReadFile _ _ _ name opened size read published #rest_events #_ rest ->
    L.append_assoc
      ([Name name; Kind regular_kind; Opened (Some opened)] @ [FileLength (Some size); Snapshot read; Snapshot published])
      rest_events tail;
    parses_directory rest tail;
    (match read, published with
     | Replay.Read _ _ _ _, Replay.Published _ _ _ _ -> assert_spinoff (parses_as fd prefix depth events tail tree)
     | _, _ -> assert False)
#pop-options

let accepts_exact_startup (fd:nat) (#tree:Walk.directory) (#events:list observation)
    (directory:directory_trace fd S.empty 0 events tree) (publications:list Replay.publication) (loaded:Snap.snapshot)
    (append_trace:Replay.exact_publications Snap.empty (Walk.walk 0 S.empty tree).Walk.files publications loaded)
  : Lemma
      (requires (Walk.walk 0 S.empty tree).Walk.failure == None /\
        snapshot_callbacks (Entered fd :: (events @ [Snapshot (Replay.Finished loaded)])) ==
          Replay.callbacks publications loaded)
      (ensures Some? (check_started_site (Entered fd :: (events @ [Snapshot (Replay.Finished loaded)])) loaded)) =
  parses_directory directory [Snapshot (Replay.Finished loaded)];
  Replay.accepts_exact_startup tree publications loaded append_trace
