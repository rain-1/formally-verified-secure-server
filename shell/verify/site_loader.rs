// Kani proofs of the site snapshot loader.
//
// The tree model: a root with up to two entries, the first of which can be a
// directory with one entry. Every entry has a symbolic one-byte name, the file
// type that fstatat reports, an open result, the type of the opened
// descriptor, and zero or one byte of content. Readdir and read failures are
// symbolic too. The properties are stated against the tree and do not reuse
// the loader's traversal.
//
// The loader is generic over the error type, so the production `io::Error`
// conversions are outside the tree model.

use super::*;

const NODES: usize = 4;
// Node 0 is the root. Nodes 1 and 2 are its entries; node 3 belongs to node 1.
const PARENT: [usize; NODES] = [0, 0, 0, 1];
const FIRST_CHILD: [usize; NODES] = [1, 3, NODES, NODES];
const MAX_CHILDREN: [usize; NODES] = [2, 1, 0, 0];
// Each node's position in its parent's listing.
const CHILD_INDEX: [usize; NODES] = [0, 0, 1, 0];

#[derive(Clone, Copy)]
struct Node {
    name: u8,
    // File type that fstatat(AT_SYMLINK_NOFOLLOW) reports.
    kind: Option<libc::mode_t>,
    // Whether openat(O_NOFOLLOW) succeeds.
    opens: bool,
    // Whether the opened descriptor is a regular file. A replacement between
    // fstatat and openat can make this differ from `kind`.
    opened_regular: bool,
    body: u8,
    body_len: usize,
    read_fails: bool,
    enter_fails: bool,
    metadata_fails: bool,
    // If set, the directory stream fails after returning `readdir_fail_at` names.
    readdir_fails: bool,
    readdir_fail_at: usize,
    child_count: usize,
}

type Nodes = [Node; NODES];

fn child(node: usize, i: usize) -> usize {
    FIRST_CHILD[node] + i
}

fn any_node(max_children: usize) -> Node {
    let body_len: usize = kani::any();
    kani::assume(body_len <= 1);
    let kind: libc::mode_t = kani::any();
    kani::assume(
        (kind == libc::S_IFDIR)
            | (kind == libc::S_IFREG)
            | (kind == libc::S_IFLNK)
            | (kind == libc::S_IFIFO),
    );
    let child_count: usize = kani::any();
    kani::assume((child_count <= max_children) & ((kind == libc::S_IFDIR) | (child_count == 0)));
    let readdir_fail_at: usize = kani::any();
    kani::assume(readdir_fail_at <= child_count);
    Node {
        name: kani::any(),
        kind: Some(kind),
        opens: kani::any(),
        opened_regular: kani::any(),
        body: kani::any(),
        body_len,
        read_fails: kani::any(),
        enter_fails: false,
        metadata_fails: false,
        readdir_fails: kani::any(),
        readdir_fail_at,
        child_count,
    }
}

/// A symbolic tree. Names within one directory are distinct, as readdir
/// returns each entry once.
fn any_tree() -> Nodes {
    let mut root = any_node(MAX_CHILDREN[0]);
    root.kind = Some(libc::S_IFDIR);
    let nodes = [root, any_node(MAX_CHILDREN[1]), any_node(0), any_node(0)];
    kani::assume((nodes[0].child_count != 2) | (nodes[1].name != nodes[2].name));
    nodes
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum ModelError {
    Enter(usize),
    ReadDirectory(usize),
    Open(usize),
    Metadata(usize),
    ReadFile(usize),
    Snapshot,
}

impl From<SnapshotError> for ModelError {
    fn from(_: SnapshotError) -> Self {
        ModelError::Snapshot
    }
}

struct ModelDir<'a, const REGULAR_ENTRIES: bool = false> {
    tree: &'a Nodes,
    node: usize,
    position: usize,
}

struct ModelName {
    node: usize,
    name: [u8; 1],
}

struct ModelEntry<'a> {
    tree: &'a Nodes,
    node: usize,
}

impl<'a, const REGULAR_ENTRIES: bool> Tree for ModelDir<'a, REGULAR_ENTRIES> {
    type Name = ModelName;
    type Entry = ModelEntry<'a>;
    type Error = ModelError;

    fn name_bytes(name: &ModelName) -> &[u8] {
        &name.name
    }

    fn descriptor(entry: &ModelEntry) -> RawFd {
        entry.node as RawFd
    }

    fn enter(entry: ModelEntry<'a>) -> Result<Self, ModelError> {
        if entry.tree[entry.node].enter_fails {
            return Err(ModelError::Enter(entry.node));
        }
        Ok(Self {
            tree: entry.tree,
            node: entry.node,
            position: 0,
        })
    }

    fn next(&mut self) -> Result<Option<ModelName>, ModelError> {
        let node = &self.tree[self.node];
        if node.readdir_fails && node.readdir_fail_at == self.position {
            return Err(ModelError::ReadDirectory(self.node));
        }
        if self.position == node.child_count {
            return Ok(None);
        }
        let c = child(self.node, self.position);
        self.position += 1;
        Ok(Some(ModelName {
            node: c,
            name: [self.tree[c].name],
        }))
    }

    fn kind(&self, name: &ModelName) -> Option<libc::mode_t> {
        if REGULAR_ENTRIES {
            Some(libc::S_IFREG)
        } else {
            self.tree[name.node].kind
        }
    }

    fn open(&self, name: &ModelName, directory: bool) -> Result<ModelEntry<'a>, ModelError> {
        let node = &self.tree[name.node];
        // O_DIRECTORY fails unless the object is still a directory.
        if !node.opens || (directory && node.opened_regular) {
            return Err(ModelError::Open(name.node));
        }
        Ok(ModelEntry {
            tree: self.tree,
            node: name.node,
        })
    }

    fn regular_len(entry: &ModelEntry) -> Result<Option<u64>, ModelError> {
        let node = &entry.tree[entry.node];
        if node.metadata_fails {
            return Err(ModelError::Metadata(entry.node));
        }
        Ok(node.opened_regular.then_some(node.body_len as u64))
    }

    fn read_exact(entry: &mut ModelEntry, body: &mut [u8]) -> Result<(), ModelError> {
        let node = &entry.tree[entry.node];
        assert_eq!(body.len(), node.body_len);
        if node.body_len == 1 {
            body[0] = node.body;
        }
        if node.read_fails {
            Err(ModelError::ReadFile(entry.node))
        } else {
            Ok(())
        }
    }
}

/// The admissibility rule for one-byte segments, the only names the tree model
/// produces. A dot is also permitted after an admissible first byte.
fn admits(name: u8) -> bool {
    (name.wrapping_sub(b'a') < 26)
        | (name.wrapping_sub(b'A') < 26)
        | (name.wrapping_sub(b'0') < 10)
        | (name == b'_')
        | (name == b'~')
        | (name == b'-')
}

#[kani::proof]
#[kani::unwind(3)]
fn one_byte_admissibility_is_exact() {
    let name: u8 = kani::any();
    assert_eq!(admissible(&[name]), admits(name));
    assert_eq!(admissible(&[b'a', name]), admits(name) || name == b'.');
}

/// Whether readdir of the parent returns this entry.
fn listed(t: &Nodes, n: usize) -> bool {
    CHILD_INDEX[n] < t[PARENT[n]].child_count
}

/// A directory the loader descends into: the root, or a listed entry that is
/// admissible, a directory to fstatat, and opened as a directory.
fn entered(t: &Nodes, n: usize) -> bool {
    let node = &t[n];
    (n == 0)
        | (listed(t, n)
            & admits(node.name)
            & (node.kind == Some(libc::S_IFDIR))
            & node.opens
            & !node.opened_regular)
}

/// A file the snapshot must contain: listed in a directory the loader entered,
/// admissible, and regular to both fstatat and the opened descriptor.
fn served(t: &Nodes, n: usize) -> bool {
    let node = &t[n];
    (n != 0)
        & listed(t, n)
        & entered(t, PARENT[n])
        & admits(node.name)
        & (node.kind == Some(libc::S_IFREG))
        & node.opens
        & node.opened_regular
}

/// Every directory stream the walk reads to the end succeeds.
fn streams_succeed(t: &Nodes) -> bool {
    !t[0].readdir_fails
        & (!entered(t, 1) | !t[1].readdir_fails)
        & (!entered(t, 2) | !t[2].readdir_fails)
        & (!(entered(t, 1) & entered(t, 3)) | !t[3].readdir_fails)
}

fn before_stream_fault(node: &Node, position: usize) -> bool {
    !node.readdir_fails | (position < node.readdir_fail_at)
}

/// Whether the file is reached before any failed stream in traversal order.
fn reported(t: &Nodes, n: usize) -> bool {
    let first_subtree_succeeds =
        !entered(t, 1) | (!t[1].readdir_fails & (!entered(t, 3) | !t[3].readdir_fails));
    let reached = match n {
        1 => before_stream_fault(&t[0], 0),
        2 => before_stream_fault(&t[0], 1) & first_subtree_succeeds,
        3 => before_stream_fault(&t[0], 0) & before_stream_fault(&t[1], 0),
        _ => false,
    };
    served(t, n) & reached
}

/// Each callback receives the opened descriptor, key, and size of the file
/// reached in the directory listing, including when a stream fails later.
#[kani::proof]
#[kani::unwind(3)]
fn walk_reports_the_snapshot_files() {
    assert_eq!(libc::S_IFDIR, 16384);
    assert_eq!(libc::S_IFREG, 32768);
    let t = any_tree();
    let mut found = [false; NODES];
    let result = walk::<ModelDir, _>(
        ModelEntry { tree: &t, node: 0 },
        // The longest key in the model is three bytes. The walk reserves one
        // extra byte for a trailing directory separator.
        &mut [0; 4],
        0,
        0,
        &mut |_| {},
        &mut |file: &mut ModelEntry, key: &[u8], size: u64, _| {
            let n = file.node;
            assert!(reported(&t, n));
            if n == 3 {
                assert_eq!(key.len(), 3);
                assert_eq!(key[0], t[1].name);
                assert_eq!(key[1], b'/');
                assert_eq!(key[2], t[3].name);
            } else {
                assert_eq!(key.len(), 1);
                assert_eq!(key[0], t[n].name);
            }
            assert_eq!(size, t[n].body_len as u64);
            assert!(!found[n]);
            assert!(n == 2 || !found[2]);
            found[n] = true;
            Ok(())
        },
    );
    assert_eq!(result.is_ok(), streams_succeed(&t));
    assert_eq!(found[1], reported(&t, 1));
    assert_eq!(found[2], reported(&t, 2));
    assert_eq!(found[3], reported(&t, 3));
}

/// Every accepted segment fits with room for a separator, even when the word
/// size would otherwise cause an overflow in the length calculation.
#[kani::proof]
fn segment_end_respects_key_capacity() {
    assert_eq!(KEY_LIMIT, 1024);
    let prefix_len: usize = kani::any();
    let segment_len: usize = kani::any();
    let capacity: usize = kani::any();
    let total = prefix_len as u128 + segment_len as u128;
    assert_eq!(
        segment_end(prefix_len, segment_len, capacity).map(|end| end as u128),
        (total < capacity as u128).then_some(total)
    );
}

fn empty_regular_file(name: u8) -> Node {
    Node {
        name,
        kind: Some(libc::S_IFREG),
        opens: true,
        opened_regular: true,
        body: 0,
        body_len: 0,
        read_fails: false,
        enter_fails: false,
        metadata_fails: false,
        readdir_fails: false,
        readdir_fail_at: 0,
        child_count: 0,
    }
}

/// Starting from any directory depth, a walk that has one admissible regular
/// file and room for its key visits the file exactly once within the limit.
#[kani::proof]
#[kani::unwind(2)]
fn walk_respects_depth_limit() {
    let file = empty_regular_file(b'a');
    let dir = Node {
        kind: Some(libc::S_IFDIR),
        opened_regular: false,
        child_count: 1,
        ..file
    };
    let tree = [dir, file, file, file];
    let depth: usize = kani::any();
    let mut seen = false;
    let result = walk::<ModelDir, _>(
        ModelEntry {
            tree: &tree,
            node: 0,
        },
        &mut [0; 2],
        0,
        depth,
        &mut |_| {},
        &mut |file, key, _, _| {
            assert!(!seen);
            assert_eq!(file.node, 1);
            assert_eq!(key.len(), 1);
            assert_eq!(key[0], b'a');
            seen = true;
            Ok(())
        },
    );
    assert!(result.is_ok());
    assert_eq!(seen, depth <= 16);
}

/// The first failed entered stream, opened-file stat, or callback determines
/// the whole result. Failures from skipped lookups or opens are ignored.
#[kani::proof]
#[kani::unwind(3)]
fn walk_propagates_the_first_fault() {
    let root = Node {
        kind: Some(libc::S_IFDIR),
        opened_regular: false,
        child_count: 2,
        enter_fails: kani::any(),
        readdir_fails: kani::any(),
        readdir_fail_at: kani::any_where(|at: &usize| *at <= 2),
        ..empty_regular_file(b'r')
    };
    let first = Node {
        kind: kani::any(),
        opens: kani::any(),
        opened_regular: kani::any(),
        enter_fails: kani::any(),
        readdir_fails: kani::any(),
        metadata_fails: kani::any(),
        read_fails: kani::any(),
        ..empty_regular_file(b'a')
    };
    let last = empty_regular_file(b'b');
    let tree = [root, first, last, last];
    let mut found = [false; NODES];
    let result = walk::<ModelDir, _>(
        ModelEntry {
            tree: &tree,
            node: 0,
        },
        &mut [0; 4],
        0,
        0,
        &mut |_| {},
        &mut |file, key, size, _| {
            let n = file.node;
            assert!(n == 1 || n == 2);
            assert_eq!(key.len(), 1);
            assert_eq!(key[0], tree[n].name);
            assert_eq!(size, 0);
            assert!(!found[n] && !found[2]);
            found[n] = true;
            ModelDir::<false>::read_exact(file, &mut [])
        },
    );

    let enters_first = first.kind == Some(libc::S_IFDIR) && first.opens && !first.opened_regular;
    let checks_first = first.kind == Some(libc::S_IFREG) && first.opens;
    let reports_first = checks_first && !first.metadata_fails && first.opened_regular;
    let first_fault = if enters_first && first.enter_fails {
        Some(ModelError::Enter(1))
    } else if enters_first && first.readdir_fails {
        Some(ModelError::ReadDirectory(1))
    } else if checks_first && first.metadata_fails {
        Some(ModelError::Metadata(1))
    } else if reports_first && first.read_fails {
        Some(ModelError::ReadFile(1))
    } else {
        None
    };
    let reaches_first = !root.enter_fails && before_stream_fault(&root, 0);
    let reaches_last = reaches_first && first_fault.is_none() && before_stream_fault(&root, 1);
    let expected = if root.enter_fails {
        Some(ModelError::Enter(0))
    } else if reaches_first && first_fault.is_some() {
        first_fault
    } else if root.readdir_fails {
        Some(ModelError::ReadDirectory(0))
    } else {
        None
    };
    assert_eq!(result.err(), expected);
    assert_eq!(found[1], reaches_first && reports_first);
    assert_eq!(found[2], reaches_last);
}

fn assert_key(observed: &[u8], expected: &[u8]) {
    assert_eq!(observed.len(), expected.len());
    for index in 0..expected.len() {
        assert_eq!(observed[index], expected[index]);
    }
}

/// The walk reports the descriptor operations and visits the file in that
/// same order. A failed operation leaves the prefix reported so far.
#[kani::proof]
#[kani::unwind(3)]
fn walk_reports_ordered_directory_observations() {
    let name: u8 = kani::any_where(|name: &u8| admits(*name));
    let first = Node {
        body_len: kani::any_where(|len: &usize| *len <= 1),
        body: kani::any(),
        metadata_fails: kani::any(),
        read_fails: kani::any(),
        ..empty_regular_file(name)
    };
    let root = Node {
        kind: Some(libc::S_IFDIR),
        opened_regular: false,
        child_count: 1,
        enter_fails: kani::any(),
        readdir_fails: kani::any(),
        readdir_fail_at: kani::any_where(|at: &usize| *at <= 1),
        ..empty_regular_file(b'r')
    };
    let tree = [root, first, first, first];
    let step = std::cell::Cell::new(0);
    let result = walk::<ModelDir<'_, true>, _>(
        ModelEntry {
            tree: &tree,
            node: 0,
        },
        &mut [0; 2],
        0,
        0,
        &mut |event| {
            use DirectoryObservation::*;
            use SiteObservation::Directory;
            match (step.get(), event) {
                (0, Directory(Entered(0)))
                | (3, Directory(Opened(Some(1))))
                | (6, Directory(Ended(0))) => {}
                (1, Directory(Name(observed))) => assert_key(observed, &[name]),
                (2, Directory(Kind(kind))) => assert_eq!(kind, Some(libc::S_IFREG)),
                (4, Directory(FileLength(size))) => assert_eq!(size, Some(first.body_len as u64)),
                _ => unreachable!("unexpected walk report"),
            }
            step.set(step.get() + 1);
        },
        &mut |file, key, size, _| {
            assert_eq!(step.get(), 5);
            assert_eq!(file.node, 1);
            assert_key(key, &[name]);
            assert_eq!(size, first.body_len as u64);
            step.set(6);
            ModelDir::<true>::read_exact(file, &mut [0; 1][..first.body_len])
        },
    );
    let (expected_error, expected_steps) = if root.enter_fails {
        (Some(ModelError::Enter(0)), 0)
    } else if root.readdir_fails && root.readdir_fail_at == 0 {
        (Some(ModelError::ReadDirectory(0)), 1)
    } else if first.metadata_fails {
        (Some(ModelError::Metadata(1)), 4)
    } else if first.read_fails {
        (Some(ModelError::ReadFile(1)), 6)
    } else if root.readdir_fails {
        (Some(ModelError::ReadDirectory(0)), 6)
    } else {
        (None, 7)
    };
    assert_eq!(result.err(), expected_error);
    assert_eq!(step.get(), expected_steps);
}

/// A bounded append preserves the old bytes and words, writes the new key and
/// body after them, and records their exact offsets and lengths.
#[kani::proof]
#[kani::unwind(5)]
fn append_extends_the_tiled_snapshot() {
    // The prior snapshot is empty or holds one entry with a one-byte key and a
    // body of up to one byte.
    let prior: bool = kani::any();
    let prior_key: u8 = kani::any();
    let prior_body: u8 = kani::any();
    let prior_body_len: usize = kani::any();
    kani::assume(prior_body_len <= 1);
    let mut site = Site {
        entries: Vec::new(),
        blob: Vec::new(),
    };
    if prior {
        site.blob.push(prior_key);
        if prior_body_len == 1 {
            site.blob.push(prior_body);
        }
        site.entries.extend([0, 1, 1, prior_body_len as u32]);
    }
    let old_len = site.blob.len();

    let key: [u8; 3] = kani::any();
    let key_len: usize = kani::any();
    kani::assume(key_len >= 1 && key_len <= 3);
    let mut node = any_node(0);
    node.opened_regular = true;
    let nodes = [node; NODES];
    let mut file = ModelEntry {
        tree: &nodes,
        node: 1,
    };
    let result = site.add::<ModelDir>(
        &mut file,
        &key[..key_len],
        node.body_len as u64,
        &mut |_| {},
    );
    assert_eq!(result.is_ok(), !node.read_fails);
    let (entries, blob) = site.as_parts();
    let old_entries = if prior { 4 } else { 0 };
    assert_eq!(
        entries.len(),
        old_entries + if result.is_ok() { 4 } else { 0 }
    );
    if result.is_err() {
        assert_eq!(blob.len(), old_len);
    }
    if prior {
        assert!(entries[0] == 0 && entries[1] == 1 && entries[2] == 1);
        assert_eq!(entries[3], prior_body_len as u32);
        assert_eq!(blob[0], prior_key);
        if prior_body_len == 1 {
            assert_eq!(blob[1], prior_body);
        }
    }
    if result.is_err() {
        return;
    }
    let start = entries[old_entries] as usize;
    let klen = entries[old_entries + 1] as usize;
    let body = entries[old_entries + 2] as usize;
    let size = entries[old_entries + 3] as usize;
    assert_eq!(start, old_len);
    assert_eq!(klen, key_len);
    assert_eq!(body, start + klen);
    assert_eq!(size, node.body_len);
    assert_eq!(blob.len(), body + size);
    assert_eq!(blob[start], key[0]);
    if key_len > 1 {
        assert_eq!(blob[start + 1], key[1]);
    }
    if key_len > 2 {
        assert_eq!(blob[start + 2], key[2]);
    }
    if size == 1 {
        assert_eq!(blob[body], node.body);
    }
}

/// A key path resolves only through segments the loader admits.
#[kani::proof]
#[kani::unwind(5)]
fn admissible_segments_are_routable() {
    let segment: [u8; 3] = kani::any();
    let len: usize = kani::any();
    kani::assume(len <= 3);
    let segment = &segment[..len];
    if admissible(segment) {
        assert!(len > 0 && segment[0] != b'.');
        assert!(segment.iter().all(|&b| b != b'/' && b != b'%' && b != 0));
    }
}

/// The table words are exact: no offset or length is truncated, and the body
/// ends within the snapshot limit, for every start, key length, and file size.
#[kani::proof]
fn entry_words_are_exact_and_bounded() {
    let start: usize = kani::any();
    let key_len: usize = kani::any();
    let size: u64 = kani::any();
    match entry_words(start, key_len, size) {
        Some([s, k, b, n]) => {
            assert_eq!(s as usize, start);
            assert_eq!(k as usize, key_len);
            assert_eq!(b as usize, start + key_len);
            assert_eq!(n as u64, size);
            assert!(b as u64 + n as u64 <= BLOB_LIMIT);
        }
        None => {
            assert!(start as u128 + key_len as u128 + size as u128 > BLOB_LIMIT as u128);
        }
    }
}

#[kani::proof]
fn table_length_fits_http_abi_after_each_append() {
    let current: usize = kani::any();
    let total = current as u128 + 4;
    match table_len_after_append(current) {
        Some(next) => {
            assert_eq!(next as u128, total);
            assert!(next <= u32::MAX as usize);
            if current % 4 == 0 {
                assert_eq!(next % 4, 0);
                assert_eq!(((next as u32) / 4) * 4, next as u32);
            }
        }
        None => assert!(total > u32::MAX as u128),
    }
}
