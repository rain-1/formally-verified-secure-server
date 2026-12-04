// Kani proofs of the site snapshot loader.
//
// Proved: `entry_words` over its full input range, one append to a tiled
// snapshot, and the one-byte admissibility rule. Open: the walk proof.
// `walk_structure` and `check_walk` state it against the tree model below,
// but CBMC does not yet finish even on a concrete four-node tree, so no
// harness calls them and `make verify-shell-startup` does not claim it.
//
// The tree model: a root with up to two entries, the first of which can be a
// directory with one entry. Every entry has a symbolic one-byte name, the file
// type that fstatat reports, an open result, the type of the opened
// descriptor, and zero or one byte of content. Readdir and read failures are
// symbolic too. The properties are stated against the tree and do not reuse
// the loader's traversal.
//
// The model carries the tree by value and reports failures with a plain enum.
// The loader is generic over the error type, so the production `io::Error`
// conversions are not part of the checked program.

#![allow(dead_code)] // The open walk proof keeps its model and checks.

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
    kind: libc::mode_t,
    // Whether openat(O_NOFOLLOW) succeeds.
    opens: bool,
    // Whether the opened descriptor is a regular file. A replacement between
    // fstatat and openat can make this differ from `kind`.
    opened_regular: bool,
    body: u8,
    body_len: usize,
    read_fails: bool,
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
        (kind == libc::S_IFDIR) | (kind == libc::S_IFREG) | (kind == libc::S_IFLNK) | (kind == libc::S_IFIFO),
    );
    let child_count: usize = kani::any();
    kani::assume((child_count <= max_children) & ((kind == libc::S_IFDIR) | (child_count == 0)));
    let readdir_fail_at: usize = kani::any();
    kani::assume(readdir_fail_at <= child_count);
    Node {
        name: kani::any(),
        kind,
        opens: kani::any(),
        opened_regular: kani::any(),
        body: kani::any(),
        body_len,
        read_fails: kani::any(),
        readdir_fails: kani::any(),
        readdir_fail_at,
        child_count,
    }
}

/// A symbolic tree. Names within one directory are distinct, as readdir
/// returns each entry once.
fn any_tree() -> Nodes {
    let mut root = any_node(MAX_CHILDREN[0]);
    root.kind = libc::S_IFDIR;
    let nodes = [root, any_node(MAX_CHILDREN[1]), any_node(0), any_node(0)];
    kani::assume((nodes[0].child_count != 2) | (nodes[1].name != nodes[2].name));
    nodes
}

#[derive(Debug)]
enum ModelError {
    Fault,
    Snapshot,
}

impl From<SnapshotError> for ModelError {
    fn from(_: SnapshotError) -> Self {
        ModelError::Snapshot
    }
}

struct ModelDir {
    tree: Nodes,
    node: usize,
    position: usize,
}

struct ModelName {
    node: usize,
    name: [u8; 1],
}

struct ModelEntry {
    tree: Nodes,
    node: usize,
}

impl Tree for ModelDir {
    type Name = ModelName;
    type Entry = ModelEntry;
    type Error = ModelError;

    fn name_bytes(name: &ModelName) -> &[u8] {
        &name.name
    }

    fn enter(entry: ModelEntry) -> Result<Self, ModelError> {
        Ok(Self {
            tree: entry.tree,
            node: entry.node,
            position: 0,
        })
    }

    fn next(&mut self) -> Result<Option<ModelName>, ModelError> {
        let node = &self.tree[self.node];
        if node.readdir_fails && node.readdir_fail_at == self.position {
            return Err(ModelError::Fault);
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
        Some(self.tree[name.node].kind)
    }

    fn open(&self, name: &ModelName, directory: bool) -> Result<ModelEntry, ModelError> {
        let node = &self.tree[name.node];
        // O_DIRECTORY fails unless the object is still a directory.
        if !node.opens || (directory && node.opened_regular) {
            return Err(ModelError::Fault);
        }
        Ok(ModelEntry {
            tree: self.tree,
            node: name.node,
        })
    }

    fn regular_len(entry: &ModelEntry) -> Result<Option<u64>, ModelError> {
        let node = &entry.tree[entry.node];
        Ok(node.opened_regular.then_some(node.body_len as u64))
    }

    fn read_exact(entry: &mut ModelEntry, body: &mut [u8]) -> Result<(), ModelError> {
        let node = &entry.tree[entry.node];
        if node.read_fails {
            return Err(ModelError::Fault);
        }
        assert_eq!(body.len(), node.body_len);
        if node.body_len == 1 {
            body[0] = node.body;
        }
        Ok(())
    }
}

/// The admissibility rule for one-byte segments, the only names the model
/// produces. `one_byte_admissibility_is_exact` proves that `admissible` agrees
/// with it, so the walk proof can use it in place of `admissible`.
fn admits(name: u8) -> bool {
    (name.wrapping_sub(b'a') < 26)
        | (name.wrapping_sub(b'A') < 26)
        | (name.wrapping_sub(b'0') < 10)
        | (name == b'_')
        | (name == b'~')
        | (name == b'-')
}

fn one_byte_admissible(segment: &[u8]) -> bool {
    (segment.len() == 1) & admits(*segment.first().unwrap_or(&b'.'))
}

#[kani::proof]
#[kani::unwind(3)]
fn one_byte_admissibility_is_exact() {
    let name: u8 = kani::any();
    assert_eq!(admissible(&[name]), admits(name));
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
            & (node.kind == libc::S_IFDIR)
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
        & (node.kind == libc::S_IFREG)
        & node.opens
        & node.opened_regular
}

/// Every directory stream the walk reads to the end succeeds.
fn streams_succeed(t: &Nodes) -> bool {
    !t[0].readdir_fails & (!entered(t, 1) | !t[1].readdir_fails)
}

/// Whether `key` is the path of node `n`: `a` for a root entry, `a/b` for the
/// nested entry. Sibling names are distinct, so a key names at most one node.
fn names(t: &Nodes, n: usize, key: &[u8; 3], key_len: usize) -> bool {
    let parent = PARENT[n];
    let nested = (parent != 0) & (key_len == 3) & (key[0] == t[parent].name) & (key[1] == b'/') & (key[2] == t[n].name);
    let top = (parent == 0) & (n != 0) & (key_len == 1) & (key[0] == t[n].name);
    nested | top
}

/// The walk proof is split by tree structure: the child counts, each listed
/// entry's file type, and where a directory stream fails. These are assigned
/// rather than assumed, so loop bounds and branch targets stay concrete during
/// symbolic execution. Names, open results, races, sizes, and contents remain
/// symbolic. `Other` is any type besides directory and regular file, chosen
/// symbolically; the loader skips all of them through one match arm.
#[derive(Clone, Copy, PartialEq)]
enum Type {
    Dir,
    Reg,
    Other,
}

fn assign(node: &mut Node, kind: Type) {
    node.kind = match kind {
        Type::Dir => libc::S_IFDIR,
        Type::Reg => libc::S_IFREG,
        Type::Other => {
            let other: libc::mode_t = kani::any();
            kani::assume((other != libc::S_IFDIR) & (other != libc::S_IFREG));
            other
        }
    };
}

/// `root` and `nested` are child counts. A fault is `Some(k)`: the stream
/// fails after returning k names.
fn walk_structure(root: usize, nested: usize, types: [Type; 3], faults: [Option<usize>; 2]) {
    let mut t = any_tree();
    t[0].child_count = root;
    t[1].child_count = nested;
    t[2].child_count = 0;
    t[3].child_count = 0;
    for n in 1..NODES {
        assign(&mut t[n], types[n - 1]);
    }
    for d in 0..2 {
        t[d].readdir_fails = faults[d].is_some();
        t[d].readdir_fail_at = faults[d].unwrap_or(0);
    }
    t[2].readdir_fails = false;
    t[3].readdir_fails = false;
    check_walk(&t);
}

fn check_walk(t: &Nodes) {
    let t = *t;
    let mut found = [(0usize, [0u8; 3], 0usize, 0u64); NODES];
    let mut count = 0;
    let mut key = Vec::with_capacity(KEY_LIMIT);
    let result = walk::<ModelDir>(
        ModelEntry { tree: t, node: 0 },
        &mut key,
        0,
        &mut |file: &mut ModelEntry, key: &[u8], size: u64| {
            assert!((count < NODES) & (key.len() <= 3));
            let mut copy = [0; 3];
            copy[..key.len()].copy_from_slice(key);
            found[count] = (file.node, copy, key.len(), size);
            count += 1;
            Ok(())
        },
    );
    // The key buffer is never reallocated.
    assert_eq!(key.capacity(), KEY_LIMIT);
    assert!(!streams_succeed(&t) | result.is_ok());
    if result.is_err() {
        return;
    }
    for e in 0..count {
        let (n, key, key_len, size) = found[e];
        assert!(key_len < KEY_LIMIT);
        assert!(n < NODES);
        assert!(names(&t, n, &key, key_len));
        assert!(served(&t, n));
        assert_eq!(size, t[n].body_len as u64);
        for earlier in 0..e {
            assert_ne!(found[earlier].0, n);
        }
    }
    let expected = served(&t, 1) as usize + served(&t, 2) as usize + served(&t, 3) as usize;
    assert_eq!(count, expected);
}

/// One append to a snapshot whose entries tile its blob. On success the old
/// bytes and words are unchanged, the key and the bytes read follow them, and
/// the new words record their exact offsets and lengths, so the entries still
/// tile the blob. `load_tree` starts from the empty snapshot and appends each
/// file the walk reports, so its table tiles the blob by induction.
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
    let mut file = ModelEntry {
        tree: [node; NODES],
        node: 1,
    };
    let result = site.add::<ModelDir>(&mut file, &key[..key_len], node.body_len as u64);
    assert_eq!(result.is_ok(), !node.read_fails);
    if result.is_err() {
        return;
    }
    let (entries, blob) = site.as_parts();
    let old_entries = if prior { 4 } else { 0 };
    assert_eq!(entries.len(), old_entries + 4);
    if prior {
        assert!(entries[0] == 0 && entries[1] == 1 && entries[2] == 1);
        assert_eq!(entries[3], prior_body_len as u32);
        assert_eq!(blob[0], prior_key);
        if prior_body_len == 1 {
            assert_eq!(blob[1], prior_body);
        }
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
