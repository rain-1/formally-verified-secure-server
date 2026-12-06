use std::collections::TryReserveError;
use std::ffi::{CStr, CString};
use std::fs::{File, OpenOptions};
use std::io::{self, Read};
use std::mem::MaybeUninit;
use std::os::fd::{AsRawFd, FromRawFd, IntoRawFd, RawFd};
use std::os::unix::fs::OpenOptionsExt;
use std::path::Path;
use std::ptr::NonNull;

#[cfg(kani)]
#[path = "../verify/site_loader.rs"]
mod loader_proof;

#[cfg(not(kani))]
extern "C" {
    fn Site_Key_prepare(name: *const u8, len: u32, key: *mut u8, capacity: u32, prefix: u32)
        -> u32;
    fn Site_Pack_publish(
        name: *const u8,
        key_size: u32,
        blob: *mut u8,
        start: u32,
        blob_size: u32,
        table: *mut u32,
        words: u32,
    );
}

/// Directories deeper than this below the root are not entered.
const MAX_DEPTH: usize = 16;
/// Every key is shorter than this many bytes.
const KEY_LIMIT: usize = 1024;
/// Every key and body offset ends at or below this bound.
const BLOB_LIMIT: u64 = 0x7fff_ffff;
const WORDS_PER_ENTRY: usize = 4;

pub struct Site {
    // Four words per file: key offset and length, then body offset and length.
    entries: Vec<u32>,
    blob: Vec<u8>,
}

#[derive(Debug)]
#[allow(dead_code)] // The startup verifier consumes the borrowed observations.
pub enum DirectoryObservation<'a> {
    Entered(RawFd),
    Name(&'a [u8]),
    Kind(Option<libc::mode_t>),
    Opened(Option<RawFd>),
    FileLength(Option<u64>),
    Ended(RawFd),
}

#[derive(Debug)]
#[allow(dead_code)] // The startup verifier consumes the borrowed observations.
pub enum SiteObservation<'a> {
    Directory(DirectoryObservation<'a>),
    Read {
        descriptor: RawFd,
        key: &'a [u8],
        size: u64,
        body: &'a [u8],
    },
    Published {
        descriptor: RawFd,
        words: &'a [u32],
        key: &'a [u8],
        body: &'a [u8],
    },
    Finished {
        table: &'a [u32],
        blob: &'a [u8],
    },
}

/// Descriptor-relative directory access used by the loader. `Directory` is
/// the production implementation; the proof supplies a modeled tree.
trait Tree: Sized {
    type Name;
    type Entry;
    type Error: From<SnapshotError>;
    fn name_bytes(name: &Self::Name) -> &[u8];
    fn descriptor(entry: &Self::Entry) -> RawFd;
    /// Take ownership of an opened directory entry and start reading it.
    fn enter(entry: Self::Entry) -> Result<Self, Self::Error>;
    fn next(&mut self) -> Result<Option<Self::Name>, Self::Error>;
    /// The entry's file type without following a final symlink.
    fn kind(&self, name: &Self::Name) -> Option<libc::mode_t>;
    /// Open without following a final symlink.
    fn open(&self, name: &Self::Name, directory: bool) -> Result<Self::Entry, Self::Error>;
    /// The opened object's length if it is a regular file.
    fn regular_len(entry: &Self::Entry) -> Result<Option<u64>, Self::Error>;
    fn read_exact(entry: &mut Self::Entry, body: &mut [u8]) -> Result<(), Self::Error>;
}

/// Failures of the snapshot itself rather than of the filesystem.
#[derive(Debug)]
enum SnapshotError {
    Limit,
    Allocation(TryReserveError),
}

impl From<SnapshotError> for io::Error {
    fn from(error: SnapshotError) -> Self {
        match error {
            SnapshotError::Limit => {
                io::Error::new(io::ErrorKind::InvalidData, "site exceeds snapshot limit")
            }
            SnapshotError::Allocation(error) => io::Error::other(error),
        }
    }
}

/// A path segment the router can serve: nonempty, not hidden, and made of
/// unreserved URI characters.
#[cfg(any(kani, test))]
fn admissible(segment: &[u8]) -> bool {
    !segment.is_empty()
        && segment[0] != b'.'
        && segment.iter().all(
            |b| matches!(b, b'a'..=b'z' | b'A'..=b'Z' | b'0'..=b'9' | b'.' | b'_' | b'~' | b'-'),
        )
}

/// Reserve one byte after the segment for a directory separator.
#[cfg(any(kani, test))]
fn segment_end(prefix_len: usize, segment_len: usize, capacity: usize) -> Option<usize> {
    prefix_len
        .checked_add(segment_len)
        .filter(|&end| end < capacity)
}

#[cfg(not(kani))]
fn prepare_key(segment: &[u8], key: &mut [u8], prefix_len: usize) -> Option<usize> {
    if segment.is_empty() || key.is_empty() {
        return None;
    }
    let len = u32::try_from(segment.len()).ok()?;
    let capacity = u32::try_from(key.len()).ok()?;
    let prefix = u32::try_from(prefix_len).ok()?;

    // Both slices are live and disjoint. Their lengths are forwarded exactly.
    // Only the key slice is writable under the Low* contract.
    let end =
        unsafe { Site_Key_prepare(segment.as_ptr(), len, key.as_mut_ptr(), capacity, prefix) };
    (end != 0).then_some(end as usize)
}

/// The four table words for a key at `start` followed by a body of `size`
/// bytes, if both end within the snapshot limit.
fn entry_words(start: usize, key_len: usize, size: u64) -> Option<[u32; 4]> {
    let body = start.checked_add(key_len)?;
    if body as u64 > BLOB_LIMIT || size > BLOB_LIMIT - body as u64 {
        return None;
    }
    Some([start as u32, key_len as u32, body as u32, size as u32])
}

// The HTTP ABI represents the length of the entire table in 32-bit words.
fn table_len_after_append(table_len: usize) -> Option<usize> {
    let next = table_len.checked_add(WORDS_PER_ENTRY)?;
    u32::try_from(next).ok().map(|len| len as usize)
}

impl Site {
    pub fn load(root: &Path) -> io::Result<Self> {
        Self::load_observed(root, |_| {})
    }

    pub fn load_observed(
        root: &Path,
        mut observe: impl FnMut(SiteObservation<'_>),
    ) -> io::Result<Self> {
        let root = OpenOptions::new()
            .read(true)
            .custom_flags(libc::O_DIRECTORY)
            .open(root)?;
        Self::load_tree::<Directory>(root, &mut observe)
    }

    fn load_tree<T: Tree>(
        root: T::Entry,
        observe: &mut impl FnMut(SiteObservation<'_>),
    ) -> Result<Self, T::Error> {
        let mut site = Self {
            entries: Vec::new(),
            blob: Vec::new(),
        };
        let mut key = [0; KEY_LIMIT];
        walk::<T, _>(
            root,
            &mut key,
            0,
            0,
            observe,
            &mut |file, key, size, observe| site.add::<T>(file, key, size, observe),
        )?;
        let (table, blob) = site.as_parts();
        observe(SiteObservation::Finished { table, blob });
        Ok(site)
    }

    pub fn as_parts(&self) -> (&[u32], &[u8]) {
        (&self.entries, &self.blob)
    }

    /// Append `key` and the file's `size` bytes to the blob and record them.
    fn add<T: Tree>(
        &mut self,
        file: &mut T::Entry,
        key: &[u8],
        reported_size: u64,
        observe: &mut impl FnMut(SiteObservation<'_>),
    ) -> Result<(), T::Error> {
        let table_len = self.entries.len();
        let next_table_len = table_len_after_append(table_len).ok_or(SnapshotError::Limit)?;
        let start = self.blob.len();
        let words = entry_words(start, key.len(), reported_size).ok_or(SnapshotError::Limit)?;
        let body = words[2] as usize;
        let size = words[3] as usize;
        self.blob
            .try_reserve(key.len() + size)
            .map_err(SnapshotError::Allocation)?;
        self.entries
            .try_reserve(next_table_len - table_len)
            .map_err(SnapshotError::Allocation)?;
        self.blob.resize(body + size, 0);
        if let Err(error) = T::read_exact(file, &mut self.blob[body..]) {
            self.blob.truncate(start);
            return Err(error);
        }
        let descriptor = T::descriptor(file);
        observe(SiteObservation::Read {
            descriptor,
            key,
            size: reported_size,
            body: &self.blob[body..],
        });
        self.entries.resize(next_table_len, 0);
        #[cfg(kani)]
        {
            self.blob[start..body].copy_from_slice(key);
            self.entries[table_len..].copy_from_slice(&words);
        }
        #[cfg(not(kani))]
        {
            let name = if key.is_empty() {
                std::ptr::null()
            } else {
                key.as_ptr()
            };
            let blob = if self.blob.is_empty() {
                std::ptr::null_mut()
            } else {
                self.blob.as_mut_ptr()
            };
            // The buffers are disjoint. The checked lengths bound the new key
            // and exactly four new table words. The read already filled the body.
            unsafe {
                Site_Pack_publish(
                    name,
                    words[1],
                    blob,
                    words[0],
                    self.blob.len() as u32,
                    self.entries.as_mut_ptr(),
                    next_table_len as u32,
                );
            }
        }
        observe(SiteObservation::Published {
            descriptor,
            words: &self.entries[table_len..],
            key: &self.blob[start..body],
            body: &self.blob[body..],
        });
        Ok(())
    }
}

/// Visit every admissible regular file below `entry` in readdir order, passing
/// its opened descriptor, its key, and the length the descriptor reports.
fn walk<T: Tree, O: FnMut(SiteObservation<'_>)>(
    entry: T::Entry,
    key: &mut [u8],
    prefix_len: usize,
    depth: usize,
    observe: &mut O,
    file_found: &mut impl FnMut(&mut T::Entry, &[u8], u64, &mut O) -> Result<(), T::Error>,
) -> Result<(), T::Error> {
    if depth > MAX_DEPTH {
        return Ok(());
    }
    let descriptor = T::descriptor(&entry);
    let mut dir = T::enter(entry)?;
    observe(SiteObservation::Directory(DirectoryObservation::Entered(
        descriptor,
    )));
    while let Some(name) = dir.next()? {
        let segment = T::name_bytes(&name);
        observe(SiteObservation::Directory(DirectoryObservation::Name(
            segment,
        )));
        // Kani models the native check and the exact bytes it writes.
        #[cfg(kani)]
        if !admissible(segment) {
            continue;
        }
        #[cfg(kani)]
        let Some(end) = segment_end(prefix_len, segment.len(), key.len()) else {
            continue;
        };
        #[cfg(kani)]
        {
            key[prefix_len..end].copy_from_slice(segment);
            key[end] = b'/';
        }
        #[cfg(not(kani))]
        let Some(end) = prepare_key(segment, key, prefix_len) else {
            continue;
        };
        let kind = dir.kind(&name);
        observe(SiteObservation::Directory(DirectoryObservation::Kind(kind)));
        let directory = match kind {
            Some(libc::S_IFDIR) => true,
            Some(libc::S_IFREG) => false,
            _ => continue,
        };
        let opened = dir.open(&name, directory);
        observe(SiteObservation::Directory(DirectoryObservation::Opened(
            opened.as_ref().ok().map(T::descriptor),
        )));
        let Ok(mut file) = opened else {
            continue;
        };
        if directory {
            walk::<T, _>(file, key, end + 1, depth + 1, observe, file_found)?;
        } else {
            // Check the opened descriptor as the entry could change after fstatat.
            let size = T::regular_len(&file)?;
            observe(SiteObservation::Directory(
                DirectoryObservation::FileLength(size),
            ));
            if let Some(size) = size {
                file_found(&mut file, &key[..end], size, observe)?;
            }
        }
    }
    observe(SiteObservation::Directory(DirectoryObservation::Ended(
        descriptor,
    )));
    Ok(())
}

struct Directory(NonNull<libc::DIR>);

impl Directory {
    fn fd(&self) -> RawFd {
        // The DIR remains live for this borrow.
        unsafe { libc::dirfd(self.0.as_ptr()) }
    }
}

impl Tree for Directory {
    type Name = CString;
    type Entry = File;
    type Error = io::Error;

    fn name_bytes(name: &CString) -> &[u8] {
        name.as_bytes()
    }

    fn descriptor(entry: &File) -> RawFd {
        entry.as_raw_fd()
    }

    fn enter(file: File) -> io::Result<Self> {
        // fdopendir takes ownership of the descriptor on success only.
        let dir = NonNull::new(unsafe { libc::fdopendir(file.as_raw_fd()) })
            .ok_or_else(io::Error::last_os_error)?;
        let _ = file.into_raw_fd();
        Ok(Self(dir))
    }

    fn next(&mut self) -> io::Result<Option<CString>> {
        // A null return with errno zero denotes EOF. Copy d_name before the next call.
        unsafe {
            *libc::__errno_location() = 0;
            let entry = libc::readdir(self.0.as_ptr());
            if entry.is_null() {
                if *libc::__errno_location() == 0 {
                    return Ok(None);
                }
                return Err(io::Error::last_os_error());
            }
            Ok(Some(
                CStr::from_ptr(std::ptr::addr_of!((*entry).d_name).cast()).to_owned(),
            ))
        }
    }

    fn kind(&self, name: &CString) -> Option<libc::mode_t> {
        let mut stat = MaybeUninit::<libc::stat>::uninit();
        // fstatat initializes stat on success and reads the terminated name.
        unsafe {
            if libc::fstatat(
                self.fd(),
                name.as_ptr(),
                stat.as_mut_ptr(),
                libc::AT_SYMLINK_NOFOLLOW,
            ) != 0
            {
                return None;
            }
            Some(stat.assume_init().st_mode & libc::S_IFMT)
        }
    }

    fn open(&self, name: &CString, directory: bool) -> io::Result<File> {
        let mut flags = libc::O_RDONLY | libc::O_NOFOLLOW | libc::O_CLOEXEC | libc::O_NONBLOCK;
        if directory {
            flags |= libc::O_DIRECTORY;
        }
        // openat creates a new descriptor whose ownership transfers to File.
        let fd = unsafe { libc::openat(self.fd(), name.as_ptr(), flags) };
        if fd < 0 {
            return Err(io::Error::last_os_error());
        }
        Ok(unsafe { File::from_raw_fd(fd) })
    }

    fn regular_len(file: &File) -> io::Result<Option<u64>> {
        let metadata = file.metadata()?;
        Ok(metadata.is_file().then(|| metadata.len()))
    }

    fn read_exact(file: &mut File, body: &mut [u8]) -> io::Result<()> {
        file.read_exact(body)
    }
}

impl Drop for Directory {
    fn drop(&mut self) {
        // closedir releases the stream and the descriptor it owns.
        unsafe { libc::closedir(self.0.as_ptr()) };
    }
}

#[cfg(all(test, not(kani)))]
mod tests {
    use super::*;
    use std::io::{Seek, SeekFrom};

    #[test]
    fn native_key_preparation_matches_site_rules() {
        for byte in 0..=u8::MAX {
            for name in [&[byte][..], &[b'a', byte][..]] {
                for prefix in [0, KEY_LIMIT - 3, KEY_LIMIT - 2, KEY_LIMIT - 1] {
                    let expected = if admissible(name) {
                        segment_end(prefix, name.len(), KEY_LIMIT)
                    } else {
                        None
                    };
                    let mut key = [0x5a; KEY_LIMIT];
                    let mut expected_key = key;
                    if let Some(end) = expected {
                        expected_key[prefix..end].copy_from_slice(name);
                        expected_key[end] = b'/';
                    }
                    assert_eq!(prepare_key(name, &mut key, prefix), expected);
                    assert_eq!(key, expected_key);
                }
            }
        }
        let original = [0x5a; KEY_LIMIT];
        let mut key = original;
        assert_eq!(prepare_key(b"", &mut key, 0), None);
        assert_eq!(prepare_key(b"a", &mut [], 0), None);
        assert_eq!(prepare_key(b"a", &mut key, KEY_LIMIT), None);
        assert_eq!(prepare_key(b"a", &mut key, u32::MAX as usize), None);
        let name = [b'a'; KEY_LIMIT];
        assert_eq!(prepare_key(&name, &mut key, 0), None);
        assert_eq!(key, original);
        assert_eq!(
            prepare_key(&name[..KEY_LIMIT - 1], &mut key, 0),
            Some(KEY_LIMIT - 1)
        );
        assert_eq!(key[..KEY_LIMIT - 1], name[..KEY_LIMIT - 1]);
        assert_eq!(key[KEY_LIMIT - 1], b'/');
    }

    #[test]
    fn native_publication_preserves_previous_rows_and_read_bytes() {
        let path = Path::new(env!("CARGO_MANIFEST_DIR")).join("Cargo.toml");
        let contents = std::fs::read(&path).unwrap();
        let mut file = File::open(path).unwrap();
        let mut site = Site {
            entries: Vec::new(),
            blob: Vec::new(),
        };

        site.add::<Directory>(&mut file, b"", 0, &mut |_| {})
            .unwrap();
        site.add::<Directory>(&mut file, b"first", contents.len() as u64, &mut |_| {})
            .unwrap();
        site.add::<Directory>(&mut file, b"empty", 0, &mut |_| {})
            .unwrap();

        let empty = 5 + contents.len();
        let table = [
            0,
            0,
            0,
            0,
            0,
            5,
            5,
            contents.len() as u32,
            empty as u32,
            5,
            (empty + 5) as u32,
            0,
        ];
        let blob = [b"first".as_slice(), &contents, b"empty".as_slice()].concat();
        assert_eq!(site.as_parts(), (&table[..], &blob[..]));

        file.seek(SeekFrom::End(-1)).unwrap();
        let result = site.add::<Directory>(&mut file, b"incomplete", 2, &mut |_| {
            panic!("failed read was published")
        });
        assert_eq!(result.unwrap_err().kind(), io::ErrorKind::UnexpectedEof);
        assert_eq!(site.as_parts(), (&table[..], &blob[..]));
    }

    #[test]
    fn startup_observations_match_the_loaded_snapshot() {
        use std::fs;
        use std::path::PathBuf;
        use std::time::{SystemTime, UNIX_EPOCH};

        struct Fixture(PathBuf);
        impl Drop for Fixture {
            fn drop(&mut self) {
                let _ = fs::remove_dir_all(&self.0);
            }
        }

        let stamp = SystemTime::now()
            .duration_since(UNIX_EPOCH)
            .unwrap()
            .as_nanos();
        let root =
            std::env::temp_dir().join(format!("sws-site-observed-{}-{stamp}", std::process::id()));
        fs::create_dir(&root).unwrap();
        let fixture = Fixture(root);
        fs::create_dir(fixture.0.join("nested")).unwrap();
        fs::write(fixture.0.join("nested/file"), b"body").unwrap();
        fs::write(fixture.0.join("empty"), b"").unwrap();
        fs::write(fixture.0.join(".ignored"), b"hidden").unwrap();

        let mut pending = None;
        let mut keys = Vec::new();
        let mut expected_table = Vec::new();
        let mut expected_blob = Vec::new();
        let mut directories = Vec::new();
        let mut next_directory = None;
        let mut last_name = Vec::new();
        let mut last_kind = None;
        let mut opened_file = None;
        let mut file_size = None;
        let mut saw_hidden_name = false;
        let mut finished = false;
        let site = Site::load_observed(&fixture.0, |event| {
            assert!(!finished);
            match event {
                SiteObservation::Directory(event) => match event {
                    DirectoryObservation::Entered(descriptor) => {
                        assert!(descriptor >= 0);
                        if !directories.is_empty() {
                            assert_eq!(next_directory.take(), Some(descriptor));
                        }
                        directories.push(descriptor);
                    }
                    DirectoryObservation::Name(name) => {
                        assert!(!directories.is_empty());
                        last_name = name.to_vec();
                        last_kind = None;
                        if name == b".ignored" {
                            saw_hidden_name = true;
                        }
                    }
                    DirectoryObservation::Kind(kind) => {
                        assert!(admissible(&last_name));
                        last_kind = kind;
                    }
                    DirectoryObservation::Opened(descriptor) => match last_kind {
                        Some(libc::S_IFDIR) => next_directory = descriptor,
                        Some(libc::S_IFREG) => opened_file = descriptor,
                        _ => panic!("unexpected open"),
                    },
                    DirectoryObservation::FileLength(size) => {
                        assert!(opened_file.is_some());
                        file_size = size;
                    }
                    DirectoryObservation::Ended(descriptor) => {
                        assert_eq!(directories.pop(), Some(descriptor));
                    }
                },
                SiteObservation::Read {
                    descriptor,
                    key,
                    size,
                    body,
                } => {
                    assert!(descriptor >= 0);
                    assert_eq!(opened_file.take(), Some(descriptor));
                    assert_eq!(file_size.take(), Some(size));
                    assert_eq!(size, body.len() as u64);
                    match key {
                        b"nested/file" => assert_eq!(body, b"body"),
                        b"empty" => assert!(body.is_empty()),
                        _ => panic!("unexpected snapshot key {key:?}"),
                    }
                    assert!(pending
                        .replace((descriptor, key.to_vec(), body.to_vec()))
                        .is_none());
                }
                SiteObservation::Published {
                    descriptor,
                    words,
                    key,
                    body,
                } => {
                    let previous = pending.take().expect("publication follows its read");
                    assert_eq!(
                        (descriptor, key, body),
                        (previous.0, previous.1.as_slice(), previous.2.as_slice())
                    );
                    let start = expected_blob.len() as u32;
                    let key_len = key.len() as u32;
                    assert_eq!(words, [start, key_len, start + key_len, body.len() as u32]);
                    expected_table.extend_from_slice(words);
                    expected_blob.extend_from_slice(key);
                    expected_blob.extend_from_slice(body);
                    keys.push(key.to_vec());
                }
                SiteObservation::Finished { table, blob } => {
                    assert!(pending.is_none());
                    assert!(directories.is_empty());
                    assert_eq!(
                        (table, blob),
                        (expected_table.as_slice(), expected_blob.as_slice())
                    );
                    finished = true;
                }
            }
        })
        .unwrap();
        assert!(finished);
        assert!(saw_hidden_name);
        assert_eq!(
            site.as_parts(),
            (expected_table.as_slice(), expected_blob.as_slice())
        );
        keys.sort();
        assert_eq!(keys, [b"empty".to_vec(), b"nested/file".to_vec()]);
    }
}
