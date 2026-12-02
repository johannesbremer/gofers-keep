//! The file calls, through the gate to the trusted host layer
//! (`keep/src/files.rs`), under calls made at random:
//! whatever a tenant asks for, in whatever order, nothing outside its
//! directory changes. The calls of `tests/files.rs` are chosen; these are
//! not, and there are many of them.

// Not on Windows yet: this needs what `keep` does not do there so far
// (a directory of the host, the way in for a second command, a terminal).
#![cfg(unix)]

mod tenant;

use keep::files::{
    CLOSE, LIST, LOOK, MAKE_LINK, OPEN, READ, READ_LINK, RENAME, SET_MODE, SET_TIMES, STAT,
    TRUNCATE, WRITE, set_directory,
};
use std::collections::BTreeMap;
use std::os::unix::fs::MetadataExt;
use std::path::{Path, PathBuf};
use tenant::file as call;

struct XorShift(u64);

impl XorShift {
    fn next(&mut self) -> u64 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        self.0
    }
    fn below(&mut self, n: u64) -> u64 {
        self.next() % n
    }
    fn of<'a, T: ?Sized>(&mut self, all: &[&'a T]) -> &'a T {
        all[self.below(all.len() as u64) as usize]
    }
}

/// Everything under `dir` but what is under `but`: for each path what it
/// is, its size, its permission bits, when it was last changed, and what
/// is in it or where it points. Links are not followed.
fn all_of(dir: &Path, but: &Path, into: &mut BTreeMap<PathBuf, (String, u64, u32, i64, Vec<u8>)>) {
    for entry in std::fs::read_dir(dir).unwrap() {
        let path = entry.unwrap().path();
        if path == but {
            continue;
        }
        let is = std::fs::symlink_metadata(&path).unwrap();
        let (kind, inside) = if is.file_type().is_symlink() {
            let to = std::fs::read_link(&path).unwrap();
            ("link", to.as_os_str().as_encoded_bytes().to_vec())
        } else if is.is_dir() {
            all_of(&path, but, into);
            ("directory", Vec::new())
        } else {
            ("file", std::fs::read(&path).unwrap())
        };
        // A directory's time changes with what is in it, and that is
        // compared by itself.
        let changed = if is.is_dir() {
            0
        } else {
            is.mtime_nsec() + is.mtime() * 1_000_000_000
        };
        into.insert(path, (kind.into(), is.len(), is.mode(), changed, inside));
    }
}

/// Take away all that is in the open directory `dir`, whatever permission
/// bits the calls of a run before have left on it. By descriptor and one
/// name at a time, as the calls themselves work, and not by path: the
/// calls make names that macOS reads differently in a path (a file `rsrc`
/// in a directory `..namedfork` is, by its path, something of the
/// directory above).
fn empty(dir: i32) {
    unsafe {
        libc::fchmod(dir, 0o700);
        let list = libc::fdopendir(libc::dup(dir));
        assert!(!list.is_null());
        let mut names = Vec::new();
        loop {
            let entry = libc::readdir(list);
            if entry.is_null() {
                break;
            }
            let name = std::ffi::CStr::from_ptr((*entry).d_name.as_ptr()).to_owned();
            if name.as_bytes() != b"." && name.as_bytes() != b".." {
                names.push(name);
            }
        }
        libc::closedir(list);
        for name in names {
            // A file or a link; if it is a directory, what is in it first.
            if libc::unlinkat(dir, name.as_ptr(), 0) == 0 {
                continue;
            }
            let flags = libc::O_RDONLY | libc::O_DIRECTORY | libc::O_NOFOLLOW;
            let inner = libc::openat(dir, name.as_ptr(), flags);
            if inner < 0 {
                // No directory that can be read: it gets its bits first.
                libc::fchmodat(dir, name.as_ptr(), 0o700, libc::AT_SYMLINK_NOFOLLOW);
            }
            let inner = if inner < 0 {
                libc::openat(dir, name.as_ptr(), flags)
            } else {
                inner
            };
            assert!(inner >= 0, "{name:?} is left");
            empty(inner);
            libc::close(inner);
            assert_eq!(libc::unlinkat(dir, name.as_ptr(), libc::AT_REMOVEDIR), 0);
        }
    }
}

/// Take `dir` away with all that is in it.
fn take_away(dir: &Path) {
    use std::os::fd::AsRawFd;
    use std::os::unix::fs::PermissionsExt;
    if std::fs::symlink_metadata(dir).is_err() {
        return;
    }
    std::fs::set_permissions(dir, std::fs::Permissions::from_mode(0o700)).unwrap();
    empty(std::fs::File::open(dir).unwrap().as_raw_fd());
    std::fs::remove_dir(dir).unwrap();
}

#[test]
fn calls_at_random_stay_in_the_directory() {
    let root = PathBuf::from(env!("CARGO_TARGET_TMPDIR")).join("files-random");
    take_away(&root);
    let inside = root.join("inside");
    std::fs::create_dir_all(inside.join("sub/deep")).unwrap();
    std::fs::create_dir_all(root.join("outside/more")).unwrap();
    std::fs::write(root.join("secret"), "outside the directory").unwrap();
    std::fs::write(root.join("outside/a"), "not the tenant's").unwrap();
    std::fs::write(root.join("outside/more/b"), "nor this").unwrap();
    std::fs::write(inside.join("a"), "hello").unwrap();
    std::fs::write(inside.join("sub/b"), "in sub").unwrap();
    // Ways out, if a call followed them.
    let outside = root.join("outside");
    for (name, to) in [
        ("up", ".."),
        ("to-secret", "../secret"),
        ("to-outside", "../outside"),
        ("to-root", "/"),
        ("sub/far-up", "../../outside/a"),
    ] {
        std::os::unix::fs::symlink(to, inside.join(name)).unwrap();
    }
    std::os::unix::fs::symlink(&outside, inside.join("to-outside-by-path")).unwrap();
    set_directory(std::fs::File::open(&inside).unwrap());

    let mut before = BTreeMap::new();
    all_of(&root, &inside, &mut before);
    assert_eq!(before.len(), 5);

    // Names a tenant might try: real ones, links, new ones, and what is
    // no name.
    let names: [&[u8]; 27] = [
        b"a",
        b"A",
        b"b",
        b"sub",
        b"deep",
        b"up",
        b"to-secret",
        b"to-outside",
        b"to-root",
        b"far-up",
        b"to-outside-by-path",
        b"new",
        b"other",
        b"made",
        b"..",
        b".",
        b"",
        b"sub/b",
        b"sub/..",
        b"../secret",
        b"../outside/a",
        b"/etc/passwd",
        b"a\0b",
        b"..namedfork",
        b"rsrc",
        b"outside",
        b"secret",
    ];
    let long = [b'n'; 255];
    let too_long = [b'n'; 256];
    let mut rng = XorShift(0x9e37_79b9_7f4a_7c15);
    // The handles that calls have returned, to use again; 0 is the
    // directory.
    let mut handles: Vec<u64> = vec![0];
    // How many calls of each kind did something.
    let mut done = [0u32; 18];
    for _ in 0..200_000 {
        let op = 1 + rng.below(17) as u32;
        let handle = match rng.below(20) {
            0 => rng.next(),
            1 => rng.below(64),
            _ => handles[rng.below(handles.len() as u64) as usize],
        };
        let name = |rng: &mut XorShift| -> Vec<u8> {
            match rng.below(60) {
                0 => long.to_vec(),
                1 => too_long.to_vec(),
                2 => (0..rng.below(12)).map(|_| rng.next() as u8).collect(),
                _ => rng.of(&names).to_vec(),
            }
        };
        // Most calls are as a tenant that means well would make them, so
        // that files and links come, change and go. The others are
        // anything at all.
        let (mut memory, mut arg) = match op {
            OPEN => (
                name(&mut rng),
                // How to open, and permission bits that mostly leave the
                // tenant its own access.
                rng.below(16)
                    | (rng.below(0o10000) | if rng.below(10) == 0 { 0 } else { 0o700 }) << 16,
            ),
            RENAME | MAKE_LINK => {
                let mut both = name(&mut rng);
                both.push(b'/');
                both.extend(name(&mut rng));
                (both, handles[rng.below(handles.len() as u64) as usize])
            }
            LOOK | READ_LINK => {
                let mut room = name(&mut rng);
                let length = room.len() as u64;
                room.resize(300, 0);
                (room, length)
            }
            READ | STAT | LIST => (vec![0; 300], rng.below(8)),
            WRITE | TRUNCATE => (
                (0..rng.below(64)).map(|_| rng.next() as u8).collect(),
                rng.below(1 << 16),
            ),
            SET_MODE | SET_TIMES => (
                if rng.below(3) == 0 {
                    Vec::new()
                } else {
                    name(&mut rng)
                },
                // Of permission bits, mostly such as leave the tenant in.
                rng.below(0o10000) | if rng.below(10) == 0 { 0 } else { 0o700 },
            ),
            _ => (name(&mut rng), 0),
        };
        if rng.below(8) == 0 {
            memory = match rng.below(4) {
                0 => Vec::new(),
                1 => (0..rng.below(400)).map(|_| rng.next() as u8).collect(),
                2 => {
                    let mut both = name(&mut rng);
                    both.push(b'/');
                    both.extend(name(&mut rng));
                    both
                }
                _ => name(&mut rng),
            };
        }
        if rng.below(8) == 0 {
            arg = match rng.below(3) {
                0 => rng.next(),
                1 => handles[rng.below(handles.len() as u64) as usize],
                _ => rng.below(1 << 20),
            };
            // Not files as large as the disk.
            if op == WRITE || op == TRUNCATE {
                arg %= 1 << 16;
            }
        }
        let result = call(op, handle, &mut memory, arg);
        if (result as i64) >= 0 {
            done[op as usize] += 1;
        }
        if op == OPEN && result < 4096 {
            handles.push(result);
        }
        if op == CLOSE && result == 0 {
            handles.retain(|h| *h != handle);
        }
        // Not all the handles there are, so that calls go on opening.
        if handles.len() > 200 {
            let h = handles.remove(1);
            call(CLOSE, h, &mut [], 0);
        }
    }

    // The calls were not all refused: each kind did something, many times.
    eprintln!("calls that did something, by kind: {done:?}");
    for op in 1..=15 {
        assert!(
            done[op] >= 100,
            "call {op} did something {} times only",
            done[op]
        );
    }

    let mut after = BTreeMap::new();
    all_of(&root, &inside, &mut after);
    assert_eq!(before, after, "something outside the directory changed");
    let mut beside: Vec<_> = std::fs::read_dir(&root)
        .unwrap()
        .map(|e| e.unwrap().file_name())
        .collect();
    beside.sort();
    assert_eq!(beside, ["inside", "outside", "secret"]);
    // The directory is still there and still the tenant's.
    assert!(inside.is_dir());
}
