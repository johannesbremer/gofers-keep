//! The trusted file calls (`keep/src/files.rs`) on a real directory: what
//! they do, and what they refuse so that a tenant stays inside its
//! directory.

use keep::files::{
    CLOSE, CREATE, DIRECTORY, EXCLUSIVE, LIST, OPEN, READ, REMOVE, STAT, TO_WRITE, TRUNCATE, WRITE,
    call, set_directory,
};
use std::path::PathBuf;

const ENOENT: u64 = -2i64 as u64;
const EBADF: u64 = -9i64 as u64;
const EEXIST: u64 = -17i64 as u64;
const ENOTDIR: u64 = -20i64 as u64;
const EINVAL: u64 = -22i64 as u64;
const ELOOP: u64 = -40i64 as u64;
const ENOTEMPTY: u64 = -39i64 as u64;

/// A call with `bytes` as its memory.
fn with(op: u32, handle: u64, bytes: &[u8], arg: u64) -> u64 {
    let mut memory = bytes.to_vec();
    call(op, handle, &mut memory, arg)
}

/// The names in the directory `handle`, sorted.
fn names(handle: u64) -> Vec<String> {
    let mut names = Vec::new();
    loop {
        // Room for a few names only, so that it takes several calls.
        let mut memory = [0u8; 24];
        let n = call(LIST, handle, &mut memory, names.len() as u64) as usize;
        if n == 0 {
            break;
        }
        let mut at = 0;
        while at < n {
            let len = u16::from_le_bytes([memory[at], memory[at + 1]]) as usize;
            names.push(String::from_utf8(memory[at + 2..at + 2 + len].to_vec()).unwrap());
            at += 2 + len;
        }
    }
    names.sort();
    names
}

// One test: the table of handles is one for the whole process.
#[test]
fn file_calls_stay_in_the_directory() {
    let root = PathBuf::from(env!("CARGO_TARGET_TMPDIR")).join("files-test");
    let _ = std::fs::remove_dir_all(&root);
    std::fs::create_dir_all(root.join("inside/deeper")).unwrap();
    std::fs::write(root.join("secret"), "outside the directory").unwrap();
    std::fs::write(root.join("inside/a"), "hello").unwrap();
    std::os::unix::fs::symlink("../secret", root.join("inside/to-file")).unwrap();
    std::os::unix::fs::symlink("..", root.join("inside/to-dir")).unwrap();
    std::os::unix::fs::symlink("/", root.join("inside/to-root")).unwrap();
    set_directory(std::fs::File::open(root.join("inside")).unwrap());

    // What is there, and a file of it.
    assert_eq!(names(0), ["a", "deeper", "to-dir", "to-file", "to-root"]);
    let a = with(OPEN, 0, b"a", 0);
    assert_eq!(a, 1);
    let mut memory = [0u8; 8];
    assert_eq!(call(READ, a, &mut memory, 0), 5);
    assert_eq!(&memory[..5], b"hello");
    assert_eq!(call(READ, a, &mut memory, 3), 2);
    assert_eq!(&memory[..2], b"lo");
    let mut stat = [0u8; 32];
    assert_eq!(call(STAT, a, &mut stat, 0), 0);
    assert_eq!(u64::from_le_bytes(stat[0..8].try_into().unwrap()), 1);
    assert_eq!(u64::from_le_bytes(stat[8..16].try_into().unwrap()), 5);
    assert_eq!(call(STAT, a, &mut [0u8; 31], 0), EINVAL);
    // Opened to read: not to be written.
    assert_eq!(with(WRITE, a, b"x", 0), EBADF);
    assert_eq!(with(CLOSE, a, b"", 0), 0);
    assert_eq!(with(READ, a, b"12345678", 0), EBADF);

    // No path, no way up, and nothing through a symbolic link.
    for name in [
        &b""[..],
        b".",
        b"..",
        b"deeper/..",
        b"/etc/passwd",
        b"a/",
        b"a\0b",
    ] {
        assert_eq!(with(OPEN, 0, name, 0), EINVAL, "{name:?}");
        assert_eq!(with(REMOVE, 0, name, 0), EINVAL, "{name:?}");
    }
    assert_eq!(with(OPEN, 0, &[b'n'; 256], 0), EINVAL);
    for link in [&b"to-file"[..], b"to-dir", b"to-root"] {
        assert_eq!(with(OPEN, 0, link, 0), ELOOP, "{link:?}");
        assert_eq!(with(OPEN, 0, link, TO_WRITE | CREATE), ELOOP, "{link:?}");
        // As a directory: refused as a link, or as not a directory.
        let refused = with(OPEN, 0, link, DIRECTORY);
        assert!(
            refused == ELOOP || refused == ENOTDIR,
            "{link:?}: {refused:#x}"
        );
        let refused = with(OPEN, 0, link, DIRECTORY | CREATE);
        assert!(
            refused == ELOOP || refused == ENOTDIR || refused == EEXIST,
            "{link:?}"
        );
    }
    assert_eq!(with(OPEN, 0, b"missing", 0), ENOENT);
    assert_eq!(with(OPEN, 77, b"a", 0), EBADF);
    assert_eq!(with(OPEN, u64::MAX, b"a", 0), EBADF);
    // The directory itself stays open.
    assert_eq!(with(CLOSE, 0, b"", 0), EBADF);

    // A new file, in a new directory. The handle that was closed is given
    // out again.
    let made = with(OPEN, 0, b"made", DIRECTORY | CREATE | 0o755 << 16);
    assert_eq!(made, 1);
    assert_eq!(
        with(OPEN, 0, b"made", DIRECTORY | CREATE | EXCLUSIVE),
        EEXIST
    );
    let new = with(
        OPEN,
        made,
        b"new",
        TO_WRITE | CREATE | EXCLUSIVE | 0o640 << 16,
    );
    assert_eq!(new, 2);
    assert_eq!(
        with(OPEN, made, b"new", TO_WRITE | CREATE | EXCLUSIVE),
        EEXIST
    );
    assert_eq!(with(WRITE, new, b"0123456789", 0), 10);
    assert_eq!(with(WRITE, new, b"ab", 4), 2);
    assert_eq!(with(TRUNCATE, new, b"", 8), 0);
    assert_eq!(
        std::fs::read(root.join("inside/made/new")).unwrap(),
        b"0123ab67"
    );
    assert_eq!(call(STAT, new, &mut stat, 0), 0);
    assert_eq!(u64::from_le_bytes(stat[16..24].try_into().unwrap()), 0o640);
    assert_eq!(call(STAT, made, &mut stat, 0), 0);
    assert_eq!(u64::from_le_bytes(stat[0..8].try_into().unwrap()), 2);
    assert_eq!(names(made), ["new"]);

    // Removing: a directory only when it is empty, a symbolic link as the
    // link it is.
    assert_eq!(with(REMOVE, 0, b"made", 0), ENOTEMPTY);
    assert_eq!(with(REMOVE, made, b"new", 0), 0);
    assert_eq!(with(REMOVE, 0, b"made", 0), 0);
    assert_eq!(with(REMOVE, 0, b"made", 0), ENOENT);
    assert_eq!(with(REMOVE, 0, b"to-file", 0), 0);
    assert_eq!(names(0), ["a", "deeper", "to-dir", "to-root"]);

    // Nothing outside the directory has changed.
    assert_eq!(
        std::fs::read(root.join("secret")).unwrap(),
        b"outside the directory"
    );
    assert!(!root.join("made").exists());

    // A pipe in the directory is not opened, and does not make the call
    // wait.
    let fifo = std::ffi::CString::new(root.join("inside/pipe").to_str().unwrap()).unwrap();
    assert_eq!(unsafe { libc::mkfifo(fifo.as_ptr(), 0o600) }, 0);
    assert_eq!(with(OPEN, 0, b"pipe", 0), EINVAL);
    assert_eq!(with(OPEN, 0, b"pipe", TO_WRITE), EINVAL);
}
