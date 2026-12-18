//! A directory that a tenant was given to read only: the host layer's
//! file calls, through the gate, on such a directory beside one that may
//! be written. The host layer refuses what would change it, whatever the
//! tenant's kernel asks for.

mod tenant;

use keep::files::{
    CLOSE, CREATE, DIRECTORY, EXCLUSIVE, LIST, LOOK, MAKE_LINK, OPEN, READ, REMOVE, RENAME,
    SET_MODE, SET_TIMES, TO_WRITE, TRUNCATE, WRITE, add_directory, open_directory,
};
use std::path::{Path, PathBuf};
use tenant::file as call;

const EBADF: u64 = -9i64 as u64;
const EROFS: u64 = -30i64 as u64;

/// A call with `bytes` as its memory.
fn with(op: u32, handle: u64, bytes: &[u8], arg: u64) -> u64 {
    let mut memory = bytes.to_vec();
    call(op, handle, &mut memory, arg)
}

/// The names in the directory `handle`, sorted.
fn names(handle: u64) -> Vec<String> {
    let mut memory = vec![0u8; 4096];
    let n = call(LIST, handle, &mut memory, 0) as usize;
    assert!(n <= memory.len(), "{n:#x}");
    let (mut names, mut at) = (Vec::new(), 0);
    while at < n {
        let length = u16::from_le_bytes([memory[at], memory[at + 1]]) as usize;
        names.push(String::from_utf8(memory[at + 11..at + 11 + length].to_vec()).unwrap());
        at += 11 + length;
    }
    names.sort();
    names
}

/// A new directory that can be given to a tenant: on Windows it has to
/// tell names apart that differ in case only.
fn directory(at: &Path) {
    std::fs::create_dir_all(at).unwrap();
    #[cfg(windows)]
    assert!(
        std::process::Command::new("fsutil.exe")
            .args(["file", "setCaseSensitiveInfo"])
            .arg(at)
            .arg("enable")
            .output()
            .unwrap()
            .status
            .success()
    );
}

// One test: the table of handles is one for the whole process.
#[test]
fn a_directory_to_read_is_not_written() {
    let root = PathBuf::from(env!("CARGO_TARGET_TMPDIR")).join("files-read-test");
    let _ = std::fs::remove_dir_all(&root);
    directory(&root.join("written"));
    directory(&root.join("read"));
    directory(&root.join("read/sub"));
    std::fs::write(root.join("written/a"), "may be changed").unwrap();
    std::fs::write(root.join("read/r"), "only read").unwrap();
    std::fs::write(root.join("read/sub/s"), "nor this").unwrap();
    // The directories are given before the tenant starts, and their
    // handles are the numbers from 0 on.
    let written = add_directory(open_directory(&root.join("written")).unwrap(), false);
    let only = add_directory(open_directory(&root.join("read")).unwrap(), true);
    assert_eq!((written, only), (0, 1));

    // What is in it is read.
    assert_eq!(names(only), ["r", "sub"]);
    let r = with(OPEN, only, b"r", 0);
    assert!(r < 4096, "{r:#x}");
    let mut bytes = [0u8; 16];
    assert_eq!(call(READ, r, &mut bytes, 0), 9);
    assert_eq!(&bytes[..9], b"only read");
    let mut is = [0u8; 48];
    is[..1].copy_from_slice(b"r");
    assert_eq!(call(LOOK, only, &mut is, 1), 0);
    assert_eq!(u64::from_le_bytes(is[8..16].try_into().unwrap()), 9);

    // No call changes it: not through the file that was opened,
    assert_eq!(with(WRITE, r, b"x", 0), EROFS);
    assert_eq!(with(TRUNCATE, r, b"", 0), EROFS);
    assert_eq!(with(SET_MODE, r, b"", 0o600), EROFS);
    assert_eq!(with(SET_TIMES, r, b"", 1_000_000_000), EROFS);
    // not by a name in the directory,
    assert_eq!(with(OPEN, only, b"r", TO_WRITE), EROFS);
    assert_eq!(with(OPEN, only, b"new", CREATE | 0o600 << 16), EROFS);
    assert_eq!(
        with(OPEN, only, b"new", TO_WRITE | CREATE | EXCLUSIVE),
        EROFS
    );
    assert_eq!(
        with(OPEN, only, b"dir", DIRECTORY | CREATE | 0o700 << 16),
        EROFS
    );
    assert_eq!(with(REMOVE, only, b"r", 0), EROFS);
    assert_eq!(with(REMOVE, only, b"sub", 0), EROFS);
    assert_eq!(with(MAKE_LINK, only, b"link/r", 0), EROFS);
    assert_eq!(with(SET_MODE, only, b"r", 0o600), EROFS);
    assert_eq!(with(SET_TIMES, only, b"r", 1_000_000_000), EROFS);
    // not by a rename out of it, within it, or into it,
    assert_eq!(with(RENAME, only, b"r/taken", written), EROFS);
    assert_eq!(with(RENAME, only, b"r/other", only), EROFS);
    assert_eq!(with(RENAME, written, b"a/put", only), EROFS);
    // and not in a directory that was reached from it.
    let sub = with(OPEN, only, b"sub", DIRECTORY);
    assert!(sub < 4096, "{sub:#x}");
    assert_eq!(names(sub), ["s"]);
    assert_eq!(with(OPEN, sub, b"s", TO_WRITE), EROFS);
    assert_eq!(with(OPEN, sub, b"new", TO_WRITE | CREATE), EROFS);
    assert_eq!(with(REMOVE, sub, b"s", 0), EROFS);
    assert_eq!(with(RENAME, sub, b"s/out", written), EROFS);
    assert_eq!(with(RENAME, written, b"a/in", sub), EROFS);
    assert_eq!(with(SET_MODE, sub, b"", 0o700), EROFS);
    let s = with(OPEN, sub, b"s", 0);
    assert_eq!(with(WRITE, s, b"x", 0), EROFS);

    // The directories themselves stay, both of them.
    assert_eq!(with(CLOSE, only, b"", 0), EBADF);
    assert_eq!(with(CLOSE, written, b"", 0), EBADF);
    for handle in [r, s, sub] {
        assert_eq!(with(CLOSE, handle, b"", 0), 0);
    }

    // It is as it was.
    assert_eq!(std::fs::read(root.join("read/r")).unwrap(), b"only read");
    assert_eq!(std::fs::read(root.join("read/sub/s")).unwrap(), b"nor this");
    assert_eq!(std::fs::read_dir(root.join("read")).unwrap().count(), 2);
    assert_eq!(std::fs::read_dir(root.join("read/sub")).unwrap().count(), 1);

    // The other directory is written, and renamed in.
    let w = with(OPEN, written, b"new", TO_WRITE | CREATE | 0o600 << 16);
    assert_eq!(with(WRITE, w, b"written", 0), 7);
    assert_eq!(with(CLOSE, w, b"", 0), 0);
    assert_eq!(with(RENAME, written, b"a/b", written), 0);
    assert_eq!(names(written), ["b", "new"]);
    assert_eq!(std::fs::read(root.join("written/new")).unwrap(), b"written");
}
