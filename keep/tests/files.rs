//! The file calls on a real directory, as a tenant makes them: through the
//! gate, which lets only one name through as a name, to the trusted host
//! layer (`keep/src/files.rs`). What they do, and what is refused so
//! that a tenant stays inside its directory.

mod tenant;

use keep::files::{
    CLOSE, CREATE, DIRECTORY, EXCLUSIVE, LIST, LOOK, MAKE_LINK, OPEN, READ, READ_LINK, REMOVE,
    RENAME, SET_MODE, SET_TIMES, STAT, SYNC, TO_WRITE, TRUNCATE, WRITE, open_directory,
    set_directory,
};
#[cfg(unix)]
use std::os::unix::fs::{MetadataExt, PermissionsExt};
use std::path::PathBuf;
use tenant::file as call;

const EPERM: u64 = -1i64 as u64;
const ENOENT: u64 = -2i64 as u64;
const ENAMETOOLONG: u64 = -36i64 as u64;
const EBADF: u64 = -9i64 as u64;
const EEXIST: u64 = -17i64 as u64;
const ENOTDIR: u64 = -20i64 as u64;
const EINVAL: u64 = -22i64 as u64;
const ELOOP: u64 = -40i64 as u64;
const ENOTEMPTY: u64 = -39i64 as u64;
#[cfg(not(target_os = "macos"))]
const ENOTSUP: u64 = -95i64 as u64;

/// macOS's mark on `path` for what came from elsewhere, if it has one.
/// Linux has no such mark.
#[cfg(target_os = "macos")]
fn mark(path: &std::path::Path) -> Option<String> {
    let c = std::ffi::CString::new(path.to_str().unwrap()).unwrap();
    let mut says = [0u8; 128];
    let n = unsafe {
        libc::getxattr(
            c.as_ptr(),
            c"com.apple.quarantine".as_ptr(),
            says.as_mut_ptr().cast(),
            says.len(),
            0,
            libc::XATTR_NOFOLLOW,
        )
    };
    (n >= 0).then(|| String::from_utf8_lossy(&says[..n as usize]).into_owned())
}

/// Windows's mark on `path` for what came from elsewhere, if it has one:
/// a stream of the file.
#[cfg(windows)]
fn mark(path: &std::path::Path) -> Option<String> {
    std::fs::read_to_string(format!("{}:Zone.Identifier", path.display())).ok()
}

/// When `path` was last changed: the seconds since 1970, and the
/// nanoseconds beyond them.
fn changed(path: &std::path::Path) -> (u64, u32) {
    let since = std::fs::metadata(path)
        .unwrap()
        .modified()
        .unwrap()
        .duration_since(std::time::UNIX_EPOCH)
        .unwrap();
    (since.as_secs(), since.subsec_nanos())
}

/// A call with `bytes` as its memory.
fn with(op: u32, handle: u64, bytes: &[u8], arg: u64) -> u64 {
    let mut memory = bytes.to_vec();
    call(op, handle, &mut memory, arg)
}

/// The names in the directory `handle`, sorted, each with what the
/// directory says it is.
fn listed(handle: u64) -> Vec<(String, u8)> {
    let mut names = Vec::new();
    loop {
        // Room for a few names only, so that it takes several calls.
        let mut memory = [0u8; 48];
        let n = call(LIST, handle, &mut memory, names.len() as u64) as usize;
        if n == 0 {
            break;
        }
        let mut at = 0;
        while at < n {
            let len = u16::from_le_bytes([memory[at], memory[at + 1]]) as usize;
            let number = u64::from_le_bytes(memory[at + 3..at + 11].try_into().unwrap());
            assert_ne!(number, 0);
            let name = String::from_utf8(memory[at + 11..at + 11 + len].to_vec()).unwrap();
            names.push((name, memory[at + 2]));
            at += 11 + len;
        }
    }
    names.sort();
    names
}

/// The names in the directory `handle`, sorted.
fn names(handle: u64) -> Vec<String> {
    listed(handle).into_iter().map(|(name, _)| name).collect()
}

/// What `LOOK` says about `name` in the directory `handle`: the six
/// numbers, or the error.
fn look(handle: u64, name: &[u8]) -> Result<[u64; 6], u64> {
    let mut memory = [0u8; 300];
    memory[..name.len()].copy_from_slice(name);
    match call(LOOK, handle, &mut memory, name.len() as u64) {
        0 => Ok(core::array::from_fn(|i| {
            u64::from_le_bytes(memory[8 * i..8 * i + 8].try_into().unwrap())
        })),
        error => Err(error),
    }
}

/// What the link `name` in the directory `handle` says.
fn read_link(handle: u64, name: &[u8]) -> Result<Vec<u8>, u64> {
    let mut memory = [0u8; 300];
    memory[..name.len()].copy_from_slice(name);
    let n = call(READ_LINK, handle, &mut memory, name.len() as u64);
    if n > 300 {
        return Err(n);
    }
    Ok(memory[..n as usize].to_vec())
}

// One test: the table of handles is one for the whole process.
#[test]
fn file_calls_stay_in_the_directory() {
    let root = PathBuf::from(env!("CARGO_TARGET_TMPDIR")).join("files-test");
    let _ = std::fs::remove_dir_all(&root);
    std::fs::create_dir_all(root.join("inside")).unwrap();
    // On Windows a tenant's directory has to tell names apart that differ
    // in case only, and is refused until it does. A directory that is
    // made in it does too.
    #[cfg(windows)]
    {
        let refused = open_directory(&root.join("inside"))
            .unwrap_err()
            .to_string();
        assert!(refused.contains("setCaseSensitiveInfo"), "{refused}");
        let told = std::process::Command::new("fsutil.exe")
            .args(["file", "setCaseSensitiveInfo"])
            .arg(root.join("inside"))
            .arg("enable")
            .output()
            .unwrap();
        assert!(told.status.success(), "{told:?}");
    }
    std::fs::create_dir_all(root.join("inside/deeper")).unwrap();
    std::fs::write(root.join("secret"), "outside the directory").unwrap();
    std::fs::write(root.join("inside/a"), "hello").unwrap();
    #[cfg(unix)]
    {
        std::os::unix::fs::symlink("../secret", root.join("inside/to-file")).unwrap();
        std::os::unix::fs::symlink("..", root.join("inside/to-dir")).unwrap();
        std::os::unix::fs::symlink("/", root.join("inside/to-root")).unwrap();
    }
    set_directory(open_directory(&root.join("inside")).unwrap());
    // Windows lets not everyone make its own links: there they are made
    // as a tenant makes them.
    #[cfg(windows)]
    for link in [&b"to-file/../secret"[..], b"to-dir/..", b"to-root//"] {
        assert_eq!(with(MAKE_LINK, 0, link, 0), 0, "{link:?}");
    }
    #[cfg(unix)]
    let given = std::fs::metadata(root.join("inside"))
        .unwrap()
        .permissions()
        .mode()
        & 0o7777;

    // What is there, and a file of it.
    assert_eq!(names(0), ["a", "deeper", "to-dir", "to-file", "to-root"]);
    let a = with(OPEN, 0, b"a", 0);
    assert_eq!(a, 1);
    let mut memory = [0u8; 8];
    assert_eq!(call(READ, a, &mut memory, 0), 5);
    assert_eq!(&memory[..5], b"hello");
    assert_eq!(call(READ, a, &mut memory, 3), 2);
    assert_eq!(&memory[..2], b"lo");
    let mut stat = [0u8; 48];
    assert_eq!(call(STAT, a, &mut stat, 0), 0);
    assert_eq!(u64::from_le_bytes(stat[0..8].try_into().unwrap()), 1);
    assert_eq!(u64::from_le_bytes(stat[8..16].try_into().unwrap()), 5);
    #[cfg(unix)]
    assert_eq!(
        u64::from_le_bytes(stat[32..40].try_into().unwrap()),
        std::fs::metadata(root.join("inside/a")).unwrap().ino()
    );
    assert_ne!(u64::from_le_bytes(stat[32..40].try_into().unwrap()), 0);
    assert_eq!(u64::from_le_bytes(stat[40..48].try_into().unwrap()), 1);
    assert_eq!(call(STAT, a, &mut [0u8; 47], 0), EINVAL);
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
        b"..namedfork",
        b"..NamedFork",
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
    // What the tenant made has the system's mark for what came from
    // elsewhere, as a download has. On macOS: flags, a time, and who. What
    // it found there and only read has none.
    #[cfg(target_os = "macos")]
    {
        for made in ["inside/made", "inside/made/new"] {
            let says = mark(&root.join(made)).unwrap_or_else(|| panic!("{made} has no mark"));
            assert!(
                says.starts_with("0081;") && says.ends_with(";keep;"),
                "{says}"
            );
        }
        assert_eq!(mark(&root.join("inside/a")), None);
        assert_eq!(mark(&root.join("inside")), None);
        assert_eq!(mark(&root.join("secret")), None);
    }
    // On Windows: that it is from the Internet. A directory has none.
    #[cfg(windows)]
    {
        let says = mark(&root.join("inside/made/new")).expect("no mark");
        assert!(says.contains("ZoneId=3"), "{says}");
        assert_eq!(mark(&root.join("inside/a")), None);
    }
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

    // Looking at a name does not open it, and does not follow a link.
    assert_eq!(
        listed(0),
        [
            ("a".to_string(), 1),
            ("deeper".to_string(), 2),
            ("to-dir".to_string(), 3),
            ("to-root".to_string(), 3)
        ]
    );
    let is = look(0, b"a").unwrap();
    assert_eq!((is[0], is[1], is[5]), (1, 5, 1));
    assert_eq!(look(0, b"deeper").unwrap()[0], 2);
    assert_eq!(look(0, b"to-root").unwrap()[0], 3);
    assert_eq!(look(0, b"missing"), Err(ENOENT));
    for name in [
        &b""[..],
        b".",
        b"..",
        b"deeper/..",
        b"/etc",
        b"to-dir/secret",
    ] {
        assert_eq!(look(0, name), Err(EINVAL), "{name:?}");
        assert_eq!(read_link(0, name), Err(EINVAL), "{name:?}");
        // Without a name it is for the handle itself, and the directory
        // itself is not the tenant's to change: it stays as it was given.
        let refused = if name.is_empty() { EPERM } else { EINVAL };
        assert_eq!(with(SET_MODE, 0, name, 0o777), refused, "{name:?}");
        assert_eq!(with(SET_TIMES, 0, name, 1_000_000_000), refused, "{name:?}");
    }
    // The permission bits of what has the path `path` from the root. On
    // Windows the file system has none: they are what a tenant sees.
    #[cfg(unix)]
    let mode = |path: &str| {
        std::fs::symlink_metadata(root.join(path))
            .unwrap()
            .permissions()
            .mode()
            & 0o7777
    };
    #[cfg(windows)]
    let mode = |path: &str| look(0, path.strip_prefix("inside/").unwrap().as_bytes()).unwrap()[2];
    #[cfg(unix)]
    assert_eq!(mode("inside"), given);
    assert_eq!(with(LOOK, 0, b"a", 2), EINVAL);
    let mut short = [0u8; 47];
    short[0] = b'a';
    assert_eq!(call(LOOK, 0, &mut short, 1), EINVAL);

    // A link says what it says, to the tenant. It is not followed.
    assert_eq!(read_link(0, b"to-root").unwrap(), b"/");
    assert_eq!(read_link(0, b"to-dir").unwrap(), b"..");
    assert_eq!(read_link(0, b"a"), Err(EINVAL));
    // A link is made as the tenant likes it, and still not followed.
    assert_eq!(with(MAKE_LINK, 0, b"out/../secret", 0), 0);
    assert_eq!(read_link(0, b"out").unwrap(), b"../secret");
    assert_eq!(with(MAKE_LINK, 0, b"out/elsewhere", 0), EEXIST);
    assert_eq!(with(OPEN, 0, b"out", 0), ELOOP);
    assert_eq!(with(OPEN, 0, b"out", TO_WRITE | CREATE), ELOOP);
    for refused in [&b"no-slash"[..], b"/x", b"../x", b"./x", b"name/"] {
        let error = with(MAKE_LINK, 0, refused, 0);
        assert!(error == EINVAL || error == ENOENT, "{refused:?}");
    }
    // Permission bits and the time of the last change are those of the
    // link, not of the file it points to.
    #[cfg(unix)]
    let secret_mode = || {
        std::fs::metadata(root.join("secret"))
            .unwrap()
            .permissions()
            .mode()
    };
    #[cfg(unix)]
    let before_mode = secret_mode();
    let before_time = changed(&root.join("secret"));
    // A link has permission bits of its own on macOS. On Linux and on
    // Windows it has none, and the call is refused.
    #[cfg(target_os = "macos")]
    assert_eq!(with(SET_MODE, 0, b"out", 0o700), 0);
    #[cfg(not(target_os = "macos"))]
    assert_eq!(with(SET_MODE, 0, b"out", 0o700), ENOTSUP);
    assert_eq!(with(SET_TIMES, 0, b"out", 1_000_000_000), 0);
    #[cfg(unix)]
    assert_eq!(secret_mode(), before_mode);
    assert_eq!(changed(&root.join("secret")), before_time);
    // Of a file, by its name or by its handle. Only the nine bits.
    assert_eq!(with(SET_MODE, 0, b"a", 0o7640), 0);
    assert_eq!(mode("inside/a"), 0o640);
    // The other bits are not the tenant's to set, and stay as the host
    // has them.
    #[cfg(unix)]
    {
        std::fs::set_permissions(
            root.join("inside/deeper"),
            std::fs::Permissions::from_mode(0o2755),
        )
        .unwrap();
        assert_eq!(with(SET_MODE, 0, b"deeper", 0o700), 0);
        assert_eq!(mode("inside/deeper"), 0o2700);
    }
    assert_eq!(with(SET_MODE, 0, b"deeper", 0o755), 0);
    // A link that says more than a link can is refused before anything
    // is made of it.
    let mut long = b"long/".to_vec();
    long.extend([b'x'; 1024]);
    assert_eq!(with(MAKE_LINK, 0, &long, 0), ENAMETOOLONG);
    assert_eq!(look(0, b"long"), Err(ENOENT));
    // A list that has no room for one name says so, and not that the
    // directory is empty.
    assert_eq!(call(LIST, 0, &mut [0u8; 8], 0), EINVAL);
    assert_eq!(with(SET_TIMES, 0, b"a", 5_000_000_007), 0);
    // Windows keeps times in tenths of microseconds.
    let nanoseconds = if cfg!(windows) { 0 } else { 7 };
    assert_eq!(changed(&root.join("inside/a")), (5, nanoseconds));
    let a = with(OPEN, 0, b"a", TO_WRITE);
    assert_eq!(with(SET_MODE, a, b"", 0o600), 0);
    assert_eq!(mode("inside/a"), 0o600);
    assert_eq!(with(SET_TIMES, a, b"", 9_000_000_000), 0);
    assert_eq!(changed(&root.join("inside/a")).0, 9);
    assert_eq!(with(SYNC, a, b"", 0), 0);
    // Open to be written is not written: no mark. Written, it is the
    // tenant's work from then on.
    #[cfg(any(target_os = "macos", windows))]
    assert_eq!(mark(&root.join("inside/a")), None);
    assert_eq!(with(WRITE, a, b"h", 0), 1);
    #[cfg(any(target_os = "macos", windows))]
    assert!(mark(&root.join("inside/a")).is_some());
    assert_eq!(with(CLOSE, a, b"", 0), 0);
    assert_eq!(with(SYNC, a, b"", 0), EBADF);

    // A new name, in the same directory or in another one of the
    // tenant's. No path, no way up.
    let deeper = with(OPEN, 0, b"deeper", DIRECTORY);
    assert_eq!(with(RENAME, 0, b"a/b", 0), 0);
    assert_eq!(names(0), ["b", "deeper", "out", "to-dir", "to-root"]);
    assert_eq!(with(RENAME, 0, b"b/c", deeper), 0);
    assert_eq!(names(deeper), ["c"]);
    assert_eq!(
        std::fs::read(root.join("inside/deeper/c")).unwrap(),
        b"hello"
    );
    // A link gets the new name itself, not what it points to.
    assert_eq!(with(RENAME, 0, b"out/moved", deeper), 0);
    assert_eq!(read_link(deeper, b"moved").unwrap(), b"../secret");
    assert_eq!(with(RENAME, deeper, b"missing/x", 0), ENOENT);
    for refused in [
        &b"c"[..],
        b"c/",
        b"/c",
        b"c/..",
        b"c/.",
        b"../secret/c",
        b"c/../x",
        b"c/x/y",
        b"./x",
    ] {
        assert_eq!(with(RENAME, deeper, refused, 0), EINVAL, "{refused:?}");
    }
    assert_eq!(with(RENAME, deeper, b"c/x", 77), EBADF);
    assert_eq!(with(RENAME, deeper, b"c/x", u64::MAX), EBADF);
    assert_eq!(with(RENAME, deeper, b"c/a", 0), 0);
    assert_eq!(with(REMOVE, deeper, b"moved", 0), 0);
    assert_eq!(with(CLOSE, deeper, b"", 0), 0);
    assert_eq!(names(0), ["a", "deeper", "to-dir", "to-root"]);

    // Nothing outside the directory has changed.
    assert_eq!(
        std::fs::read(root.join("secret")).unwrap(),
        b"outside the directory"
    );
    assert!(!root.join("made").exists());
    assert_eq!(
        std::fs::read_dir(&root).unwrap().count(),
        2,
        "something is beside the directory and the secret"
    );

    // A pipe in the directory is not opened, and does not make the call
    // wait.
    #[cfg(unix)]
    {
        let fifo = std::ffi::CString::new(root.join("inside/pipe").to_str().unwrap()).unwrap();
        assert_eq!(unsafe { libc::mkfifo(fifo.as_ptr(), 0o600) }, 0);
        assert_eq!(with(OPEN, 0, b"pipe", 0), EINVAL);
        assert_eq!(with(OPEN, 0, b"pipe", TO_WRITE), EINVAL);
        assert_eq!(look(0, b"pipe").unwrap()[0], 0);
    }

    // On Windows: names that differ in case only are two names, and what
    // Windows gives a meaning of its own in a name is no name.
    #[cfg(windows)]
    {
        assert_eq!(look(0, b"A"), Err(ENOENT));
        let upper = with(OPEN, 0, b"A", TO_WRITE | CREATE | EXCLUSIVE | 0o600 << 16);
        assert_eq!(with(WRITE, upper, b"other", 0), 5);
        assert_eq!(with(CLOSE, upper, b"", 0), 0);
        assert_eq!(std::fs::read(root.join("inside/a")).unwrap(), b"hello");
        assert_eq!(std::fs::read(root.join("inside/A")).unwrap(), b"other");
        assert_eq!(look(0, b"A").unwrap()[2], 0o600);
        for name in [
            &b"a:stream"[..],
            b"a\\b",
            b"deeper\\c",
            b"a*",
            b"a?",
            b"a.",
            b"a ",
            b"\xff",
        ] {
            assert_eq!(with(OPEN, 0, name, TO_WRITE | CREATE), EINVAL, "{name:?}");
            assert_eq!(look(0, name), Err(EINVAL), "{name:?}");
        }
    }
}
