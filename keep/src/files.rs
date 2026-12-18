//! The tenant's directories: the directories of the host that a tenant
//! was given, each with what is in it. Trusted, as the rest of the host layer; the
//! gate passes its calls on to here (`Gate::file`, `Gate::named`), and has
//! checked that the memory of a call lies in the tenant's region.
//!
//! What keeps a tenant inside its directories:
//!
//! * No call takes a path. A file is named by a handle for an open
//!   directory and one name in it. A name is not empty, has no `/` in it,
//!   and is none of `.`, `..` and `..namedfork`, which macOS reads in a
//!   path as something else than a name. Whether some bytes are one name
//!   is not decided here: the names come from the gate (`named`), which
//!   gives none that the proven `checker::policy::one_name` does not
//!   accept (`named_asks` in `refinement/CheckerProof/Gate.lean`). The
//!   calls of `call` take no name.
//! * Nothing is opened through a symbolic link, whoever made the link: every
//!   open refuses one (`O_NOFOLLOW`). So every handle is for something
//!   that was reached from the directory step by step, each step one name
//!   down.
//! * No other call follows a symbolic link either. A link is looked at,
//!   read, renamed, removed and made as the link it is. What a link says
//!   is text that the tenant gets and makes something of among its own
//!   files; no call here goes where it points.
//! * Only files and directories are opened: no devices, no pipes, no
//!   sockets.
//! * A handle is a number into a table here. The first ones, from 0 on,
//!   are the directories themselves, which `keep` opened before the
//!   tenant started.
//! * A directory that was given to be read only is not written: no call
//!   changes what a handle is for that was reached from it, or what has a
//!   name there. That is held here, whatever the tenant's kernel does.
//!
//! A hard link inside the directory to a file outside it is that file:
//! whoever gives a tenant a directory gives it what is in it. And a tenant
//! puts into its directory what it likes: files, and symbolic links that
//! say anything, a place outside the directory too. The tenant does not
//! get there, but a program of the host that follows links in this
//! directory does, as it runs what a tenant wrote if it runs files from
//! there.

use crate::errors::{EBADF, EINVAL, EIO, EMFILE, ENAMETOOLONG, ENOENT, EPERM, EROFS, err, of};
use crate::os::{self, Raw};
use std::ffi::CString;
use std::sync::Mutex;
use std::sync::atomic::{AtomicUsize, Ordering};

/// Open the file or directory with the name `name`, in the directory
/// `handle`. `arg` says how: the flags below, and from bit 16 on
/// the permission bits for what is made. Returns the new handle.
pub const OPEN: u32 = 1;
/// Copy bytes of the file `handle`, from its byte `arg` on, into the call's
/// memory. Returns how many.
pub const READ: u32 = 2;
/// Copy the call's memory into the file `handle`, from its byte `arg` on.
/// Returns how many bytes.
pub const WRITE: u32 = 3;
/// Write what `handle` is into the call's memory, as six numbers of eight
/// bytes: 1 for a file or 2 for a directory, its size, its permission
/// bits, when it was last changed in nanoseconds since 1970, the number
/// the host knows it by, and how many names it has.
pub const STAT: u32 = 4;
/// Write names of the directory `handle` into the call's memory, leaving
/// out the first `arg` names. Each is two bytes for the name's length, one
/// byte for what it is (as `LOOK` says it, or 0 if the directory does not
/// say), eight bytes for the number the host knows it by, and the name.
/// Returns how many bytes were written: 0 when there are no more.
pub const LIST: u32 = 5;
/// Remove the file or the empty directory with the name `name` from the
/// directory `handle`.
pub const REMOVE: u32 = 6;
/// Forget `handle`.
pub const CLOSE: u32 = 7;
/// Make the file `handle` `arg` bytes long.
pub const TRUNCATE: u32 = 8;
/// Write what the name `name` is, in the directory `handle`, into the
/// call's memory, as `STAT` does. It is not opened for this. A symbolic link is itself, and is 3; anything else
/// that is neither a file nor a directory is 0.
pub const LOOK: u32 = 9;
/// Give what has the name `name` in the directory `handle` the new name
/// `other`, which is one in the directory with the handle `arg`. What has
/// the new name already is replaced.
pub const RENAME: u32 = 10;
/// Copy what the symbolic link with the name `name` in the directory
/// `handle` says into the call's memory. Returns how many bytes. The link is not followed: what
/// it says is for the tenant to make something of, among its own files.
pub const READ_LINK: u32 = 11;
/// Make a symbolic link with the name `name` in the directory `handle`.
/// The call's memory holds what the link says. No call here follows a link,
/// this one or any other.
pub const MAKE_LINK: u32 = 12;
/// Set the permission bits to `arg`: of the name `name` in the directory
/// `handle` (`named`), or of `handle` itself (`call`).
/// Not of the tenant's directory itself: that is as it was given.
pub const SET_MODE: u32 = 13;
/// Set when it was last changed to `arg`, in nanoseconds since 1970: for
/// the name `name` in the directory `handle` (`named`), or for `handle`
/// itself (`call`). Not for the tenant's directory
/// itself.
pub const SET_TIMES: u32 = 14;
/// Have the host write the file `handle` to where it keeps files.
pub const SYNC: u32 = 15;

/// `OPEN`: to write as well as to read.
pub const TO_WRITE: u64 = 1;
/// `OPEN`: make it if it is not there.
pub const CREATE: u64 = 2;
/// `OPEN`: with `CREATE`, fail if it is there.
pub const EXCLUSIVE: u64 = 4;
/// `OPEN`: a directory, not a file.
pub const DIRECTORY: u64 = 8;

/// Does the call `op` write into its memory? The others only read it.
pub fn writes_memory(op: u32) -> bool {
    matches!(op, READ | STAT | LIST | LOOK | READ_LINK)
}

/// How many handles there can be.
const MAX_HANDLES: usize = 4096;

/// An open file or directory, and whether it has the system's mark for
/// what came from elsewhere from this handle already (`os::mark`).
struct Open {
    fd: os::Owned,
    marked: bool,
    /// It was reached from a directory that is only to be read.
    read_only: bool,
}

/// The open files and directories, by handle. A handle that was closed is
/// `None` and can be given out again.
static HANDLES: Mutex<Vec<Option<Open>>> = Mutex::new(Vec::new());

/// The directory at `path`, open, to be given to the tenant with
/// [`set_directory`]. A system may ask something of such a directory, and
/// says what if this one is not so.
pub fn open_directory(path: &std::path::Path) -> std::io::Result<std::fs::File> {
    os::open_directory(path)
}

/// The file at `path`, open, to be given to the tenant as a directory is
/// ([`add_directory`]): one file, and nothing beside it. A call that
/// names something in it finds nothing, as the system says of a file.
pub fn open_file(path: &std::path::Path, read_only: bool) -> std::io::Result<std::fs::File> {
    os::open_file(path, read_only)
}

/// How many directories the tenant was given: the handles below this
/// number are theirs, and stay.
static GIVEN: AtomicUsize = AtomicUsize::new(0);

/// Make `directory` the tenant's only directory: handle 0.
pub fn set_directory(directory: std::fs::File) {
    if let Ok(mut handles) = HANDLES.lock() {
        handles.clear();
        GIVEN.store(0, Ordering::SeqCst);
    }
    add_directory(directory, false);
}

/// Give the tenant one more directory, or one file ([`open_file`]), to
/// read only with `read_only`: its handle, the next from 0 on. To be
/// called before the tenant starts.
pub fn add_directory(directory: std::fs::File, read_only: bool) -> u64 {
    let Ok(mut handles) = HANDLES.lock() else {
        return err(EIO);
    };
    let handle = GIVEN.fetch_add(1, Ordering::SeqCst);
    assert_eq!(
        handles.len(),
        handle,
        "a directory is given before any other handle is"
    );
    handles.push(Some(Open {
        fd: os::opened(directory),
        // The directory itself is as it was given.
        marked: true,
        read_only,
    }));
    handle as u64
}

/// Is `handle` one of the directories the tenant was given?
fn given(handle: u64) -> bool {
    handle < GIVEN.load(Ordering::SeqCst) as u64
}

/// Is the handle `handle` for something that is only to be read?
fn read_only(handles: &[Option<Open>], handle: u64) -> bool {
    usize::try_from(handle)
        .ok()
        .and_then(|i| handles.get(i))
        .and_then(|h| h.as_ref())
        .is_some_and(|h| h.read_only)
}

/// The descriptor of the handle `handle`, if it is one.
fn at(handles: &[Option<Open>], handle: u64) -> Option<Raw> {
    usize::try_from(handle)
        .ok()
        .and_then(|i| handles.get(i))
        .and_then(|h| h.as_ref())
        .map(|h| h.fd.raw())
}

/// A call's result for what the system said.
fn result(done: Result<(), i32>) -> u64 {
    match done {
        Ok(()) => 0,
        Err(error) => of(error),
    }
}

/// A call that takes no name. `memory` is the memory of the call, which
/// the caller knows to be memory of the tenant that may be read, and
/// written if `writes_memory(op)`.
pub fn call(op: u32, handle: u64, memory: &mut [u8], arg: u64) -> u64 {
    let Ok(mut handles) = HANDLES.lock() else {
        return err(EIO);
    };
    let Some(fd) = at(&handles, handle) else {
        return err(EBADF);
    };
    if matches!(op, WRITE | TRUNCATE | SET_MODE | SET_TIMES) && read_only(&handles, handle) {
        return err(EROFS);
    }
    match op {
        READ => {
            let Ok(offset) = i64::try_from(arg) else {
                return 0;
            };
            match os::read_at(fd, memory, offset) {
                Ok(n) => n as u64,
                Err(error) => of(error),
            }
        }
        WRITE => {
            let Ok(offset) = i64::try_from(arg) else {
                return err(EINVAL);
            };
            match os::write_at(fd, memory, offset) {
                Ok(n) => {
                    changed(&mut handles, handle);
                    n as u64
                }
                Err(error) => of(error),
            }
        }
        STAT => match os::stat(fd) {
            Ok(is) => say(memory, is),
            Err(error) => of(error),
        },
        LIST => list(fd, memory, arg),
        CLOSE => {
            // The directories themselves stay.
            if given(handle) {
                return err(EBADF);
            }
            handles[handle as usize] = None;
            0
        }
        TRUNCATE => {
            let Ok(size) = i64::try_from(arg) else {
                return err(EINVAL);
            };
            if let Err(error) = os::truncate(fd, size) {
                return of(error);
            }
            changed(&mut handles, handle);
            0
        }
        SET_MODE => {
            // The directory itself is as whoever gave it made it.
            if given(handle) {
                return err(EPERM);
            }
            // The nine bits, and the others as they are on the host.
            result(os::set_mode(fd, arg))
        }
        SET_TIMES => {
            // The directory itself is as whoever gave it made it.
            if given(handle) {
                return err(EPERM);
            }
            // When it was last read stays as it is.
            result(os::set_changed(fd, arg))
        }
        SYNC => result(os::sync(fd)),
        _ => err(EINVAL),
    }
}

/// A call on what has the name `name` in the directory `handle`, with
/// `other` as a second name where a call takes two. The caller knows
/// `name` to be one name, and `other` to be one name or empty: the gate
/// gives nothing else (`Gate::named`). These are the only names that the
/// calls here give to the host. `memory` is the memory of the call, as
/// for `call`.
pub fn named(op: u32, handle: u64, name: &[u8], other: &[u8], memory: &mut [u8], arg: u64) -> u64 {
    let Ok(mut handles) = HANDLES.lock() else {
        return err(EIO);
    };
    let Some(fd) = at(&handles, handle) else {
        return err(EBADF);
    };
    let Ok(name) = CString::new(name) else {
        return err(EINVAL);
    };
    // What is only to be read is not changed: nothing is made, removed or
    // renamed there, and nothing is opened to be written.
    let only_read = read_only(&handles, handle);
    let changes = match op {
        OPEN => arg & (TO_WRITE | CREATE) != 0,
        REMOVE | MAKE_LINK | SET_MODE | SET_TIMES => true,
        RENAME => true,
        _ => false,
    };
    if changes && (only_read || (op == RENAME && read_only(&handles, arg))) {
        return err(EROFS);
    }
    match op {
        OPEN => {
            // Room for a handle first: nothing is made that cannot be
            // handed out.
            if handles.len() >= MAX_HANDLES && handles.iter().all(|h| h.is_some()) {
                return err(EMFILE);
            }
            // What is neither a file nor a directory is not opened, so
            // that whoever is at the other end of a pipe of the host's
            // notices nothing. (It is looked at again when it is open: it
            // may have changed in between.)
            let before = os::stat_at(fd, &name);
            let there = before.is_ok();
            if matches!(before, Ok(is) if is[0] == 0) {
                return err(EINVAL);
            }
            let mode = ((arg >> 16) & 0o777) as u32;
            let directory = arg & DIRECTORY != 0;
            if directory
                && arg & CREATE != 0
                && let Err(error) = os::make_directory_at(fd, &name, mode)
                && (arg & EXCLUSIVE != 0 || error != os::EXISTS)
            {
                return of(error);
            }
            // Never through a symbolic link, and without waiting for
            // whoever is at the other end of a pipe.
            let how = os::How {
                directory,
                write: arg & TO_WRITE != 0,
                create: arg & CREATE != 0,
                exclusive: arg & EXCLUSIVE != 0,
                mode,
            };
            let opened = match os::open_at(fd, &name, &how) {
                Ok(opened) => opened,
                Err(error) => return of(error),
            };
            // Files and directories only.
            let Ok(is) = os::stat(opened.raw()) else {
                return err(EIO);
            };
            if is[0] != FILE && is[0] != DIRECTORY_IS {
                return err(EINVAL);
            }
            // What this call made is the tenant's work.
            let made = arg & CREATE != 0 && !there;
            if made {
                os::mark(opened.raw());
            }
            let open = Some(Open {
                fd: opened,
                marked: made,
                read_only: only_read,
            });
            match handles.iter().position(|h| h.is_none()) {
                Some(free) => {
                    handles[free] = open;
                    free as u64
                }
                None if handles.len() < MAX_HANDLES => {
                    handles.push(open);
                    handles.len() as u64 - 1
                }
                None => err(EMFILE),
            }
        }
        REMOVE => {
            // A file first. The system has an error for a directory that
            // is removed so: then as a directory.
            let first = match os::remove_at(fd, &name, false) {
                Ok(()) => return 0,
                Err(error) => error,
            };
            if first != os::REMOVING_A_DIRECTORY {
                return of(first);
            }
            match os::remove_at(fd, &name, true) {
                Ok(()) => 0,
                // Not a directory after all: on macOS, where the error
                // is the one for what is not permitted, it was that.
                Err(os::NOT_A_DIRECTORY) => err(EPERM),
                Err(error) => of(error),
            }
        }
        LOOK => match os::stat_at(fd, &name) {
            Ok(is) => say(memory, is),
            Err(error) => of(error),
        },
        RENAME => {
            let Ok(to) = CString::new(other) else {
                return err(EINVAL);
            };
            let Some(into) = at(&handles, arg) else {
                return err(EBADF);
            };
            // The name itself gets the new name, link or not.
            result(os::rename_at(fd, &name, into, &to))
        }
        READ_LINK => match os::read_link_at(fd, &name, memory) {
            Ok(n) => n as u64,
            Err(error) => of(error),
        },
        MAKE_LINK => {
            // What the link says is the call's memory.
            let says = &*memory;
            if says.is_empty() {
                return err(ENOENT);
            }
            // No longer than a link can be: not copied to find that out.
            if says.len() > 1023 {
                return err(ENAMETOOLONG);
            }
            let Ok(says) = CString::new(says) else {
                return err(EINVAL);
            };
            result(os::make_link_at(fd, &name, &says))
        }
        // The nine bits, and the others as they are on the host.
        SET_MODE => result(os::set_mode_at(fd, &name, arg)),
        // When it was last read stays as it is.
        SET_TIMES => result(os::set_changed_at(fd, &name, arg)),
        _ => err(EINVAL),
    }
}

/// The tenant changed the file `handle`: from now on it is the tenant's
/// work, and has the system's mark for that.
fn changed(handles: &mut [Option<Open>], handle: u64) {
    if let Some(Some(open)) = handles.get_mut(handle as usize)
        && !open.marked
    {
        os::mark(open.fd.raw());
        open.marked = true;
    }
}

/// What something is, as `STAT` and `LOOK` say it: the system's numbers
/// are the tenant's.
const FILE: u64 = os::FILE;
const DIRECTORY_IS: u64 = os::DIRECTORY;

/// Write the six numbers into `memory`: 1 for a file, 2 for a directory,
/// 3 for a symbolic link, 0 for anything else; its size; its permission
/// bits; when it was last changed, in nanoseconds since 1970; the number
/// the host knows it by; and how many names it has.
fn say(memory: &mut [u8], is: [u64; 6]) -> u64 {
    if memory.len() < 48 {
        return err(EINVAL);
    }
    for (i, v) in is.iter().enumerate() {
        memory[8 * i..8 * i + 8].copy_from_slice(&v.to_le_bytes());
    }
    0
}

/// The names in the directory `fd`, without the first `skip`, into
/// `memory`, one after another, as many as fit whole: two bytes of length,
/// what it is, the host's number for it, and the name. Returns how many
/// bytes were written.
fn list(fd: Raw, memory: &mut [u8], skip: u64) -> u64 {
    let (mut at, mut seen) = (0usize, 0u64);
    // Not even one name fits: that is not the end of the list.
    let mut no_room = false;
    let listed = os::list(fd, &mut |name, kind, number| {
        seen += 1;
        if seen <= skip {
            return true;
        }
        if at + 11 + name.len() > memory.len() {
            no_room = at == 0;
            return false;
        }
        memory[at..at + 2].copy_from_slice(&(name.len() as u16).to_le_bytes());
        memory[at + 2] = kind as u8;
        memory[at + 3..at + 11].copy_from_slice(&number.to_le_bytes());
        memory[at + 11..at + 11 + name.len()].copy_from_slice(name);
        at += 11 + name.len();
        true
    });
    match listed {
        Err(error) => of(error),
        Ok(()) if no_room => err(EINVAL),
        Ok(()) => at as u64,
    }
}
