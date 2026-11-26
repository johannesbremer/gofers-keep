//! The tenant's directory: one directory of the host that a tenant may be
//! given, with what is in it. Trusted, as the rest of the host layer; the
//! gate passes its calls on to here (`Gate::file`), and has checked that
//! the memory of a call lies in the tenant's region.
//!
//! What keeps a tenant inside the directory:
//!
//! * No call takes a path. A file is named by a handle for an open
//!   directory and one name in it. A name is not empty, has no `/` in it,
//!   and is none of `.`, `..` and `..namedfork`, which macOS reads in a
//!   path as something else than a name.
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
//! * A handle is a number into a table here. The first one, 0, is the
//!   directory itself, which `keep` opened before the tenant started.
//!
//! A hard link inside the directory to a file outside it is that file:
//! whoever gives a tenant a directory gives it what is in it. And a tenant
//! puts into its directory what it likes: files, and symbolic links that
//! say anything, a place outside the directory too. The tenant does not
//! get there, but a program of the host that follows links in this
//! directory does, as it runs what a tenant wrote if it runs files from
//! there.

use crate::errors::{EBADF, EINVAL, EIO, EMFILE, ENAMETOOLONG, ENOENT, EPERM, err, last};
use std::ffi::CString;
use std::os::fd::{AsRawFd, FromRawFd, OwnedFd};
use std::sync::Mutex;

/// Open the file or directory with the name in the call's memory, in the
/// directory `handle`. `arg` says how: the flags below, and from bit 16 on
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
/// Remove the file or the empty directory with the name in the call's
/// memory from the directory `handle`.
pub const REMOVE: u32 = 6;
/// Forget `handle`.
pub const CLOSE: u32 = 7;
/// Make the file `handle` `arg` bytes long.
pub const TRUNCATE: u32 = 8;
/// Write what the name in the first `arg` bytes of the call's memory is,
/// in the directory `handle`, into the call's memory, as `STAT` does. It is
/// not opened for this. A symbolic link is itself, and is 3; anything else
/// that is neither a file nor a directory is 0.
pub const LOOK: u32 = 9;
/// Give a new name to what is in the directory `handle`. The call's memory
/// holds its name, a `/`, and the new name, which is one in the directory
/// with the handle `arg`. What has the new name already is replaced.
pub const RENAME: u32 = 10;
/// Copy what the symbolic link says, whose name is in the first `arg` bytes
/// of the call's memory and which is in the directory `handle`, into the
/// call's memory. Returns how many bytes. The link is not followed: what
/// it says is for the tenant to make something of, among its own files.
pub const READ_LINK: u32 = 11;
/// Make a symbolic link in the directory `handle`. The call's memory holds
/// its name, a `/`, and what the link says. No call here follows a link,
/// this one or any other.
pub const MAKE_LINK: u32 = 12;
/// Set the permission bits to `arg`: of the name in the call's memory, in
/// the directory `handle`, or of `handle` itself if the memory is empty.
/// Not of the tenant's directory itself: that is as it was given.
pub const SET_MODE: u32 = 13;
/// Set when it was last changed to `arg`, in nanoseconds since 1970: for
/// the name in the call's memory, in the directory `handle`, or for
/// `handle` itself if the memory is empty. Not for the tenant's directory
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

/// An open file or directory, and whether it has macOS's mark for what
/// came from elsewhere from this handle already.
struct Open {
    fd: OwnedFd,
    marked: bool,
}

/// The open files and directories, by handle. A handle that was closed is
/// `None` and can be given out again.
static HANDLES: Mutex<Vec<Option<Open>>> = Mutex::new(Vec::new());

/// Give the open file or directory `fd` macOS's mark for what came from
/// elsewhere (`com.apple.quarantine`), as a browser gives it to what it
/// downloads: macOS then asks before it opens such a file as a program.
/// What a tenant makes or writes in its directory gets it, since a tenant
/// puts there what it likes and the user may open it. Where the host's
/// file system keeps no such marks, there is none.
fn mark(fd: i32) {
    // Flags, the time in seconds since 1970 in hexadecimal, and who.
    let now = std::time::SystemTime::now()
        .duration_since(std::time::UNIX_EPOCH)
        .map_or(0, |t| t.as_secs());
    let says = format!("0081;{now:08x};keep;");
    unsafe {
        libc::fsetxattr(
            fd,
            c"com.apple.quarantine".as_ptr(),
            says.as_ptr().cast(),
            says.len(),
            0,
            0,
        )
    };
}

/// Make `directory` the tenant's directory: handle 0.
pub fn set_directory(directory: std::fs::File) {
    if let Ok(mut handles) = HANDLES.lock() {
        handles.clear();
        handles.push(Some(Open {
            fd: OwnedFd::from(directory),
            // The directory itself is as it was given.
            marked: true,
        }));
    }
}

/// The one name in `memory`, if it is one: not empty, not too long, without
/// `/` and without a zero byte, and none of `.`, `..` and `..namedfork`.
fn name(memory: &[u8]) -> Option<CString> {
    if memory.is_empty() || memory.len() > 255 || memory == b"." || memory == b".." {
        return None;
    }
    if memory.contains(&b'/') {
        return None;
    }
    // macOS reads a path that ends in `..namedfork/rsrc` as another part
    // of the file before it. No call here takes a path, so that reading
    // is never asked for; but a directory of this name would hold files
    // that no program of the host reaches by their paths, not even to
    // remove them.
    if memory.eq_ignore_ascii_case(b"..namedfork") {
        return None;
    }
    CString::new(memory).ok()
}

/// The two parts of `memory` around its first `/`.
fn halves(memory: &[u8]) -> Option<(&[u8], &[u8])> {
    let at = memory.iter().position(|b| *b == b'/')?;
    Some((&memory[..at], &memory[at + 1..]))
}

/// A call. `memory` is the memory of the call, which the caller knows to
/// be memory of the tenant that may be read, and written if
/// `writes_memory(op)`.
pub fn call(op: u32, handle: u64, memory: &mut [u8], arg: u64) -> u64 {
    let Ok(mut handles) = HANDLES.lock() else {
        return err(EIO);
    };
    let Some(fd) = usize::try_from(handle)
        .ok()
        .and_then(|i| handles.get(i))
        .and_then(|h| h.as_ref())
        .map(|h| h.fd.as_raw_fd())
    else {
        return err(EBADF);
    };
    match op {
        OPEN => {
            let Some(name) = name(memory) else {
                return err(EINVAL);
            };
            // Room for a handle first: nothing is made that cannot be
            // handed out.
            if handles.len() >= MAX_HANDLES && handles.iter().all(|h| h.is_some()) {
                return err(EMFILE);
            }
            // What is neither a file nor a directory is not opened, so
            // that whoever is at the other end of a pipe of the host's
            // notices nothing. (It is looked at again when it is open: it
            // may have changed in between.)
            let mut st: libc::stat = unsafe { core::mem::zeroed() };
            let flags = libc::AT_SYMLINK_NOFOLLOW;
            let there = unsafe { libc::fstatat(fd, name.as_ptr(), &mut st, flags) } == 0;
            if there && what(&st)[0] == 0 {
                return err(EINVAL);
            }
            let mode = ((arg >> 16) & 0o777) as libc::c_uint;
            let directory = arg & DIRECTORY != 0;
            if directory && arg & CREATE != 0 {
                let made = unsafe { libc::mkdirat(fd, name.as_ptr(), mode as libc::mode_t) };
                let there = std::io::Error::last_os_error().raw_os_error() == Some(libc::EEXIST);
                if made != 0 && (arg & EXCLUSIVE != 0 || !there) {
                    return last();
                }
            }
            // Never through a symbolic link, and without waiting for
            // whoever is at the other end of a pipe.
            let mut flags = libc::O_NOFOLLOW | libc::O_CLOEXEC | libc::O_NONBLOCK;
            if directory {
                flags |= libc::O_RDONLY | libc::O_DIRECTORY;
            } else {
                flags |= if arg & TO_WRITE != 0 {
                    libc::O_RDWR
                } else {
                    libc::O_RDONLY
                };
                if arg & CREATE != 0 {
                    flags |= libc::O_CREAT;
                    if arg & EXCLUSIVE != 0 {
                        flags |= libc::O_EXCL;
                    }
                }
            }
            let opened = unsafe { libc::openat(fd, name.as_ptr(), flags, mode) };
            if opened < 0 {
                return last();
            }
            let opened = unsafe { OwnedFd::from_raw_fd(opened) };
            // Files and directories only.
            let Some(is) = stat(opened.as_raw_fd()) else {
                return err(EIO);
            };
            if is[0] != FILE && is[0] != DIRECTORY_IS {
                return err(EINVAL);
            }
            // What this call made is the tenant's work.
            let made = arg & CREATE != 0 && !there;
            if made {
                mark(opened.as_raw_fd());
            }
            let open = Some(Open {
                fd: opened,
                marked: made,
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
        READ => {
            let Ok(offset) = libc::off_t::try_from(arg) else {
                return 0;
            };
            let n = unsafe { libc::pread(fd, memory.as_mut_ptr().cast(), memory.len(), offset) };
            if n < 0 { last() } else { n as u64 }
        }
        WRITE => {
            let Ok(offset) = libc::off_t::try_from(arg) else {
                return err(EINVAL);
            };
            let n = unsafe { libc::pwrite(fd, memory.as_ptr().cast(), memory.len(), offset) };
            if n < 0 {
                return last();
            }
            changed(&mut handles, handle);
            n as u64
        }
        STAT => {
            let Some(is) = stat(fd) else {
                return last();
            };
            say(memory, is)
        }
        LIST => list(fd, memory, arg),
        REMOVE => {
            let Some(name) = name(memory) else {
                return err(EINVAL);
            };
            // A file first. macOS says of a directory that removing it
            // so is not permitted: then as a directory.
            if unsafe { libc::unlinkat(fd, name.as_ptr(), 0) } == 0 {
                return 0;
            }
            let first = std::io::Error::last_os_error().raw_os_error();
            if first != Some(libc::EPERM) {
                return last();
            }
            if unsafe { libc::unlinkat(fd, name.as_ptr(), libc::AT_REMOVEDIR) } == 0 {
                return 0;
            }
            // Not a directory after all: it was not permitted.
            match std::io::Error::last_os_error().raw_os_error() {
                Some(libc::ENOTDIR) => err(EPERM),
                _ => last(),
            }
        }
        CLOSE => {
            // The directory itself stays.
            if handle == 0 {
                return err(EBADF);
            }
            handles[handle as usize] = None;
            0
        }
        TRUNCATE => {
            let Ok(size) = libc::off_t::try_from(arg) else {
                return err(EINVAL);
            };
            if unsafe { libc::ftruncate(fd, size) } != 0 {
                return last();
            }
            changed(&mut handles, handle);
            0
        }
        LOOK => {
            let Some(name) = usize::try_from(arg)
                .ok()
                .and_then(|n| memory.get(..n))
                .and_then(name)
            else {
                return err(EINVAL);
            };
            let mut st: libc::stat = unsafe { core::mem::zeroed() };
            let flags = libc::AT_SYMLINK_NOFOLLOW;
            if unsafe { libc::fstatat(fd, name.as_ptr(), &mut st, flags) } != 0 {
                return last();
            }
            say(memory, what(&st))
        }
        RENAME => {
            let Some((from, to)) = halves(memory) else {
                return err(EINVAL);
            };
            let (Some(from), Some(to)) = (name(from), name(to)) else {
                return err(EINVAL);
            };
            let Some(into) = usize::try_from(arg)
                .ok()
                .and_then(|i| handles.get(i))
                .and_then(|h| h.as_ref())
                .map(|h| h.fd.as_raw_fd())
            else {
                return err(EBADF);
            };
            // The name itself gets the new name, link or not.
            if unsafe { libc::renameat(fd, from.as_ptr(), into, to.as_ptr()) } == 0 {
                0
            } else {
                last()
            }
        }
        READ_LINK => {
            let Some(name) = usize::try_from(arg)
                .ok()
                .and_then(|n| memory.get(..n))
                .and_then(name)
            else {
                return err(EINVAL);
            };
            let n = unsafe {
                libc::readlinkat(fd, name.as_ptr(), memory.as_mut_ptr().cast(), memory.len())
            };
            if n < 0 { last() } else { n as u64 }
        }
        MAKE_LINK => {
            let Some((link, says)) = halves(memory) else {
                return err(EINVAL);
            };
            let Some(link) = name(link) else {
                return err(EINVAL);
            };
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
            if unsafe { libc::symlinkat(says.as_ptr(), fd, link.as_ptr()) } == 0 {
                0
            } else {
                last()
            }
        }
        SET_MODE => {
            // The nine bits, and the others as they are on the host.
            let bits = |now: libc::mode_t| (now & 0o7000) | (arg & 0o777) as libc::mode_t;
            let mut st: libc::stat = unsafe { core::mem::zeroed() };
            let done = if memory.is_empty() {
                // The directory itself is as whoever gave it made it.
                if handle == 0 {
                    return err(EPERM);
                }
                if unsafe { libc::fstat(fd, &mut st) } != 0 {
                    return last();
                }
                unsafe { libc::fchmod(fd, bits(st.st_mode)) }
            } else {
                let Some(name) = name(memory) else {
                    return err(EINVAL);
                };
                let flags = libc::AT_SYMLINK_NOFOLLOW;
                if unsafe { libc::fstatat(fd, name.as_ptr(), &mut st, flags) } != 0 {
                    return last();
                }
                unsafe { libc::fchmodat(fd, name.as_ptr(), bits(st.st_mode), flags) }
            };
            if done == 0 { 0 } else { last() }
        }
        SET_TIMES => {
            // When it was last read stays as it is.
            let times = [
                libc::timespec {
                    tv_sec: 0,
                    tv_nsec: libc::UTIME_OMIT,
                },
                libc::timespec {
                    tv_sec: (arg / 1_000_000_000) as libc::time_t,
                    tv_nsec: (arg % 1_000_000_000) as libc::c_long,
                },
            ];
            let done = if memory.is_empty() {
                // The directory itself is as whoever gave it made it.
                if handle == 0 {
                    return err(EPERM);
                }
                unsafe { libc::futimens(fd, times.as_ptr()) }
            } else {
                let Some(name) = name(memory) else {
                    return err(EINVAL);
                };
                let flags = libc::AT_SYMLINK_NOFOLLOW;
                unsafe { libc::utimensat(fd, name.as_ptr(), times.as_ptr(), flags) }
            };
            if done == 0 { 0 } else { last() }
        }
        SYNC => {
            if unsafe { libc::fsync(fd) } == 0 {
                0
            } else {
                last()
            }
        }
        _ => err(EINVAL),
    }
}

/// The tenant changed the file `handle`: from now on it is the tenant's
/// work, and has macOS's mark for that.
fn changed(handles: &mut [Option<Open>], handle: u64) {
    if let Some(Some(open)) = handles.get_mut(handle as usize)
        && !open.marked
    {
        mark(open.fd.as_raw_fd());
        open.marked = true;
    }
}

/// What something is, as `STAT` and `LOOK` say it.
const FILE: u64 = 1;
const DIRECTORY_IS: u64 = 2;
const LINK: u64 = 3;

/// Write the six numbers into `memory`.
fn say(memory: &mut [u8], is: [u64; 6]) -> u64 {
    if memory.len() < 48 {
        return err(EINVAL);
    }
    for (i, v) in is.iter().enumerate() {
        memory[8 * i..8 * i + 8].copy_from_slice(&v.to_le_bytes());
    }
    0
}

/// What the open `fd` is, as `what` says it.
fn stat(fd: i32) -> Option<[u64; 6]> {
    let mut st: libc::stat = unsafe { core::mem::zeroed() };
    if unsafe { libc::fstat(fd, &mut st) } != 0 {
        return None;
    }
    Some(what(&st))
}

/// What the host says something is: 1 for a file, 2 for a directory, 3
/// for a symbolic link, 0 for anything else; its size; its permission
/// bits; when it was last changed, in nanoseconds since 1970; the number
/// the host knows it by; and how many names it has.
fn what(st: &libc::stat) -> [u64; 6] {
    let kind = match st.st_mode & libc::S_IFMT {
        libc::S_IFREG => FILE,
        libc::S_IFDIR => DIRECTORY_IS,
        libc::S_IFLNK => LINK,
        _ => 0,
    };
    let changed = (st.st_mtime as u64)
        .wrapping_mul(1_000_000_000)
        .wrapping_add(st.st_mtime_nsec as u64);
    [
        kind,
        st.st_size as u64,
        (st.st_mode & 0o777) as u64,
        changed,
        st.st_ino,
        st.st_nlink as u64,
    ]
}

/// The names in the directory `fd`, without the first `skip`, into
/// `memory`, one after another, as many as fit whole: two bytes of length,
/// what it is, the host's number for it, and the name. Returns how many
/// bytes were written.
fn list(fd: i32, memory: &mut [u8], skip: u64) -> u64 {
    // A stream of its own for the directory, from its start.
    let copy = unsafe { libc::dup(fd) };
    if copy < 0 {
        return last();
    }
    let dir = unsafe { libc::fdopendir(copy) };
    if dir.is_null() {
        let error = last();
        unsafe { libc::close(copy) };
        return error;
    }
    unsafe { libc::rewinddir(dir) };
    let (mut at, mut seen) = (0usize, 0u64);
    loop {
        let entry = unsafe { libc::readdir(dir) };
        if entry.is_null() {
            break;
        }
        let name = unsafe { core::ffi::CStr::from_ptr((*entry).d_name.as_ptr()) }.to_bytes();
        if name == b"." || name == b".." {
            continue;
        }
        seen += 1;
        if seen <= skip {
            continue;
        }
        if at + 11 + name.len() > memory.len() {
            // Not even one name fits: that is not the end of the list.
            if at == 0 {
                unsafe { libc::closedir(dir) };
                return err(EINVAL);
            }
            break;
        }
        let kind = match unsafe { (*entry).d_type } {
            libc::DT_REG => FILE,
            libc::DT_DIR => DIRECTORY_IS,
            libc::DT_LNK => LINK,
            _ => 0,
        };
        let number = unsafe { (*entry).d_ino };
        memory[at..at + 2].copy_from_slice(&(name.len() as u16).to_le_bytes());
        memory[at + 2] = kind as u8;
        memory[at + 3..at + 11].copy_from_slice(&number.to_le_bytes());
        memory[at + 11..at + 11 + name.len()].copy_from_slice(name);
        at += 11 + name.len();
    }
    unsafe { libc::closedir(dir) };
    at as u64
}
