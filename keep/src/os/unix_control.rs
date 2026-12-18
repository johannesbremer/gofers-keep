//! The way in for a second command: a socket of this machine alone, in a
//! directory of the user's, with the container's name. `keep run` makes it
//! and gives it to the container (`net::control`); `keep exec` connects to
//! it. Runs outside the sandbox, with the user's rights, and touches no
//! memory of a tenant.
//!
//! Who gets to a container this way is whoever gets to the socket: the
//! directory is the user's alone (`~/.keep`, or `$KEEP_DIR`), and is
//! refused if it is anyone else's or open to others. The directory is
//! opened once, looked at as it was opened, and used as it was opened: a
//! path that leads elsewhere a moment later changes nothing.
//!
//! Whether a container runs is not asked of the container. `keep run`
//! holds a lock on a file with the container's name for as long as it
//! lives, and the system gives the lock up when `keep` is gone, however it
//! went. A name is taken if its lock is held.

use std::ffi::CString;
use std::os::fd::{AsRawFd, FromRawFd, OwnedFd};
use std::os::unix::fs::{DirBuilderExt, MetadataExt, PermissionsExt};
use std::os::unix::net::{UnixListener, UnixStream};
use std::path::PathBuf;
use std::sync::OnceLock;

/// The directory with the sockets of the user's containers, open, and its
/// path for what is said about it. It is made if it is not there.
fn directory() -> Result<(std::fs::File, PathBuf), String> {
    let dir = match (std::env::var_os("KEEP_DIR"), std::env::var_os("HOME")) {
        (Some(dir), _) => PathBuf::from(dir),
        (None, Some(home)) => PathBuf::from(home).join(".keep"),
        (None, None) => return Err("neither $KEEP_DIR nor $HOME is set".into()),
    };
    let said = |e: std::io::Error| format!("{}: {e}", dir.display());
    if std::fs::symlink_metadata(&dir).is_err() {
        std::fs::DirBuilder::new()
            .recursive(true)
            .mode(0o700)
            .create(&dir)
            .map_err(said)?;
    }
    // Opened as a directory and not through a link, and then looked at
    // as it is open: the user's own, and nobody else's to look into or
    // write.
    use std::os::unix::fs::OpenOptionsExt;
    let open = std::fs::OpenOptions::new()
        .read(true)
        .custom_flags(libc::O_DIRECTORY | libc::O_NOFOLLOW)
        .open(&dir)
        .map_err(|_| format!("{}: not a directory of yours", dir.display()))?;
    let is = open.metadata().map_err(said)?;
    if !is.is_dir() || is.uid() != unsafe { libc::getuid() } {
        return Err(format!("{}: not a directory of yours", dir.display()));
    }
    if is.permissions().mode() & 0o077 != 0 {
        return Err(format!(
            "{}: others can get into it (chmod 700 it)",
            dir.display()
        ));
    }
    Ok((open, dir))
}

/// A name a container can have: letters, digits, `_`, `.` and `-`, the
/// first one not a `.`, and not long. It becomes a file's name.
pub fn name_is_one(name: &str) -> bool {
    (1..=64).contains(&name.len())
        && !name.starts_with('.')
        && name
            .bytes()
            .all(|b| b.is_ascii_alphanumeric() || b"_.-".contains(&b))
}

fn checked(name: &str) -> Result<(), String> {
    if name_is_one(name) {
        Ok(())
    } else {
        Err(format!(
            "{name}: a container's name is made of letters, digits, `_`, `.` and `-`"
        ))
    }
}

/// Do `f` with the open directory `dir` as the directory this process is
/// in, and go back. A socket's path can only be short, and the
/// directory's may be long: in the directory, the socket's path is its
/// file's name. `keep` has one thread when it does this.
fn inside<T>(dir: &std::fs::File, f: impl FnOnce() -> T) -> Result<T, String> {
    let back = std::fs::File::open(".").map_err(|e| format!("the current directory: {e}"))?;
    if unsafe { libc::fchdir(dir.as_raw_fd()) } != 0 {
        return Err("the directory for the containers' sockets cannot be entered".into());
    }
    let done = f();
    if unsafe { libc::fchdir(back.as_raw_fd()) } != 0 {
        return Err("the current directory is gone".into());
    }
    Ok(done)
}

/// The lock on the file `file` of the open directory `dir`, if nobody
/// holds it: the file, open and locked. `None` if a `keep` that runs
/// holds it. The file is made if it is not there.
fn lock(dir: &std::fs::File, file: &str) -> Result<Option<OwnedFd>, String> {
    let name = CString::new(file).map_err(|_| "a name with a zero byte")?;
    // The file may be taken away by whoever held the lock before, between
    // the open and the lock: then the lock is on a file that is no longer
    // the one with this name, and it is tried again.
    for _ in 0..16 {
        let flags = libc::O_RDWR | libc::O_CREAT | libc::O_NOFOLLOW | libc::O_CLOEXEC;
        let fd = unsafe { libc::openat(dir.as_raw_fd(), name.as_ptr(), flags, 0o600) };
        if fd < 0 {
            return Err(format!("{file}: {}", std::io::Error::last_os_error()));
        }
        let fd = unsafe { OwnedFd::from_raw_fd(fd) };
        if unsafe { libc::flock(fd.as_raw_fd(), libc::LOCK_EX | libc::LOCK_NB) } != 0 {
            return Ok(None);
        }
        let (mut locked, mut named): (libc::stat, libc::stat) = unsafe { core::mem::zeroed() };
        let there = unsafe {
            libc::fstat(fd.as_raw_fd(), &mut locked) == 0
                && libc::fstatat(
                    dir.as_raw_fd(),
                    name.as_ptr(),
                    &mut named,
                    libc::AT_SYMLINK_NOFOLLOW,
                ) == 0
        };
        if there && locked.st_ino == named.st_ino && locked.st_dev == named.st_dev {
            return Ok(Some(fd));
        }
    }
    Err(format!("{file}: it keeps changing"))
}

fn remove(dir: &std::fs::File, file: &str) {
    if let Ok(name) = CString::new(file) {
        unsafe { libc::unlinkat(dir.as_raw_fd(), name.as_ptr(), 0) };
    }
}

/// What this `keep` made for its container, to take it away when `keep`
/// ends: the paths of the socket and of the lock's file, and the lock.
static MADE: OnceLock<(CString, CString, OwnedFd)> = OnceLock::new();

/// Take away the socket and the lock's file, if this `keep` made them.
/// Only calls that may be made anywhere.
pub(crate) fn take_away() {
    if let Some((socket, lock, _)) = MADE.get() {
        unsafe {
            libc::unlink(socket.as_ptr());
            libc::unlink(lock.as_ptr());
        }
    }
}

extern "C" fn at_exit() {
    take_away();
}

/// Make the socket for a container with this name, to give to it. No
/// other container that runs has the name. The socket goes when `keep`
/// ends.
pub fn listen(name: &str) -> Result<UnixListener, String> {
    checked(name)?;
    let (dir, path) = directory()?;
    // What a `keep` left behind that did not get to take it away, of this
    // name or another: nobody holds its lock.
    for entry in std::fs::read_dir(&path).into_iter().flatten().flatten() {
        let file = entry.file_name();
        let Some(left) = file.to_str().and_then(|f| f.strip_suffix(".lock")) else {
            continue;
        };
        if left != name
            && name_is_one(left)
            && let Ok(Some(_held)) = lock(&dir, &format!("{left}.lock"))
        {
            remove(&dir, &format!("{left}.socket"));
            remove(&dir, &format!("{left}.lock"));
        }
    }
    let (socket, lock_file) = (format!("{name}.socket"), format!("{name}.lock"));
    let Some(held) = lock(&dir, &lock_file)? else {
        return Err(format!("a container with the name {name} is running"));
    };
    remove(&dir, &socket);
    let listener = inside(&dir, || UnixListener::bind(&socket))?
        .map_err(|e| format!("{}: {e}", path.join(&socket).display()))?;
    let c = |file: &str| CString::new(path.join(file).as_os_str().as_encoded_bytes());
    if let (Ok(socket), Ok(lock_file)) = (c(&socket), c(&lock_file))
        && MADE.set((socket, lock_file, held)).is_ok()
    {
        unsafe { libc::atexit(at_exit) };
    }
    Ok(listener)
}

/// Connect to the container with this name.
pub fn connect(name: &str) -> Result<UnixStream, String> {
    checked(name)?;
    let (dir, _) = directory()?;
    inside(&dir, || UnixStream::connect(format!("{name}.socket")))?
        .map_err(|_| format!("no container with the name {name} is running"))
}

/// Connect to the container with this name without ever waiting for
/// it: a container that does not take its connections is one that
/// cannot be connected to now. The connection does not wait in its calls
/// either. For the host layer, while a tenant runs.
pub fn connect_at_once(name: &str) -> Result<UnixStream, String> {
    checked(name)?;
    let (dir, _) = directory()?;
    let none = || format!("no container with the name {name} takes a connection");
    let fd = unsafe { libc::socket(libc::AF_UNIX, libc::SOCK_STREAM, 0) };
    if fd < 0 {
        return Err(none());
    }
    let fd = unsafe { OwnedFd::from_raw_fd(fd) };
    let mut at: libc::sockaddr_un = unsafe { core::mem::zeroed() };
    at.sun_family = libc::AF_UNIX as libc::sa_family_t;
    // A name is short: it has room, with a zero behind it.
    let file = format!("{name}.socket");
    if file.len() >= at.sun_path.len() {
        return Err(none());
    }
    for (to, from) in at.sun_path.iter_mut().zip(file.bytes()) {
        *to = from as libc::c_char;
    }
    let size = core::mem::size_of::<libc::sockaddr_un>() as libc::socklen_t;
    let connected = inside(&dir, || unsafe {
        libc::fcntl(fd.as_raw_fd(), libc::F_SETFD, libc::FD_CLOEXEC) == 0
            && libc::fcntl(fd.as_raw_fd(), libc::F_SETFL, libc::O_NONBLOCK) == 0
            && libc::connect(fd.as_raw_fd(), (&raw const at).cast(), size) == 0
    })?;
    if connected {
        Ok(UnixStream::from(fd))
    } else {
        Err(none())
    }
}

/// Is the lock of the container with the name `name` held? Only looked
/// at: nothing is made and nothing is taken away.
fn held(dir: &std::fs::File, name: &str) -> bool {
    let Ok(c) = CString::new(format!("{name}.lock")) else {
        return false;
    };
    let flags = libc::O_RDONLY | libc::O_NOFOLLOW | libc::O_CLOEXEC;
    let fd = unsafe { libc::openat(dir.as_raw_fd(), c.as_ptr(), flags) };
    if fd < 0 {
        return false;
    }
    let fd = unsafe { OwnedFd::from_raw_fd(fd) };
    unsafe { libc::flock(fd.as_raw_fd(), libc::LOCK_SH | libc::LOCK_NB) != 0 }
}

/// The names of the containers that run, sorted: those whose lock is
/// held.
pub fn names() -> Result<Vec<String>, String> {
    let (dir, path) = directory()?;
    let mut names = Vec::new();
    for entry in std::fs::read_dir(&path).map_err(|e| format!("{}: {e}", path.display()))? {
        let Ok(entry) = entry else { continue };
        let file = entry.file_name();
        let Some(name) = file.to_str().and_then(|f| f.strip_suffix(".lock")) else {
            continue;
        };
        if name_is_one(name) && held(&dir, name) {
            names.push(name.to_string());
        }
    }
    names.sort();
    Ok(names)
}

/// Does a container with this name run?
pub fn runs(name: &str) -> Result<bool, String> {
    checked(name)?;
    let (dir, _) = directory()?;
    Ok(held(&dir, name))
}

/// End the `keep` that runs the container with this name, whatever the
/// container does, and take away what it leaves. Nothing is asked of the
/// container: which process it is, the system says of the socket's other
/// end, and that it still runs, the lock.
///
/// `keep` is sent the signal that asks it to end, twice: it passes the
/// first one on to the container and ends at the second, with the
/// terminal as it was. A `keep` that is still there after that is ended
/// by the system.
pub fn end(name: &str) -> Result<(), String> {
    checked(name)?;
    let (dir, _) = directory()?;
    if !held(&dir, name) {
        return Ok(());
    }
    let stream = inside(&dir, || UnixStream::connect(format!("{name}.socket")))?
        .map_err(|e| format!("the socket of the container {name}: {e}"))?;
    let Some(process) = super::peer_process(stream.as_raw_fd()) else {
        return Err(format!(
            "the system does not say which process runs the container {name}"
        ));
    };
    drop(stream);
    // How long each signal is given, in hundredths of a second.
    for (signal, wait) in [
        (super::TERMINATE, 30),
        (super::TERMINATE, 200),
        (super::KILL, 500),
    ] {
        // Only while the lock is held is the process the one that was
        // asked about.
        if !held(&dir, name) {
            break;
        }
        super::signal_process(process, signal);
        for _ in 0..wait {
            if !held(&dir, name) {
                break;
            }
            std::thread::sleep(std::time::Duration::from_millis(10));
        }
    }
    if held(&dir, name) {
        return Err(format!(
            "the process {process} of the container {name} does not end"
        ));
    }
    if let Ok(Some(_held)) = lock(&dir, &format!("{name}.lock")) {
        remove(&dir, &format!("{name}.socket"));
        remove(&dir, &format!("{name}.lock"));
    }
    Ok(())
}

/// Where the volumes are: directories that `keep` keeps for containers
/// by name, in the directory of the sockets, which is the user's alone.
pub fn volumes() -> Result<PathBuf, String> {
    let (_dir, path) = directory()?;
    Ok(path.join("volumes"))
}

/// Where the images are that were fetched by name: files in the
/// directory of the sockets, which is the user's alone. It is made if it
/// is not there.
pub fn images() -> Result<PathBuf, String> {
    let (_dir, path) = directory()?;
    let at = path.join("images");
    std::fs::create_dir_all(&at).map_err(|e| format!("{}: {e}", at.display()))?;
    Ok(at)
}

/// Do `f` with the directory of the networks, which is in the directory
/// of the sockets and the user's alone, while no other `keep` does
/// anything there: a lock is held meanwhile. The directory is made if it
/// is not there.
pub fn with_networks<T>(f: impl FnOnce(&std::path::Path) -> T) -> Result<T, String> {
    use std::os::unix::fs::{DirBuilderExt, OpenOptionsExt};
    let (_dir, path) = directory()?;
    let at = path.join("networks");
    let said = |e: std::io::Error| format!("{}: {e}", at.display());
    if std::fs::symlink_metadata(&at).is_err() {
        std::fs::DirBuilder::new()
            .mode(0o700)
            .create(&at)
            .map_err(said)?;
    }
    let open = std::fs::OpenOptions::new()
        .read(true)
        .custom_flags(libc::O_DIRECTORY | libc::O_NOFOLLOW)
        .open(&at)
        .map_err(said)?;
    // Whoever holds the lock is done in a moment.
    for _ in 0..1000 {
        if let Some(_held) = lock(&open, ".lock")? {
            return Ok(f(&at));
        }
        std::thread::sleep(std::time::Duration::from_millis(10));
    }
    Err(format!("{}: another keep is at work there", at.display()))
}

/* What a container in the background wrote */

fn log_file(dir: &std::fs::File, name: &str, flags: i32) -> std::io::Result<std::fs::File> {
    let c = CString::new(format!("{name}.log"))?;
    let flags = flags | libc::O_NOFOLLOW | libc::O_CLOEXEC;
    let fd = unsafe { libc::openat(dir.as_raw_fd(), c.as_ptr(), flags, 0o600) };
    if fd < 0 {
        return Err(std::io::Error::last_os_error());
    }
    Ok(unsafe { std::fs::File::from_raw_fd(fd) })
}

/// A new, empty file for what the container with this name writes to its
/// standard output and standard error while it runs in the background:
/// every write goes to its end. It is in the directory of the sockets,
/// the user's alone.
pub fn new_log(name: &str) -> Result<std::fs::File, String> {
    checked(name)?;
    let (dir, _) = directory()?;
    let flags = libc::O_WRONLY | libc::O_CREAT | libc::O_TRUNC | libc::O_APPEND;
    log_file(&dir, name, flags).map_err(|e| format!("{name}.log: {e}"))
}

/// What the container with this name wrote in the background, to read.
pub fn log(name: &str) -> Result<std::fs::File, String> {
    checked(name)?;
    let (dir, _) = directory()?;
    log_file(&dir, name, libc::O_RDONLY).map_err(|e| format!("{name}.log: {e}"))
}

/// Take away what the container with this name wrote in the background.
/// Returns whether there was something.
pub fn remove_log(name: &str) -> Result<bool, String> {
    checked(name)?;
    let (dir, _) = directory()?;
    let c = CString::new(format!("{name}.log")).map_err(|_| "a name with a zero byte")?;
    Ok(unsafe { libc::unlinkat(dir.as_raw_fd(), c.as_ptr(), 0) } == 0)
}
