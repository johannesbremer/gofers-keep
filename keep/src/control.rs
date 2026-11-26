//! The way in for a second command: a socket of this machine alone, in a
//! directory of the user's, with the container's name. `keep run` makes it
//! and gives it to the container (`net::control`); `keep exec` connects to
//! it. Runs outside the sandbox, with the user's rights, and touches no
//! memory of a tenant.
//!
//! Who gets to a container this way is whoever gets to the socket: the
//! directory is the user's alone (`~/.keep`, or `$KEEP_DIR`), and is
//! refused if it is anyone else's or open to others.

use std::ffi::CString;
use std::os::unix::fs::{DirBuilderExt, MetadataExt, PermissionsExt};
use std::os::unix::net::{UnixListener, UnixStream};
use std::path::PathBuf;
use std::sync::OnceLock;

/// The directory with the sockets of the user's containers. It is made
/// if it is not there.
pub fn directory() -> Result<PathBuf, String> {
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
    // The user's own, a directory and no link to one, and nobody else's
    // to look into or write.
    let is = std::fs::symlink_metadata(&dir).map_err(said)?;
    if !is.is_dir() || is.uid() != unsafe { libc::getuid() } {
        return Err(format!("{}: not a directory of yours", dir.display()));
    }
    if is.permissions().mode() & 0o077 != 0 {
        return Err(format!(
            "{}: others can get into it (chmod 700 it)",
            dir.display()
        ));
    }
    Ok(dir)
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

/// The file of the socket for a container with this name, in the
/// directory.
fn socket(name: &str) -> Result<String, String> {
    if !name_is_one(name) {
        return Err(format!(
            "{name}: a container's name is made of letters, digits, `_`, `.` and `-`"
        ));
    }
    Ok(format!("{name}.socket"))
}

/// Do `f` with `dir` as the directory this process is in, and go back. A
/// socket's path can only be short, and the directory's may be long: in
/// the directory, the socket's path is its file's name. `keep` has one
/// thread when it does this.
fn inside<T>(dir: &std::path::Path, f: impl FnOnce() -> T) -> Result<T, String> {
    use std::os::fd::AsRawFd;
    let back = std::fs::File::open(".").map_err(|e| format!("the current directory: {e}"))?;
    std::env::set_current_dir(dir).map_err(|e| format!("{}: {e}", dir.display()))?;
    let done = f();
    if unsafe { libc::fchdir(back.as_raw_fd()) } != 0 {
        return Err("the current directory is gone".into());
    }
    Ok(done)
}

/// The socket's path, to take it away when `keep` ends.
static MADE: OnceLock<CString> = OnceLock::new();

extern "C" fn take_away() {
    if let Some(path) = MADE.get() {
        unsafe { libc::unlink(path.as_ptr()) };
    }
}

/// Make the socket for a container with this name, to give to it. No
/// other container that runs has the name. The socket goes when `keep`
/// ends.
pub fn listen(name: &str) -> Result<UnixListener, String> {
    let (dir, file) = (directory()?, socket(name)?);
    let listener = inside(&dir, || {
        if UnixStream::connect(&file).is_ok() {
            return Err(format!("a container with the name {name} is running"));
        }
        // What a `keep` left behind that did not get to take it away.
        let _ = std::fs::remove_file(&file);
        UnixListener::bind(&file).map_err(|e| format!("{}: {e}", dir.join(&file).display()))
    })??;
    if let Ok(c) = CString::new(dir.join(&file).as_os_str().as_encoded_bytes())
        && MADE.set(c).is_ok()
    {
        unsafe { libc::atexit(take_away) };
    }
    Ok(listener)
}

/// Connect to the container with this name.
pub fn connect(name: &str) -> Result<UnixStream, String> {
    let (dir, file) = (directory()?, socket(name)?);
    inside(&dir, || UnixStream::connect(&file))?
        .map_err(|_| format!("no container with the name {name} is running"))
}

/// The names of the containers that run, sorted.
pub fn names() -> Result<Vec<String>, String> {
    let dir = directory()?;
    let mut names = Vec::new();
    for entry in std::fs::read_dir(&dir).map_err(|e| format!("{}: {e}", dir.display()))? {
        let Ok(entry) = entry else { continue };
        let file = entry.file_name();
        let Some(name) = file.to_str().and_then(|f| f.strip_suffix(".socket")) else {
            continue;
        };
        if name_is_one(name) {
            names.push(name.to_string());
        }
    }
    // Those that answer.
    let mut names = inside(&dir, || {
        names.retain(|name| UnixStream::connect(format!("{name}.socket")).is_ok());
        names
    })?;
    names.sort();
    Ok(names)
}
