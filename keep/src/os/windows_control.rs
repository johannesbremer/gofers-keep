//! The way in for a second command, on Windows: a socket of this machine
//! alone, which Windows has too, in a directory of the user's, with the
//! container's name. `keep run` makes it and gives it to the container
//! (`net::control`); `keep exec` connects to it. Runs outside the
//! sandbox, with the user's rights, and touches no memory of a tenant.
//!
//! Who gets to a container this way is whoever gets to the socket: the
//! directory is the user's alone (`%LOCALAPPDATA%\keep`, or `%KEEP_DIR%`).
//! Windows has no permission bits. A directory says who owns it and whom
//! it lets in, name by name: it is refused unless the user owns it and it
//! lets in nobody but the user, the system itself and the machine's
//! administrators, who get to everything of the user's anyway. `keep`
//! makes the directory that way if it is not there. The directory is held
//! open from when it is looked at until what is done in it is done, and
//! Windows lets nobody put another in its place for that long.
//!
//! Whether a container runs is not asked of the container. `keep run`
//! holds a file with the container's name open, in a way that lets nobody
//! else open it, for as long as it lives, and the system closes it, and
//! takes it away, when `keep` is gone, however it went. A name is taken
//! if its file cannot be opened.

use super::{LocalListener, LocalStream};
use core::ptr::{null, null_mut};
use std::os::windows::ffi::OsStrExt;
use std::path::{Path, PathBuf};
use std::sync::OnceLock;
use windows_sys::Win32::Foundation::{
    CloseHandle, ERROR_ACCESS_DENIED, ERROR_SHARING_VIOLATION, GENERIC_READ, GENERIC_WRITE,
    GetLastError, HANDLE, INVALID_HANDLE_VALUE, LocalFree,
};
use windows_sys::Win32::Networking::WinSock::{
    AF_UNIX, INVALID_SOCKET, SOCK_STREAM, SOCKADDR_UN, SOCKET, SOMAXCONN,
    WSA_FLAG_NO_HANDLE_INHERIT, WSA_FLAG_OVERLAPPED, WSASocketW, bind, closesocket,
    connect as winsock_connect, listen as winsock_listen,
};
use windows_sys::Win32::Security::Authorization::{
    ConvertSidToStringSidW, ConvertStringSecurityDescriptorToSecurityDescriptorW, GetSecurityInfo,
    SDDL_REVISION_1, SE_FILE_OBJECT,
};
use windows_sys::Win32::Security::{
    ACCESS_ALLOWED_ACE, ACE_HEADER, ACL, DACL_SECURITY_INFORMATION, EqualSid, GetAce,
    GetTokenInformation, IsWellKnownSid, OWNER_SECURITY_INFORMATION, PSID, SECURITY_ATTRIBUTES,
    TOKEN_INFORMATION_CLASS, TOKEN_QUERY, TokenOwner, TokenUser, WinBuiltinAdministratorsSid,
    WinCreatorOwnerSid, WinLocalSystemSid,
};
use windows_sys::Win32::Storage::FileSystem::{
    BY_HANDLE_FILE_INFORMATION, CreateDirectoryW, CreateFileW, DELETE, DeleteFileW,
    FILE_ATTRIBUTE_DIRECTORY, FILE_ATTRIBUTE_REPARSE_POINT, FILE_FLAG_BACKUP_SEMANTICS,
    FILE_FLAG_DELETE_ON_CLOSE, FILE_FLAG_OPEN_REPARSE_POINT, FILE_LIST_DIRECTORY,
    FILE_READ_ATTRIBUTES, FILE_SHARE_DELETE, FILE_SHARE_READ, FILE_SHARE_WRITE,
    GetFileInformationByHandle, OPEN_ALWAYS, OPEN_EXISTING, READ_CONTROL,
};
use windows_sys::Win32::Storage::FileSystem::{CREATE_ALWAYS, ReadFile, WriteFile};
use windows_sys::Win32::System::Threading::{
    GetCurrentProcess, GetCurrentProcessId, OpenProcess, OpenProcessToken, PROCESS_TERMINATE,
    TerminateProcess,
};

/// The kinds of an entry of a directory's list of whom it lets in: one
/// that lets in, and one that keeps out.
const LETS_IN: u8 = 0;
const KEEPS_OUT: u8 = 1;

/// A path as Windows takes it: 16 bits a letter, and a zero at the end.
fn wide(path: &Path) -> Vec<u16> {
    path.as_os_str().encode_wide().chain(Some(0)).collect()
}

/// A handle that is closed when this is dropped.
struct Held(HANDLE);

impl Drop for Held {
    fn drop(&mut self) {
        unsafe { CloseHandle(self.0) };
    }
}

/// Memory of the system's that is given back when this is dropped.
struct Lent(*mut core::ffi::c_void);

impl Drop for Lent {
    fn drop(&mut self) {
        unsafe { LocalFree(self.0) };
    }
}

/// Who `keep` runs as, or who owns what it makes: the system's name for
/// them, in memory that begins with where in that memory the name is. So
/// the memory stays where it is.
struct Who(Box<[u64; 32]>);

impl Who {
    fn of(class: TOKEN_INFORMATION_CLASS) -> Result<Who, String> {
        let mut token = null_mut();
        if unsafe { OpenProcessToken(GetCurrentProcess(), TOKEN_QUERY, &mut token) } == 0 {
            return Err("the system does not say who you are".into());
        }
        let token = Held(token);
        let mut who = Who(Box::new([0; 32]));
        let (size, mut needed) = (core::mem::size_of_val(&*who.0) as u32, 0);
        let at = who.0.as_mut_ptr().cast();
        if unsafe { GetTokenInformation(token.0, class, at, size, &mut needed) } == 0 {
            return Err("the system does not say who you are".into());
        }
        Ok(who)
    }

    fn sid(&self) -> PSID {
        unsafe { *self.0.as_ptr().cast::<PSID>() }
    }

    /// The name as it is written: `S-1-5-21-...`.
    fn written(&self) -> Result<String, String> {
        let mut text = null_mut();
        if unsafe { ConvertSidToStringSidW(self.sid(), &mut text) } == 0 {
            return Err("the system does not say who you are".into());
        }
        let _lent = Lent(text.cast());
        let mut len = 0;
        while unsafe { *text.add(len) } != 0 {
            len += 1;
        }
        Ok(String::from_utf16_lossy(unsafe {
            core::slice::from_raw_parts(text, len)
        }))
    }
}

/// Make the directory `dir`, the user's own, which lets in the user, the
/// system and the administrators, and takes nothing over from the
/// directory it is in.
fn make(dir: &Path, user: &Who) -> Result<(), String> {
    if let Some(above) = dir.parent() {
        let _ = std::fs::create_dir_all(above);
    }
    let user = user.written()?;
    let says: Vec<u16> =
        format!("O:{user}D:P(A;OICI;FA;;;{user})(A;OICI;FA;;;SY)(A;OICI;FA;;;BA)\0")
            .encode_utf16()
            .collect();
    let mut descriptor = null_mut();
    let read = unsafe {
        ConvertStringSecurityDescriptorToSecurityDescriptorW(
            says.as_ptr(),
            SDDL_REVISION_1,
            &mut descriptor,
            null_mut(),
        )
    };
    if read == 0 {
        return Err(format!("{}: it cannot be made yours alone", dir.display()));
    }
    let _lent = Lent(descriptor);
    let with = SECURITY_ATTRIBUTES {
        nLength: core::mem::size_of::<SECURITY_ATTRIBUTES>() as u32,
        lpSecurityDescriptor: descriptor,
        bInheritHandle: 0,
    };
    if unsafe { CreateDirectoryW(wide(dir).as_ptr(), &with) } == 0 {
        return Err(format!(
            "{}: {}",
            dir.display(),
            std::io::Error::last_os_error()
        ));
    }
    Ok(())
}

/// The directory with the sockets of the user's containers, open, and its
/// path. It is made if it is not there. For as long as it is open it
/// cannot be taken away or get another name, and neither can a directory
/// it is in: its path leads to it.
fn directory() -> Result<(Held, PathBuf), String> {
    let dir = match (
        std::env::var_os("KEEP_DIR"),
        std::env::var_os("LOCALAPPDATA"),
    ) {
        (Some(dir), _) => PathBuf::from(dir),
        (None, Some(local)) => PathBuf::from(local).join("keep"),
        (None, None) => return Err("neither %KEEP_DIR% nor %LOCALAPPDATA% is set".into()),
    };
    // The whole path: the directory `keep` is in changes for a moment
    // when a socket is made.
    let dir = std::path::absolute(&dir).map_err(|e| format!("{}: {e}", dir.display()))?;
    let user = Who::of(TokenUser)?;
    if std::fs::symlink_metadata(&dir).is_err() {
        make(&dir, &user)?;
    }
    let not_yours = || format!("{}: not a directory of yours", dir.display());
    // Opened as it is, not as what a link there leads to, and then looked
    // at as it is open.
    let open = unsafe {
        CreateFileW(
            wide(&dir).as_ptr(),
            READ_CONTROL | FILE_READ_ATTRIBUTES | FILE_LIST_DIRECTORY,
            FILE_SHARE_READ | FILE_SHARE_WRITE,
            null(),
            OPEN_EXISTING,
            FILE_FLAG_BACKUP_SEMANTICS | FILE_FLAG_OPEN_REPARSE_POINT,
            null_mut(),
        )
    };
    if open == INVALID_HANDLE_VALUE {
        return Err(not_yours());
    }
    let open = Held(open);
    let mut is: BY_HANDLE_FILE_INFORMATION = unsafe { core::mem::zeroed() };
    if unsafe { GetFileInformationByHandle(open.0, &mut is) } == 0
        || is.dwFileAttributes & FILE_ATTRIBUTE_DIRECTORY == 0
        || is.dwFileAttributes & FILE_ATTRIBUTE_REPARSE_POINT != 0
    {
        return Err(not_yours());
    }
    let (mut owner, mut list, mut descriptor) = (null_mut(), null_mut::<ACL>(), null_mut());
    let asked = unsafe {
        GetSecurityInfo(
            open.0,
            SE_FILE_OBJECT,
            OWNER_SECURITY_INFORMATION | DACL_SECURITY_INFORMATION,
            &mut owner,
            null_mut(),
            &mut list,
            null_mut(),
            &mut descriptor,
        )
    };
    if asked != 0 {
        return Err(not_yours());
    }
    let _lent = Lent(descriptor);
    // What an administrator makes may be owned by the administrators, if
    // the machine is set up so: that is who `keep` would make it for.
    let makes = Who::of(TokenOwner)?;
    let own =
        |who: PSID| unsafe { EqualSid(who, user.sid()) != 0 || EqualSid(who, makes.sid()) != 0 };
    if owner.is_null() || !own(owner) {
        return Err(not_yours());
    }
    let others = || {
        format!(
            "{}: others can get into it (take it away, and keep makes it anew)",
            dir.display()
        )
    };
    // A directory without a list lets everyone in.
    if list.is_null() {
        return Err(others());
    }
    for i in 0..unsafe { (*list).AceCount } as u32 {
        let mut entry = null_mut();
        if unsafe { GetAce(list, i, &mut entry) } == 0 {
            return Err(others());
        }
        let kind = unsafe { (*entry.cast::<ACE_HEADER>()).AceType };
        if kind == KEEPS_OUT {
            continue;
        }
        if kind != LETS_IN {
            return Err(others());
        }
        let who: PSID = unsafe { (&raw mut (*entry.cast::<ACCESS_ALLOWED_ACE>()).SidStart).cast() };
        let known = [
            WinLocalSystemSid,
            WinBuiltinAdministratorsSid,
            WinCreatorOwnerSid,
        ]
        .iter()
        .any(|&kind| unsafe { IsWellKnownSid(who, kind) } != 0);
        if !own(who) && !known {
            return Err(others());
        }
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

/// Do `f` with `dir` as the directory this process is in, and go back. A
/// socket's path can only be short, and the directory's may be long: in
/// the directory, the socket's path is its file's name. No other thread
/// of `keep` names a file while this is done.
fn inside<T>(dir: &Path, f: impl FnOnce() -> T) -> Result<T, String> {
    let back = std::env::current_dir().map_err(|e| format!("the current directory: {e}"))?;
    std::env::set_current_dir(dir)
        .map_err(|_| "the directory for the containers' sockets cannot be entered")?;
    let done = f();
    std::env::set_current_dir(back).map_err(|_| "the current directory is gone")?;
    Ok(done)
}

/// The address of the socket with the file name `file`, which is short
/// and made of the letters of a container's name.
fn address(file: &str) -> SOCKADDR_UN {
    let mut address: SOCKADDR_UN = unsafe { core::mem::zeroed() };
    address.sun_family = AF_UNIX;
    for (to, from) in address.sun_path.iter_mut().zip(file.bytes()) {
        *to = from as _;
    }
    address
}

/// A new socket of this machine alone.
fn socket() -> Result<SOCKET, String> {
    super::sockets_start();
    let flags = WSA_FLAG_OVERLAPPED | WSA_FLAG_NO_HANDLE_INHERIT;
    let made = unsafe { WSASocketW(AF_UNIX as i32, SOCK_STREAM, 0, null(), 0, flags) };
    if made == INVALID_SOCKET {
        return Err("this Windows has no sockets of the machine alone".into());
    }
    Ok(made)
}

/// The lock that is the file `file` of `dir`, if nobody holds it: the
/// file, open, which nobody else can open while it is, and which goes
/// when it is closed. `None` if a `keep` that runs holds it.
fn lock(dir: &Path, file: &str) -> Result<Option<Held>, String> {
    let path = wide(&dir.join(file));
    // A file that its holder just closed is still there for a moment,
    // and is refused: it is tried again.
    for _ in 0..50 {
        let open = unsafe {
            CreateFileW(
                path.as_ptr(),
                GENERIC_READ | GENERIC_WRITE | DELETE,
                0,
                null(),
                OPEN_ALWAYS,
                FILE_FLAG_DELETE_ON_CLOSE | FILE_FLAG_OPEN_REPARSE_POINT,
                null_mut(),
            )
        };
        if open != INVALID_HANDLE_VALUE {
            return Ok(Some(Held(open)));
        }
        match unsafe { GetLastError() } {
            ERROR_SHARING_VIOLATION => return Ok(None),
            ERROR_ACCESS_DENIED => std::thread::sleep(std::time::Duration::from_millis(10)),
            _ => return Err(format!("{file}: {}", std::io::Error::last_os_error())),
        }
    }
    Err(format!("{file}: it keeps changing"))
}

/// Is the lock that is the file `file` of `dir` held? Only looked at:
/// nothing is made and nothing is taken away.
fn held(dir: &Path, file: &str) -> bool {
    let open = unsafe {
        CreateFileW(
            wide(&dir.join(file)).as_ptr(),
            GENERIC_READ,
            FILE_SHARE_READ | FILE_SHARE_WRITE | FILE_SHARE_DELETE,
            null(),
            OPEN_EXISTING,
            FILE_FLAG_OPEN_REPARSE_POINT,
            null_mut(),
        )
    };
    if open == INVALID_HANDLE_VALUE {
        return unsafe { GetLastError() } == ERROR_SHARING_VIOLATION;
    }
    unsafe { CloseHandle(open) };
    false
}

/// What this `keep` made for its container, to take it away when `keep`
/// ends: the socket, the path of its file, and the lock.
static MADE: OnceLock<(usize, Vec<u16>, usize)> = OnceLock::new();

/// Take away the socket, if this `keep` made it: the lock's file goes by
/// itself. Only calls that may be made anywhere.
pub(crate) fn take_away() {
    if let Some((socket, path, _)) = MADE.get() {
        unsafe {
            closesocket(*socket);
            DeleteFileW(path.as_ptr());
        }
    }
}

extern "C" fn at_exit() {
    take_away();
}

/// Make the socket for a container with this name, to give to it. No
/// other container that runs has the name. The socket goes when `keep`
/// ends.
pub fn listen(name: &str) -> Result<LocalListener, String> {
    checked(name)?;
    let (_open, dir) = directory()?;
    // What a `keep` left behind that did not get to take it away, of this
    // name or another: nobody holds its lock.
    for entry in std::fs::read_dir(&dir).into_iter().flatten().flatten() {
        let file = entry.file_name();
        let Some(left) = file.to_str().and_then(|f| f.strip_suffix(".socket")) else {
            continue;
        };
        if left != name
            && name_is_one(left)
            && let Ok(Some(_held)) = lock(&dir, &format!("{left}.lock"))
        {
            let _ = std::fs::remove_file(dir.join(&file));
        }
    }
    let (file, lock_file) = (format!("{name}.socket"), format!("{name}.lock"));
    let Some(held) = lock(&dir, &lock_file)? else {
        return Err(format!("a container with the name {name} is running"));
    };
    let path = dir.join(&file);
    let _ = std::fs::remove_file(&path);
    let made = socket()?;
    let at = address(&file);
    let size = core::mem::size_of::<SOCKADDR_UN>() as i32;
    let bound = inside(&dir, || unsafe {
        bind(made, (&raw const at).cast(), size) == 0 && winsock_listen(made, SOMAXCONN as i32) == 0
    });
    if !matches!(bound, Ok(true)) {
        let why = bound
            .err()
            .unwrap_or_else(|| std::io::Error::last_os_error().to_string());
        unsafe { closesocket(made) };
        return Err(format!("{}: {why}", path.display()));
    }
    let lock = held.0 as usize;
    if MADE.set((made, wide(&path), lock)).is_ok() {
        // It is held until `keep` is gone.
        core::mem::forget(held);
        super::at_end(at_exit);
        say_process(&dir, name);
    }
    Ok(LocalListener::of(made))
}

/// Write the number of this process into the file `NAME.process` of
/// `dir`, for whoever has to end this `keep` whatever its container does
/// (`end`). The file is held open until `keep` is gone, and the system
/// takes it away then, however `keep` went: a file that is there names a
/// process that runs.
fn say_process(dir: &Path, name: &str) {
    let path = wide(&dir.join(format!("{name}.process")));
    let open = unsafe {
        CreateFileW(
            path.as_ptr(),
            GENERIC_WRITE | DELETE,
            FILE_SHARE_READ | FILE_SHARE_DELETE,
            null(),
            CREATE_ALWAYS,
            FILE_FLAG_DELETE_ON_CLOSE | FILE_FLAG_OPEN_REPARSE_POINT,
            null_mut(),
        )
    };
    if open == INVALID_HANDLE_VALUE {
        return;
    }
    let number = unsafe { GetCurrentProcessId() }.to_string();
    let mut written = 0u32;
    unsafe {
        WriteFile(
            open,
            number.as_ptr(),
            number.len() as u32,
            &mut written,
            null_mut(),
        )
    };
    // Not closed: it goes with `keep`.
}

/// The number of the process that runs the container with this name, as
/// that `keep` wrote it.
fn process(dir: &Path, name: &str) -> Option<u32> {
    let open = unsafe {
        CreateFileW(
            wide(&dir.join(format!("{name}.process"))).as_ptr(),
            GENERIC_READ,
            FILE_SHARE_READ | FILE_SHARE_WRITE | FILE_SHARE_DELETE,
            null(),
            OPEN_EXISTING,
            FILE_FLAG_OPEN_REPARSE_POINT,
            null_mut(),
        )
    };
    if open == INVALID_HANDLE_VALUE {
        return None;
    }
    let mut bytes = [0u8; 16];
    let mut read = 0u32;
    let ok = unsafe {
        ReadFile(
            open,
            bytes.as_mut_ptr(),
            bytes.len() as u32,
            &mut read,
            null_mut(),
        )
    };
    unsafe { CloseHandle(open) };
    if ok == 0 {
        return None;
    }
    core::str::from_utf8(&bytes[..read as usize])
        .ok()?
        .parse()
        .ok()
        .filter(|&process: &u32| process > 4)
}

/// Does a container with this name run?
pub fn runs(name: &str) -> Result<bool, String> {
    checked(name)?;
    let (_open, dir) = directory()?;
    Ok(held(&dir, &format!("{name}.lock")))
}

/// End the `keep` that runs the container with this name, whatever the
/// container does, and take away what it leaves. Nothing is asked of the
/// container: which process it is, that `keep` wrote into a file that is
/// there for as long as it runs, and that it still runs, the lock says.
/// Windows has no signal to ask it with: the system ends it.
pub fn end(name: &str) -> Result<(), String> {
    checked(name)?;
    let (_open, dir) = directory()?;
    let lock_file = format!("{name}.lock");
    if !held(&dir, &lock_file) {
        return Ok(());
    }
    let Some(number) = process(&dir, name) else {
        return Err(format!(
            "nothing says which process runs the container {name}"
        ));
    };
    let ended = unsafe {
        let process = OpenProcess(PROCESS_TERMINATE, 0, number);
        if process.is_null() {
            false
        } else {
            let ended = TerminateProcess(process, 137) != 0;
            CloseHandle(process);
            ended
        }
    };
    for _ in 0..500 {
        if !held(&dir, &lock_file) {
            let _ = std::fs::remove_file(dir.join(format!("{name}.socket")));
            return Ok(());
        }
        std::thread::sleep(std::time::Duration::from_millis(10));
    }
    Err(if ended {
        format!("the process {number} of the container {name} does not end")
    } else {
        format!(
            "the process {number} of the container {name}: {}",
            std::io::Error::last_os_error()
        )
    })
}

/// Where the volumes are: directories that `keep` keeps for containers
/// by name, in the directory of the sockets, which is the user's alone.
pub fn volumes() -> Result<PathBuf, String> {
    let (_open, dir) = directory()?;
    Ok(dir.join("volumes"))
}

/// Where the images are that were fetched by name: files in the
/// directory of the sockets, which is the user's alone. It is made if it
/// is not there.
pub fn images() -> Result<PathBuf, String> {
    let (_open, dir) = directory()?;
    let at = dir.join("images");
    std::fs::create_dir_all(&at).map_err(|e| format!("{}: {e}", at.display()))?;
    Ok(at)
}

/// Do `f` with the directory of the networks, which is in the directory
/// of the sockets and the user's alone, while no other `keep` does
/// anything there: a lock is held meanwhile. The directory is made if it
/// is not there.
pub fn with_networks<T>(f: impl FnOnce(&std::path::Path) -> T) -> Result<T, String> {
    let (_open, dir) = directory()?;
    let at = dir.join("networks");
    std::fs::create_dir_all(&at).map_err(|e| format!("{}: {e}", at.display()))?;
    // Whoever holds the lock is done in a moment.
    for _ in 0..1000 {
        if let Some(_held) = lock(&at, ".lock")? {
            return Ok(f(&at));
        }
        std::thread::sleep(std::time::Duration::from_millis(10));
    }
    Err(format!("{}: another keep is at work there", at.display()))
}

/* What a container in the background wrote */

/// A new, empty file for what the container with this name writes to its
/// standard output and standard error while it runs in the background:
/// every write goes to its end. It is in the directory of the sockets,
/// the user's alone.
pub fn new_log(name: &str) -> Result<std::fs::File, String> {
    checked(name)?;
    let (_open, dir) = directory()?;
    let path = dir.join(format!("{name}.log"));
    let _ = std::fs::remove_file(&path);
    std::fs::OpenOptions::new()
        .append(true)
        .create(true)
        .open(&path)
        .map_err(|e| format!("{}: {e}", path.display()))
}

/// What the container with this name wrote in the background, to read.
pub fn log(name: &str) -> Result<std::fs::File, String> {
    checked(name)?;
    let (_open, dir) = directory()?;
    std::fs::File::open(dir.join(format!("{name}.log"))).map_err(|e| format!("{name}.log: {e}"))
}

/// Take away what the container with this name wrote in the background.
/// Returns whether there was something.
pub fn remove_log(name: &str) -> Result<bool, String> {
    checked(name)?;
    let (_open, dir) = directory()?;
    Ok(std::fs::remove_file(dir.join(format!("{name}.log"))).is_ok())
}

/// Connect to the container with this name.
pub fn connect(name: &str) -> Result<LocalStream, String> {
    checked(name)?;
    let (_open, dir) = directory()?;
    let none = || format!("no container with the name {name} is running");
    let made = socket()?;
    let at = address(&format!("{name}.socket"));
    let size = core::mem::size_of::<SOCKADDR_UN>() as i32;
    let connected = inside(&dir, || unsafe {
        winsock_connect(made, (&raw const at).cast(), size) == 0
    });
    if !matches!(connected, Ok(true)) {
        unsafe { closesocket(made) };
        return Err(connected.err().unwrap_or_else(none));
    }
    LocalStream::of(made).ok_or_else(none)
}

/// Connect to the container with this name, for the host layer while a
/// tenant runs. Windows refuses a connection to a socket that has no
/// room for one more, and does not wait for room: that is assumed here,
/// and not tried.
pub fn connect_at_once(name: &str) -> Result<LocalStream, String> {
    connect(name)
}

/// The names of the containers that run, sorted: those whose lock is
/// held.
pub fn names() -> Result<Vec<String>, String> {
    let (_open, dir) = directory()?;
    let mut names = Vec::new();
    for entry in std::fs::read_dir(&dir).map_err(|e| format!("{}: {e}", dir.display()))? {
        let Ok(entry) = entry else { continue };
        let file = entry.file_name();
        let Some(name) = file.to_str().and_then(|f| f.strip_suffix(".lock")) else {
            continue;
        };
        if name_is_one(name) && held(&dir, &format!("{name}.lock")) {
            names.push(name.to_string());
        }
    }
    names.sort();
    Ok(names)
}
