//! Linux's error numbers, which the guest knows, for the errors of the
//! host's calls. One table for the file calls and the socket calls.

pub(crate) const EPERM: u64 = 1;
pub(crate) const ENOENT: u64 = 2;
pub(crate) const EIO: u64 = 5;
pub(crate) const EBADF: u64 = 9;
pub(crate) const EAGAIN: u64 = 11;
pub(crate) const EINVAL: u64 = 22;
pub(crate) const EMFILE: u64 = 24;
pub(crate) const ENAMETOOLONG: u64 = 36;
pub(crate) const ENETUNREACH: u64 = 101;

/// The error `errno` as a call's result.
pub(crate) fn err(errno: u64) -> u64 {
    errno.wrapping_neg()
}

/// The host's error number `host` as Linux's number for it. The small
/// numbers are the same on both; of the others, those a file call or a
/// socket call can give are named here, and the rest are an error of
/// input and output.
pub(crate) fn linux(host: i32) -> u64 {
    match host {
        libc::EAGAIN => EAGAIN,
        1..=34 => host as u64,
        libc::ENAMETOOLONG => ENAMETOOLONG,
        libc::ENOTEMPTY => 39,
        libc::ELOOP => 40,
        libc::EILSEQ => 84,
        libc::EMSGSIZE => 90,
        libc::ENOTSUP => 95,
        libc::EADDRNOTAVAIL => 99,
        libc::ENETDOWN => 100,
        libc::ENETUNREACH => ENETUNREACH,
        libc::ECONNABORTED => 103,
        libc::ECONNRESET => 104,
        libc::ENOBUFS => 105,
        libc::EISCONN => 106,
        libc::ENOTCONN => 107,
        libc::ETIMEDOUT => 110,
        libc::ECONNREFUSED => 111,
        libc::EHOSTUNREACH => 113,
        libc::EINPROGRESS => 115,
        libc::EDQUOT => 122,
        _ => EIO,
    }
}

/// The error of the host's last call, as a call's result.
pub(crate) fn last() -> u64 {
    let host = std::io::Error::last_os_error().raw_os_error().unwrap_or(0);
    err(linux(host))
}
