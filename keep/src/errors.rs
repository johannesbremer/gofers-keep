//! Linux's error numbers, which the guest knows, for the errors of the
//! host's calls. One table for the file calls and the socket calls.

pub(crate) const EPERM: u64 = 1;
pub(crate) const ENOENT: u64 = 2;
pub(crate) const EIO: u64 = 5;
pub(crate) const EBADF: u64 = 9;
pub(crate) const EAGAIN: u64 = 11;
pub(crate) const EINVAL: u64 = 22;
pub(crate) const EMFILE: u64 = 24;
pub(crate) const EROFS: u64 = 30;
pub(crate) const ENAMETOOLONG: u64 = 36;
pub(crate) const ENETUNREACH: u64 = 101;
pub(crate) const ECONNREFUSED: u64 = 111;

/// The error `errno` as a call's result.
pub(crate) fn err(errno: u64) -> u64 {
    errno.wrapping_neg()
}

/// The host's error number `host` as a call's result, with Linux's number
/// for it.
pub(crate) fn of(host: i32) -> u64 {
    err(crate::os::linux_error(host))
}
