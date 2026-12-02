//! The way in for a second command, on Windows: there is none yet. A
//! container starts without one, `keep exec` reaches none, and `keep ps`
//! lists none: every call here says so.

use super::{LocalListener, LocalStream};

/// There is no way in for a second command on this system yet.
pub const THERE: bool = false;

const NOT_YET: &str = "a running container is not reached on Windows yet";

/// A name a container can have: letters, digits, `_`, `.` and `-`, the
/// first one not a `.`, and not long.
pub fn name_is_one(name: &str) -> bool {
    (1..=64).contains(&name.len())
        && !name.starts_with('.')
        && name
            .bytes()
            .all(|b| b.is_ascii_alphanumeric() || b"_.-".contains(&b))
}

/// Nothing was made, so there is nothing to take away.
pub(crate) fn take_away() {}

pub fn listen(_name: &str) -> Result<LocalListener, String> {
    Err(NOT_YET.into())
}

pub fn connect(_name: &str) -> Result<LocalStream, String> {
    Err(NOT_YET.into())
}

pub fn names() -> Result<Vec<String>, String> {
    Err(NOT_YET.into())
}
