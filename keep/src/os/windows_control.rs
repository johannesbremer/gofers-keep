//! The way in for a second command, on Windows: there is none yet. No
//! container is started on Windows so far, so there is none to connect
//! to, and every call here says so.

use super::{LocalListener, LocalStream};

const NOT_YET: &str = "containers are not started on Windows yet";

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
