//! Volumes: directories that `keep` keeps for containers, by name
//! (`--volume NAME:PLACE`). A volume is a directory of the host like any
//! other that a container is given, and is given in the same way
//! (`files.rs`); what is here is only where it lies and that it is there.
//!
//! Runs outside the sandbox, with the user's rights, before a container
//! starts or in a `keep` that has none. The volumes are in the directory
//! of the containers' sockets, which is the user's alone.

use crate::{control, os};
use std::path::PathBuf;

fn checked(name: &str) -> Result<(), String> {
    if control::name_is_one(name) {
        Ok(())
    } else {
        Err(format!(
            "{name}: a volume's name is made of letters, digits, `_`, `.` and `-`"
        ))
    }
}

/// The directory of the volume with the name `name`, which is made, empty,
/// if it is not there.
pub fn directory(name: &str) -> Result<PathBuf, String> {
    checked(name)?;
    let at = control::volumes()?.join(name);
    if at.is_dir() {
        return Ok(at);
    }
    let failed = |e: std::io::Error| format!("the volume {name}: {e}");
    std::fs::create_dir_all(&at).map_err(failed)?;
    if let Err(e) = os::tell_case_apart(&at) {
        let _ = std::fs::remove_dir(&at);
        return Err(failed(e));
    }
    Ok(at)
}

/// The names of the volumes there are, sorted.
pub fn names() -> Result<Vec<String>, String> {
    let at = control::volumes()?;
    let mut names: Vec<String> = std::fs::read_dir(&at)
        .into_iter()
        .flatten()
        .flatten()
        .filter(|entry| entry.file_type().is_ok_and(|kind| kind.is_dir()))
        .filter_map(|entry| entry.file_name().into_string().ok())
        .filter(|name| control::name_is_one(name))
        .collect();
    names.sort();
    Ok(names)
}

/// Take the volume with the name `name` away, with everything in it. No
/// link in it is followed. Whether a container that runs has it is not
/// asked: such a container goes on with files that have no names any
/// more.
pub fn remove(name: &str) -> Result<(), String> {
    checked(name)?;
    let at = control::volumes()?.join(name);
    if !at.is_dir() {
        return Err(format!("no volume with the name {name}"));
    }
    std::fs::remove_dir_all(&at).map_err(|e| format!("the volume {name}: {e}"))
}
