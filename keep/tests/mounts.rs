//! What a container gets beside its image: several directories of the
//! host, some of them only to read (`--volume`, `--mount`), volumes that
//! `keep` keeps by name, files in memory (`--tmpfs`), and its own files
//! only to read (`--read-only`).

mod common;
use std::path::{Path, PathBuf};
use std::process::Command;

/// The container's kernel.
fn kernel() -> String {
    let kernel = common::gvisor().join("kernel");
    kernel.to_str().unwrap().to_string()
}

fn alpine() -> String {
    std::env::var("IMAGE_ALPINE")
        .expect("IMAGE_ALPINE is not set: run the tests inside `nix develop`")
}

/// A new, empty place for a test, with a directory `keep` in it for what
/// `keep` keeps: the user's alone. On Windows `keep` makes it so itself.
fn place(name: &str) -> PathBuf {
    let dir = PathBuf::from(env!("CARGO_TARGET_TMPDIR")).join(name);
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt;
        std::fs::create_dir_all(dir.join("keep")).unwrap();
        std::fs::set_permissions(dir.join("keep"), std::fs::Permissions::from_mode(0o700)).unwrap();
    }
    dir
}

/// `keep` with these arguments: its status, and what it wrote.
fn keep(dir: &Path, args: &[&str]) -> (Option<i32>, String, String) {
    let out = Command::new(env!("CARGO_BIN_EXE_keep"))
        .env("KEEP_DIR", dir.join("keep"))
        .env("KEEP_KERNEL", kernel())
        .args(args)
        .output()
        .unwrap();
    (
        out.status.code(),
        String::from_utf8_lossy(&out.stdout).into_owned(),
        String::from_utf8_lossy(&out.stderr).into_owned(),
    )
}

/// Run `script` in a container without a network that was given `more`.
fn script(dir: &Path, more: &[&str], script: &str) -> (Option<i32>, String, String) {
    let alpine = alpine();
    let mut args = vec!["run", "--network", "none"];
    args.extend(more);
    args.extend([alpine.as_str(), "sh", "-c", script]);
    keep(dir, &args)
}

/// The names in the directory `dir`, sorted.
fn names(dir: &Path) -> Vec<String> {
    let mut names: Vec<String> = std::fs::read_dir(dir)
        .unwrap()
        .map(|e| e.unwrap().file_name().into_string().unwrap())
        .collect();
    names.sort();
    names
}

/// A container gets two directories of the host, one of them only to
/// read, and files in memory; its own files are only read. What is only
/// to be read is as it was afterwards, whatever the container tried.
#[test]
fn a_container_gets_several_directories() {
    let dir = place("mounts");
    for name in ["written", "read"] {
        common::directory_for_a_container(&dir.join(name));
    }
    std::fs::write(dir.join("read/given"), "from the host\n").unwrap();
    let written = format!("{}:/w", dir.join("written").display());
    let read = format!("{}:/r/deep:ro", dir.join("read").display());
    let tried = "
        cat /r/deep/given
        echo one > /w/made
        cp /r/deep/given /w/copy && cat /w/copy
        echo x > /r/deep/made
        echo x >> /r/deep/given
        rm /r/deep/given
        mkdir /r/deep/dir
        mv /r/deep/given /w/moved
        mv /w/made /r/deep/moved
        ln -s given /r/deep/link
        chmod 600 /r/deep/given
        touch /r/deep/given
        echo x > /in-the-image
        echo x > /tmp/x
        echo two > /scratch/t && cat /scratch/t
        grep -c ' /r/deep keep ro' /proc/mounts
        ls /w /r/deep
    ";
    let (status, out, err) = script(
        &dir,
        &[
            "--volume",
            &written,
            "-v",
            &read,
            "--tmpfs",
            "/scratch",
            "--read-only",
        ],
        &format!("exec 2>&1; {tried}"),
    );
    assert_eq!(status, Some(0), "{out}{err}");
    let lines: Vec<&str> = out.lines().collect();
    assert_eq!(&lines[..2], ["from the host", "from the host"], "{out}");
    // Eleven things were refused, each with a line that says so. (A
    // file that is moved out of the directory is copied, and stays.)
    let refused: Vec<&&str> = lines[2..]
        .iter()
        .filter(|l| l.contains("Read-only file system"))
        .collect();
    assert_eq!(refused.len(), 11, "{out}");
    assert!(
        out.ends_with("two\n1\n/r/deep:\ngiven\n\n/w:\ncopy\nmade\nmoved\n"),
        "{out}"
    );
    assert_eq!(names(&dir.join("read")), ["given"]);
    assert_eq!(
        std::fs::read_to_string(dir.join("read/given")).unwrap(),
        "from the host\n"
    );
    assert_eq!(names(&dir.join("written")), ["copy", "made", "moved"]);
    assert_eq!(
        std::fs::read_to_string(dir.join("written/made")).unwrap(),
        "one\n"
    );

    // As Docker also writes it.
    let bind = format!(
        "type=bind,source={},target=/r,readonly",
        dir.join("read").display()
    );
    let (status, out, err) = script(
        &dir,
        &["--mount", &bind, "--mount", "type=tmpfs,destination=/t"],
        "cat /r/given; echo x > /r/y || echo refused; echo z > /t/z && cat /t/z",
    );
    assert_eq!(
        (status, out.as_str()),
        (Some(0), "from the host\nrefused\nz\n"),
        "{err}"
    );
    assert_eq!(names(&dir.join("read")), ["given"]);

    // What is no mount is said to be none, and nothing starts.
    for (more, says) in [
        (vec!["--volume", "only-one-part"], "not SOURCE:PLACE"),
        (vec!["--volume", "./nowhere/at/all:/x"], "nowhere"),
        (vec!["--volume", "name:relative"], "starts with /"),
        (vec!["--volume", "name:/x:fast"], "fast: no such option"),
        (
            vec!["--mount", "type=bind,source=name,target=/x"],
            "type=bind needs the path",
        ),
        (
            vec!["--mount", "type=volume,source=./a,target=/x"],
            "type=volume needs the name",
        ),
        (
            vec!["--mount", "type=nfs,source=a,target=/x"],
            "nfs: no such type",
        ),
        (vec!["--mount", "type=tmpfs"], "no target"),
        (vec!["--tmpfs", "relative"], "starts with /"),
    ] {
        let (status, out, err) = script(&dir, &more, "echo ran");
        assert_eq!((status, out.as_str()), (Some(2), ""), "{more:?}: {err}");
        assert!(err.contains(says), "{more:?}: {err}");
    }
    assert!(
        names(&dir.join("keep")).iter().all(|n| n != "volumes")
            || names(&dir.join("keep/volumes")).is_empty()
    );
}

/// A volume is made when it is first named, stays when the container is
/// over, is another container's too, and is listed and taken away.
#[test]
fn a_volume_has_a_name_and_stays() {
    let dir = place("volumes");
    assert_eq!(keep(&dir, &["volume", "ls"]).1, "");
    let (status, out, err) = script(
        &dir,
        &["-v", "data:/data", "-v", "other:/other:ro"],
        "echo kept > /data/f; mkdir /data/Sub; ls /data; ls /other | wc -l",
    );
    assert_eq!((status, out.as_str()), (Some(0), "Sub\nf\n0\n"), "{err}");
    assert_eq!(keep(&dir, &["volume", "ls"]).1, "data\nother\n");
    // Names that differ in case only are two names in a volume, where the
    // system can be told so: not on a Mac, whose file system decides it.
    if !cfg!(target_os = "macos") {
        let (status, out, err) = script(
            &dir,
            &["-v", "data:/data"],
            "mkdir /data/sub && echo a > /data/F && cat /data/f /data/F",
        );
        assert_eq!((status, out.as_str()), (Some(0), "kept\na\n"), "{err}");
        std::fs::remove_file(dir.join("keep/volumes/data/F")).unwrap();
        std::fs::remove_dir(dir.join("keep/volumes/data/sub")).unwrap();
    }
    assert_eq!(
        std::fs::read_to_string(dir.join("keep/volumes/data/f")).unwrap(),
        "kept\n"
    );
    let (status, out, err) = script(
        &dir,
        &["--mount", "type=volume,src=data,dst=/again,ro"],
        "cat /again/f; echo x > /again/g || echo refused",
    );
    assert_eq!(
        (status, out.as_str()),
        (Some(0), "kept\nrefused\n"),
        "{err}"
    );

    let (status, out, err) = keep(&dir, &["volume", "rm", "other", "none"]);
    assert_eq!((status, out.as_str()), (Some(1), "other\n"), "{err}");
    assert!(err.contains("no volume with the name none"), "{err}");
    assert_eq!(
        keep(&dir, &["volume", "create", "made", "not/one"]).0,
        Some(1)
    );
    assert_eq!(keep(&dir, &["volume", "ls"]).1, "data\nmade\n");
    assert_eq!(keep(&dir, &["volume", "rm", "data", "made"]).0, Some(0));
    assert_eq!(keep(&dir, &["volume", "ls"]).1, "");
    assert!(names(&dir.join("keep/volumes")).is_empty());
}

/// A container is given single files of the host: one to read and write,
/// which it changes where it lies, at a place the image has no file at;
/// and one only to read, over a file of the image, which is not changed
/// by anything the container tries. Nothing else of the directory the
/// files are in is the container's. A file is given at the place of a
/// file, and a directory at the place of a directory.
#[test]
fn a_container_gets_single_files() {
    let dir = place("mounts-files");
    let host = dir.join("host");
    std::fs::create_dir_all(&host).unwrap();
    std::fs::write(host.join("notes.txt"), "from the host\n").unwrap();
    std::fs::write(host.join("hosts"), "192.0.2.7 given\n").unwrap();
    std::fs::write(host.join("beside"), "not given\n").unwrap();
    let notes = format!("{}:/work/deep/notes.txt", host.join("notes.txt").display());
    let hosts = format!("{}:/etc/hosts:ro", host.join("hosts").display());
    let (code, out, err) = script(
        &dir,
        &["--volume", &notes, "--volume", &hosts],
        "cat /work/deep/notes.txt /etc/hosts; ls /work/deep; \
         echo from the container >> /work/deep/notes.txt; \
         echo more >> /etc/hosts; echo status $?; \
         rm /etc/hosts; echo status $?; \
         mv /work/deep/notes.txt /work/deep/other; echo status $?; \
         ls /work/deep/notes.txt/x /work/deep/beside 2>&1; \
         wc -c < /work/deep/notes.txt; \
         printf 'new\\n' > /work/deep/notes.txt; cat /work/deep/notes.txt; \
         grep -c ' /work/deep/notes.txt \\| /etc/hosts ' /proc/mounts",
    );
    assert_eq!(code, Some(0), "{out}{err}");
    assert_eq!(
        out,
        "from the host\n192.0.2.7 given\nnotes.txt\n\
         status 1\nstatus 1\nstatus 1\n\
         ls: /work/deep/notes.txt/x: Not a directory\n\
         ls: /work/deep/beside: No such file or directory\n\
         33\nnew\n2\n",
        "{err}"
    );
    for refused in [
        "can't create /etc/hosts: Read-only file system",
        "can't remove '/etc/hosts': Resource busy",
        "can't rename '/work/deep/notes.txt': Resource busy",
    ] {
        assert!(err.contains(refused), "{refused}: {err}");
    }
    assert_eq!(
        std::fs::read_to_string(host.join("notes.txt")).unwrap(),
        "new\n"
    );
    assert_eq!(
        std::fs::read_to_string(host.join("hosts")).unwrap(),
        "192.0.2.7 given\n"
    );
    assert_eq!(names(&host), ["beside", "hosts", "notes.txt"]);

    // A file where the image has a directory, and a directory where it
    // has a file: neither container starts.
    let over_a_directory = format!("{}:/etc", host.join("hosts").display());
    let (code, out, err) = script(&dir, &["--volume", &over_a_directory], "echo started");
    assert_ne!(code, Some(0), "{out}{err}");
    assert_eq!(out, "", "{err}");
    let over_a_file = format!("{}:/etc/hosts", host.display());
    common::directory_for_a_container(&host);
    let (code, out, err) = script(&dir, &["--volume", &over_a_file], "echo started");
    assert_ne!(code, Some(0), "{out}{err}");
    assert_eq!(out, "", "{err}");
}
