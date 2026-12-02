//! A container's directory of the host (`--volume`): the host's files as
//! they are, read and written where they are.

mod common;
use std::io::{Read, Write};
#[cfg(unix)]
use std::os::unix::fs::{FileExt, MetadataExt, PermissionsExt};
use std::path::{Path, PathBuf};
use std::process::{Child, Command, Stdio};

/// The container's kernel.
fn kernel() -> String {
    let kernel = common::gvisor().join("kernel");
    kernel.to_str().unwrap().to_string()
}

/// Read exactly `bytes.len()` bytes of `file` from its byte `offset` on,
/// and write all of `bytes` there.
#[cfg(unix)]
fn read_at(file: &std::fs::File, bytes: &mut [u8], offset: u64) {
    file.read_exact_at(bytes, offset).unwrap();
}

#[cfg(unix)]
fn write_at(file: &std::fs::File, bytes: &[u8], offset: u64) {
    file.write_all_at(bytes, offset).unwrap();
}

#[cfg(windows)]
fn read_at(file: &std::fs::File, bytes: &mut [u8], offset: u64) {
    use std::os::windows::fs::FileExt;
    let mut done = 0;
    while done < bytes.len() {
        let n = file
            .seek_read(&mut bytes[done..], offset + done as u64)
            .unwrap();
        assert_ne!(n, 0, "the file ends before byte {}", offset + done as u64);
        done += n;
    }
}

#[cfg(windows)]
fn write_at(file: &std::fs::File, bytes: &[u8], offset: u64) {
    use std::os::windows::fs::FileExt;
    let mut done = 0;
    while done < bytes.len() {
        done += file
            .seek_write(&bytes[done..], offset + done as u64)
            .unwrap();
    }
}

fn alpine() -> String {
    std::env::var("IMAGE_ALPINE")
        .expect("IMAGE_ALPINE is not set: run the tests inside `nix develop`")
}

/// A new, empty place for a test: a directory `shared` to give to a
/// container, and beside it a file that is not the container's.
fn place(name: &str) -> PathBuf {
    let dir = PathBuf::from(env!("CARGO_TARGET_TMPDIR")).join(name);
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    common::directory_for_a_container(&dir.join("shared"));
    std::fs::write(dir.join("outside"), "not the container's\n").unwrap();
    dir
}

/// Nothing beside the directory changed.
fn outside_is_as_it_was(dir: &Path) {
    assert_eq!(
        std::fs::read_to_string(dir.join("outside")).unwrap(),
        "not the container's\n"
    );
    assert_eq!(std::fs::read_dir(dir).unwrap().count(), 2);
}

/// Start a container with `dir/shared` at `/work` and pipes for its
/// streams.
fn start(dir: &Path, more: &[&str], command: &[&str]) -> Child {
    let kernel = kernel();
    let volume = format!("{}:/work", dir.join("shared").display());
    let alpine = alpine();
    let mut args = vec!["run", "--kernel", &kernel, "--volume", &volume];
    args.extend(more);
    args.push(&alpine);
    args.extend(command);
    Command::new(env!("CARGO_BIN_EXE_keep"))
        .args(args)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .unwrap()
}

/// Run a script in such a container: its exit status, and what it wrote.
fn script(dir: &Path, more: &[&str], script: &str) -> (Option<i32>, String, String) {
    let mut child = start(dir, more, &["sh", "-c", script]);
    drop(child.stdin.take());
    let out = child.wait_with_output().unwrap();
    (
        out.status.code(),
        String::from_utf8(out.stdout).unwrap(),
        String::from_utf8(out.stderr).unwrap(),
    )
}

/// Read standard output of `child` until `text` has come.
fn until(child: &mut Child, text: &str) -> String {
    let out = child.stdout.as_mut().unwrap();
    let mut seen = String::new();
    let mut byte = [0u8; 1];
    while !seen.contains(text) {
        if out.read(&mut byte).unwrap() != 1 {
            let mut err = String::new();
            let _ = child.stderr.as_mut().unwrap().read_to_string(&mut err);
            panic!("ended after {seen:?}, before {text:?}. Errors: {err}");
        }
        seen.push(byte[0] as char);
    }
    seen
}

fn say(child: &mut Child, line: &str) {
    let input = child.stdin.as_mut().unwrap();
    input.write_all(line.as_bytes()).unwrap();
    input.write_all(b"\n").unwrap();
    input.flush().unwrap();
}

/// What a container does with files, it does with the host's files: it
/// reads them, changes them, makes, renames and removes them, with
/// directories and symbolic links, and the host has all of it when the
/// container is over. A symbolic link is resolved among the container's
/// files: one that points out of the directory leads to the container's
/// own files, where the directory is, and nowhere on the host.
#[cfg(unix)] // The test makes symbolic links of the host's own kind.
#[test]
fn a_container_works_on_the_hosts_files() {
    let dir = place("directory-files");
    let shared = dir.join("shared");
    std::fs::create_dir_all(shared.join("sub")).unwrap();
    std::fs::write(shared.join("a.txt"), "hello\n").unwrap();
    std::fs::write(shared.join("sub/b.txt"), "in sub\n").unwrap();
    std::fs::write(shared.join("gone.txt"), "to be removed\n").unwrap();
    std::fs::write(shared.join("long.txt"), "0123456789\n").unwrap();
    std::fs::write(shared.join("run.sh"), "#!/bin/sh\necho ran with $1\n").unwrap();
    std::os::unix::fs::symlink("a.txt", shared.join("inside-link")).unwrap();
    std::os::unix::fs::symlink("../outside", shared.join("outside-link")).unwrap();
    let big: Vec<u8> = (0..3_000_000u32).map(|i| (i * 7 + i / 251) as u8).collect();
    std::fs::write(shared.join("big"), &big).unwrap();
    // More directories than are kept open on the host at a time.
    for i in 0..200 {
        std::fs::create_dir_all(shared.join(format!("many/d{i}"))).unwrap();
        std::fs::write(shared.join(format!("many/d{i}/f")), format!("{i}\n")).unwrap();
    }

    let (code, out, err) = script(
        &dir,
        &[],
        r#"cd /work || exit 1
        ls
        cat a.txt inside-link sub/b.txt
        readlink inside-link; readlink outside-link
        cat outside-link 2>/dev/null || echo no way out
        echo the container\'s own > outside-link; cat /outside
        echo more >> a.txt
        echo new > new.txt
        mkdir -p made/deeper && echo deep > made/deeper/d.txt
        mv new.txt renamed.txt && mv renamed.txt made/moved.txt
        echo first > over.txt; echo second > other.txt; mv other.txt over.txt
        rm gone.txt
        rmdir made 2>/dev/null || echo not empty
        mkdir empty && rmdir empty
        ln -s made/deeper/d.txt to-deep && cat to-deep
        ln a.txt second-name 2>/dev/null || echo one name only
        chmod +x run.sh && ./run.sh this
        chmod 600 sub/b.txt
        truncate -s 4 long.txt
        touch -d '2001-02-03 04:05:06' sub
        cp big copy && cmp big copy && echo same
        stat -c '%s %a %u' a.txt
        wc -c < big
        cat many/*/f | wc -l
        for i in $(seq 0 199); do echo again > many/d$i/g; cat many/d$i/f; done | wc -l
        mkdir was && echo kept > was/f && mv was is && cat is/f && echo new > is/g
        deep=$(printf 'n/%.0s' $(seq 1 150)); mkdir -p $deep && echo bottom > $deep/f && cat $deep/f
        ls"#,
    );
    assert_eq!(
        (code, out.as_str()),
        (
            Some(0),
            "a.txt\nbig\ngone.txt\ninside-link\nlong.txt\nmany\noutside-link\nrun.sh\nsub\n\
             hello\nhello\nin sub\n\
             a.txt\n../outside\n\
             no way out\n\
             the container's own\n\
             not empty\n\
             deep\n\
             one name only\n\
             ran with this\n\
             same\n\
             11 644 0\n\
             3000000\n\
             200\n\
             200\n\
             kept\n\
             bottom\n\
             a.txt\nbig\ncopy\ninside-link\nis\nlong.txt\nmade\nmany\nn\noutside-link\nover.txt\n\
             run.sh\nsub\nto-deep\n"
        ),
        "{err}"
    );

    let read = |name: &str| std::fs::read_to_string(shared.join(name)).unwrap();
    assert_eq!(read("a.txt"), "hello\nmore\n");
    assert_eq!(read("made/moved.txt"), "new\n");
    assert_eq!(read("made/deeper/d.txt"), "deep\n");
    assert_eq!(read("over.txt"), "second\n");
    assert_eq!(read("long.txt"), "0123");
    assert_eq!(std::fs::read(shared.join("copy")).unwrap(), big);
    assert_eq!(read("is/f"), "kept\n");
    assert_eq!(read("is/g"), "new\n");
    for i in 0..200 {
        assert_eq!(read(&format!("many/d{i}/g")), "again\n");
    }
    assert_eq!(read(&format!("{}f", "n/".repeat(150))), "bottom\n");
    for gone in [
        "gone.txt",
        "new.txt",
        "renamed.txt",
        "other.txt",
        "empty",
        "was",
    ] {
        assert!(!shared.join(gone).exists(), "{gone}");
    }
    let mode = |name: &str| {
        std::fs::metadata(shared.join(name))
            .unwrap()
            .permissions()
            .mode()
            & 0o777
    };
    assert_eq!(mode("run.sh"), 0o755);
    assert_eq!(mode("sub/b.txt"), 0o600);
    // The container's clock is the host's, and the container has no time
    // zone: the time is one of the world's.
    assert_eq!(
        std::fs::metadata(shared.join("sub")).unwrap().mtime(),
        981173106
    );
    assert_eq!(
        std::fs::read_link(shared.join("to-deep")).unwrap(),
        Path::new("made/deeper/d.txt")
    );
    assert_eq!(
        std::fs::read_link(shared.join("outside-link")).unwrap(),
        Path::new("../outside")
    );
    outside_is_as_it_was(&dir);
}

/// Whoever looks at a file is its owner: a container's user who is not
/// root works on the files as root does.
#[test]
fn the_files_are_their_users() {
    let dir = place("directory-user");
    let shared = dir.join("shared");
    std::fs::write(shared.join("a.txt"), "hello\n").unwrap();
    let (code, out, err) = script(
        &dir,
        &["--user", "1000:1000"],
        "cd /work && stat -c '%u %g' a.txt && echo more >> a.txt && echo new > new.txt && \
         stat -c '%u %g %a' new.txt && chown 1000 new.txt && id -u",
    );
    assert_eq!(
        (code, out.as_str()),
        (Some(0), "1000 1000\n1000 1000 644\n1000\n"),
        "{err}"
    );
    assert_eq!(
        std::fs::read_to_string(shared.join("a.txt")).unwrap(),
        "hello\nmore\n"
    );
    outside_is_as_it_was(&dir);
}

/// While the container runs, it sees what the host changes, and the host
/// sees what the container changes: a shell in the container gets its
/// commands one by one, and the test looks at the directory in between.
#[test]
fn the_host_and_the_container_see_each_others_changes() {
    let dir = place("directory-live");
    let shared = dir.join("shared");
    let mut child = start(&dir, &[], &["sh"]);

    // The container writes, the host reads.
    say(&mut child, "echo one > /work/from-container; echo step-1");
    until(&mut child, "step-1\n");
    let read = |name: &str| std::fs::read_to_string(shared.join(name)).unwrap();
    assert_eq!(read("from-container"), "one\n");

    // The host writes, the container reads: a new file, and more in one
    // that the container made.
    std::fs::write(shared.join("from-host"), "made outside\n").unwrap();
    std::fs::write(shared.join("from-container"), "one\ntwo\n").unwrap();
    say(
        &mut child,
        "cat /work/from-host /work/from-container; echo step-2",
    );
    assert_eq!(
        until(&mut child, "step-2\n"),
        "made outside\none\ntwo\nstep-2\n"
    );

    // The host puts another file in a file's place, as an editor does
    // when it saves.
    std::fs::write(shared.join("saving"), "saved again\n").unwrap();
    std::fs::rename(shared.join("saving"), shared.join("from-host")).unwrap();
    say(&mut child, "cat /work/from-host; ls /work; echo step-3");
    assert_eq!(
        until(&mut child, "step-3\n"),
        "saved again\nfrom-container\nfrom-host\nstep-3\n"
    );

    // The host removes a file and makes a directory.
    std::fs::remove_file(shared.join("from-host")).unwrap();
    std::fs::create_dir(shared.join("later")).unwrap();
    std::fs::write(shared.join("later/inside"), "later\n").unwrap();
    say(
        &mut child,
        "cat /work/from-host 2>/dev/null || echo gone; cat /work/later/inside; echo step-4",
    );
    assert_eq!(until(&mut child, "step-4\n"), "gone\nlater\nstep-4\n");

    // A file the container holds open goes on as the file it is, when the
    // host has removed its name.
    std::fs::write(shared.join("held"), "still here\n").unwrap();
    say(&mut child, "exec 3< /work/held; echo step-5");
    until(&mut child, "step-5\n");
    std::fs::remove_file(shared.join("held")).unwrap();
    say(&mut child, "cat <&3; ls /work; echo step-6");
    assert_eq!(
        until(&mut child, "step-6\n"),
        "still here\nfrom-container\nlater\nstep-6\n"
    );

    say(&mut child, "exit 3");
    assert_eq!(child.wait().unwrap().code(), Some(3));
    outside_is_as_it_was(&dir);
}

/// A program is run from the directory, and maps a file of the directory
/// into memory (`guest/musl/mapped.c`). In the container the file and its
/// mapping are one, for every process. The host has what was written
/// through the mapping when the program has asked for that, or has let the
/// mapping go.
#[test]
fn a_mapped_file_is_written_back() {
    let dir = place("directory-mapped");
    let shared = dir.join("shared");
    let program = common::guests().join("pages64/mapped");
    std::fs::copy(program, shared.join("mapped")).unwrap();
    // A page of the container.
    let page = 65536u64;

    let mut child = start(&dir, &[], &["/work/mapped", "/work/data"]);
    until(&mut child, "synced\n");
    let data = std::fs::File::options()
        .read(true)
        .write(true)
        .open(shared.join("data"))
        .unwrap();
    let at = |offset: u64, len: usize| {
        let mut bytes = vec![0u8; len];
        read_at(&data, &mut bytes, offset);
        String::from_utf8(bytes).unwrap()
    };
    assert_eq!(data.metadata().unwrap().len(), 3 * page);
    assert_eq!(at(0, 8), "mappedaa");
    assert_eq!(at(100, 8), "writtena");
    assert_eq!(at(200, 8), "child!aa");
    assert_eq!(at(page, 2), "ma");
    // Outside, something is written to a page of the file that the
    // program has not written to.
    write_at(&data, b"HOST", 2 * page);
    say(&mut child, "");
    until(&mut child, "unmapped\n");
    assert_eq!(at(300, 9), "unmappeda");
    assert_eq!(at(2 * page, 5), "HOSTa");
    say(&mut child, "");
    until(&mut child, "done\n");
    assert_eq!(child.wait().unwrap().code(), Some(0));
    assert_eq!(data.metadata().unwrap().len(), page);

    // A program that never lets its mapping go and never asks: the
    // container's end writes what it changed.
    let (code, out, err) = script(
        &dir,
        &[],
        "/work/mapped /work/kept hold > /tmp/out & \
         until grep -q holding /tmp/out 2>/dev/null; do sleep 0.1; done; echo over",
    );
    assert_eq!((code, out.as_str()), (Some(0), "over\n"), "{err}");
    let kept = std::fs::read(shared.join("kept")).unwrap();
    assert_eq!(kept.len() as u64, 3 * page);
    assert_eq!(&kept[..6], b"heldaa");
    outside_is_as_it_was(&dir);
}
