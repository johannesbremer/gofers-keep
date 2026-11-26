//! Containers: started from an image, with gVisor's kernel on the platform
//! for the nucleus as the container's kernel (`gvisor/build.sh`).
//!
//! The images are Docker images as `docker save` writes them. Three are
//! from Docker's registry, unchanged and pinned by digest in `flake.nix`;
//! one is made here from the guest programs.

mod common;
use common::{guests, keep};
use std::path::PathBuf;
use std::process::Command;
use std::sync::OnceLock;

fn root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("..")
}

/// Build gVisor once and give the directory with `kernel`, the container's
/// kernel, and `sentry`, gVisor's own program.
fn gvisor() -> &'static PathBuf {
    static DIR: OnceLock<PathBuf> = OnceLock::new();
    DIR.get_or_init(|| {
        let out = PathBuf::from(env!("CARGO_TARGET_TMPDIR")).join("gvisor");
        assert!(
            std::env::var_os("GVISOR_SRC").is_some(),
            "GVISOR_SRC is not set: run the tests inside `nix develop`"
        );
        let status = Command::new(root().join("gvisor/build.sh"))
            .arg(&out)
            .status()
            .unwrap();
        assert!(status.success(), "gvisor/build.sh failed");
        out
    })
}

/// An image from Docker's registry, by the name of the variable that
/// `nix develop` sets to its file.
fn pinned(variable: &str) -> String {
    std::env::var(variable)
        .unwrap_or_else(|_| panic!("{variable} is not set: run the tests inside `nix develop`"))
}

/// An image with the guest programs for pages of 64 KiB in `/bin`, made
/// once.
fn guest_image() -> &'static String {
    static IMAGE: OnceLock<String> = OnceLock::new();
    IMAGE.get_or_init(|| {
        let dir = PathBuf::from(env!("CARGO_TARGET_TMPDIR")).join("image");
        let bin = dir.join("root/bin");
        std::fs::create_dir_all(&bin).unwrap();
        for entry in std::fs::read_dir(guests().join("pages64")).unwrap() {
            let entry = entry.unwrap();
            std::fs::copy(entry.path(), bin.join(entry.file_name())).unwrap();
        }
        let image = dir.join("guests.tar");
        let status = Command::new(root().join("tools/make_image.py"))
            .arg(&image)
            .arg(dir.join("root"))
            .args(["--cmd", "/bin/mhello", "one", "two", "--env", "PATH=/bin"])
            .status()
            .unwrap();
        assert!(status.success(), "tools/make_image.py failed");
        image.to_str().unwrap().to_string()
    })
}

/// Start a container from `image` with `command`, or with the image's own
/// if that is empty: its exit status and what it wrote.
fn container(image: &str, command: &[&str]) -> (Option<i32>, String, String) {
    let kernel = gvisor().join("kernel");
    let mut args = vec!["run", "--kernel", kernel.to_str().unwrap(), image];
    args.extend(command);
    keep(&args)
}

/// What a container from `image` writes when it runs `script` in a shell,
/// which has to end well.
fn shell(image: &str, script: &str) -> String {
    let (code, out, err) = container(image, &["sh", "-c", script]);
    assert_eq!((code, err.as_str()), (Some(0), ""), "{script}: {out}");
    out
}

/// Docker's own first image, unchanged, says what it says under Docker.
#[test]
fn dockers_hello_world() {
    let (code, out, err) = container(&pinned("IMAGE_HELLO_WORLD"), &[]);
    assert_eq!((code, err.as_str()), (Some(0), ""));
    assert!(
        out.starts_with(
            "\nHello from Docker!\n\
             This message shows that your installation appears to be working correctly.\n"
        ),
        "{out}"
    );
}

/// An Alpine container: programs linked against musl at run time, a shell
/// with pipes and child processes, files of the image and files it makes,
/// and the kernel's own file systems.
#[test]
fn an_alpine_container() {
    let alpine = pinned("IMAGE_ALPINE");
    assert_eq!(
        shell(&alpine, "head -2 /etc/os-release; echo $((6 * 7)); id"),
        "NAME=\"Alpine Linux\"\nID=alpine\n42\nuid=0(root) gid=0(root)\n"
    );
    assert_eq!(
        shell(
            &alpine,
            "ls / | tr '\\n' ' '; echo; gzip -c /etc/passwd | gunzip | wc -l; \
             echo text > /tmp/f && cat /tmp/f; awk 'BEGIN{printf \"%.3f\\n\", sqrt(2)}'"
        ),
        "bin dev etc home lib media mnt opt proc root run sbin srv sys tmp usr var \n17\ntext\n1.414\n"
    );
    assert_eq!(
        shell(
            &alpine,
            "head -1 /proc/self/status; echo to nowhere > /dev/null; mount | head -3; uname -sm"
        ),
        "Name:\thead\nnone on / type tmpfs (rw)\n\
         none on /proc type proc (rw,dentry_cache_limit=1000)\n\
         none on /sys type sysfs (rw,dentry_cache_limit=1000)\nLinux aarch64\n"
    );
}

/// A busybox container, built against glibc, whose string routines are
/// vector instructions.
#[test]
fn a_busybox_container() {
    let busybox = pinned("IMAGE_BUSYBOX");
    assert_eq!(
        shell(
            &busybox,
            "echo a b c | tr a-z A-Z; seq 1 5 | sort -rn | head -2; md5sum /etc/passwd; \
             grep root /etc/passwd; sleep 1; echo slept; expr 7 \\* 6"
        ),
        "A B C\n5\n4\n7c04e662b37e09a98c46141cf08fb247  /etc/passwd\n\
         root:x:0:0:root:/root:/bin/sh\nslept\n42\n"
    );
}

/// A container ends as its first process does, and `keep run` says so
/// with its own exit status.
#[test]
fn a_container_ends_as_its_command_does() {
    let alpine = pinned("IMAGE_ALPINE");
    assert_eq!(container(&alpine, &["sh", "-c", "exit 7"]).0, Some(7));
    let (code, out, _) = container(&alpine, &["sh", "-c", "nonexistent; echo $?"]);
    assert_eq!(
        (code, out.as_str()),
        (Some(0), "sh: nonexistent: not found\n127\n")
    );
    // A command that the image does not have is not started at all.
    let (code, out, err) = container(&alpine, &["nonexistent"]);
    assert_eq!((code, out.as_str()), (Some(125), ""));
    assert!(err.contains("nonexistent"), "{err}");
    // Ended by a signal: 128 and the signal's number, as a shell says it.
    let (code, _, _) = container(&alpine, &["sh", "-c", "kill -9 $$"]);
    assert_eq!(code, Some(137));
}

/// The image's own command and environment are used when none is given:
/// here a C program with two arguments, found through the image's `PATH`
/// when it is named without a directory.
#[test]
fn an_image_names_its_command() {
    let image = guest_image();
    assert_eq!(
        container(image, &[]),
        (
            Some(0),
            "Hello from musl! 3 argument(s), the first is \"/bin/mhello\".\n".into(),
            String::new()
        )
    );
    assert_eq!(
        container(image, &["hello"]),
        (Some(0), "Hello, world!\n".into(), String::new())
    );
}

/// In a container a program prints what it prints when it runs in the
/// first sandbox by itself: assembly, C with and without a C library, and
/// Go with its threads, its garbage collector and its timers.
#[test]
fn programs_print_in_a_container_what_they_print_alone() {
    for name in [
        "chello", "mtest", "malloc", "shared", "gohello", "gonil", "gotest",
    ] {
        // In a container the program's standard output and error are one
        // file. None of these programs writes to both.
        let alone = guests().join("pages64").join(name);
        let (code, out, err) = keep(&[alone.to_str().unwrap()]);
        assert_eq!(code, Some(0), "{name} alone: {err}");
        assert!(out.is_empty() || err.is_empty(), "{name} alone");
        assert_eq!(
            container(guest_image(), &[name]),
            (Some(0), format!("{out}{err}"), String::new()),
            "{name}"
        );
    }
}

/// In a container, too, a fault is a signal for the program, and an
/// instruction that faulted runs again when the handler has given the
/// memory. gVisor does not put the vector registers into a signal's frame.
#[test]
fn faults_and_signals_reach_a_program_in_a_container() {
    let image = guest_image();
    assert_eq!(
        container(image, &["restart"]),
        (
            Some(0),
            "47 of 47 instructions ran again after a fault, as if there had been none\n\
             the handler was not given the vector registers\n"
                .into(),
            String::new()
        )
    );
    // Ended by the fault it has no handler for, and by the signal it
    // sends itself.
    let (code, out, _) = container(image, &["segv"]);
    assert_eq!(
        (code, out.as_str()),
        (
            Some(128 + 11),
            "a load at 0x18 faulted, and the handler jumped out\n\
             a load at 0x2000 faulted, and the handler made it give 77\n"
        )
    );
    let alone = guests().join("pages64").join("signal");
    let (_, alone_out, _) = keep(&[alone.to_str().unwrap()]);
    let (code, out, _) = container(image, &["signal"]);
    assert_eq!((code, out), (Some(128 + 10), alone_out));
}

/// gVisor's own program loads and gets through its start-up: the Go
/// runtime and the initialisation of all its packages.
#[test]
fn gvisors_own_program_starts() {
    let sentry = gvisor().join("sentry");
    let (code, out, _) = keep(&[sentry.to_str().unwrap(), "--version"]);
    assert!(out.starts_with("runsc version"), "{out}");
    assert_eq!(code, Some(0));
}
