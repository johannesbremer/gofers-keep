//! Containers: started from an image, with gVisor's kernel on the platform
//! for the nucleus as the container's kernel (`gvisor/build.sh`).
//!
//! The images are Docker images as `docker save` writes them. Three are
//! from Docker's registry, unchanged and pinned by digest in `flake.nix`;
//! one is made here from the guest programs.

// Not on Windows yet: `keep` runs a program by itself there, and this
// needs what only a container needs.
#![cfg(unix)]

mod common;
use common::{guests, keep, keep_with_input};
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
/// if that is empty: its exit status and what it wrote. The container's
/// time is its own, so that every run is the same.
fn container(image: &str, command: &[&str]) -> (Option<i32>, String, String) {
    let kernel = gvisor().join("kernel");
    let kernel = kernel.to_str().unwrap();
    let mut args = vec!["run", "--kernel", kernel, "--repeatable", image];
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

/// A process of a container that writes machine code and runs it gets the
/// new code when it writes other code in the same place.
#[test]
fn a_process_that_writes_code_anew_runs_the_new_code() {
    let (code, out, err) = container(guest_image(), &["/bin/rewrites"]);
    assert_eq!((code, err.as_str()), (Some(0), ""), "{out}");
    assert_eq!(
        out,
        "first: 50000\nwritten anew: 150000\nmapped anew: 5000\n\
         one calls another: 50050\nthe other written anew: 350050\n"
    );
}

/// An image of several layers: a layer changes what the layers below it
/// hold. It puts a file in the place of a file, of a directory and of a
/// link, a directory in the place of a file, takes a file and a directory
/// away, and empties a directory before it puts something into it. And
/// the files are as old as the image says, and a file with two names is
/// one file.
#[test]
fn a_later_layer_changes_what_is_below() {
    let dir = PathBuf::from(env!("CARGO_TARGET_TMPDIR")).join("layers");
    let _ = std::fs::remove_dir_all(&dir);
    let put = |name: &str, text: &str| {
        let path = dir.join(name);
        std::fs::create_dir_all(path.parent().unwrap()).unwrap();
        std::fs::write(path, text).unwrap();
    };
    put("a/data/a.txt", "first\n");
    put("a/data/b.txt", "to go\n");
    put("a/data/dir/x", "x\n");
    put("a/data/dir/sub/y", "y\n");
    put("a/data/was-file", "a file\n");
    put("a/data/was-dir/z", "z\n");
    put("a/data/opq/old", "old\n");
    put("a/data/stays/k", "kept\n");
    std::os::unix::fs::symlink("a.txt", dir.join("a/data/link")).unwrap();
    std::fs::hard_link(dir.join("a/data/stays/k"), dir.join("a/data/stays/k2")).unwrap();
    put("b/data/a.txt", "second\n");
    put("b/data/.wh.b.txt", "");
    put("b/data/.wh.dir", "");
    put("b/data/was-file/inside", "inside\n");
    put("b/data/was-dir", "a file now\n");
    put("b/data/opq/.wh..wh..opq", "");
    put("b/data/opq/new", "new\n");
    put("b/data/link", "no link now\n");
    let image = dir.join("layers.tar");
    let status = Command::new(root().join("tools/make_image.py"))
        .arg(&image)
        .arg(dir.join("a"))
        .arg("--layer")
        .arg(dir.join("b"))
        .args(["--over", &pinned("IMAGE_BUSYBOX")])
        .args(["--env", "PATH=/bin"])
        .status()
        .unwrap();
    assert!(status.success());
    let out = shell(
        image.to_str().unwrap(),
        "cd /data && ls && cat a.txt was-file/inside was-dir opq/* stays/k link && \
         test ! -L link && stat -c '%Y %n' a.txt stays stays/k was-file opq/new && \
         cat stays/k2 && stat -c '%h %i' stays/k stays/k2 | uniq | wc -l && stat -c %h stays/k",
    );
    assert_eq!(
        out,
        "a.txt\nlink\nopq\nstays\nwas-dir\nwas-file\n\
         second\ninside\na file now\nnew\nkept\nno link now\n\
         1000000000 a.txt\n1000000000 stays\n1000000000 stays/k\n\
         1000000000 was-file\n1000000000 opq/new\nkept\n1\n2\n"
    );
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
        shell(&alpine, "head -2 /etc/os-release; echo $((6 * 7)); id -u"),
        "NAME=\"Alpine Linux\"\nID=alpine\n42\n0\n"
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
        "Name:\thead\nnone on / type overlay (rw)\n\
         none on /proc type proc (rw,dentry_cache_limit=1000)\n\
         none on /sys type sysfs (rw,dentry_cache_limit=1000)\nLinux aarch64\n"
    );
}

/// A container is told that the CPU has floating point, SIMD, AES,
/// polynomial multiplication, SHA and CRC32, whose instructions run as they
/// are, and nothing else: libraries for cryptography and checksums take
/// them.
#[test]
fn a_container_knows_what_the_cpu_has() {
    let alpine = pinned("IMAGE_ALPINE");
    assert_eq!(
        shell(&alpine, "grep -m1 Features /proc/cpuinfo"),
        "Features\t\t: fp asimd aes pmull sha1 sha2 crc32 sha3 sha512\n"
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
    assert_eq!(
        container(&alpine, &["sh", "-c", "nonexistent; echo $?"]),
        (
            Some(0),
            "127\n".into(),
            "sh: nonexistent: not found\n".into()
        )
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

/// A container is what its description says, and what the description
/// leaves open the image says: the environment, the directory the command
/// starts in, the container's name, and the user, who is one of the image
/// by name or anyone by number.
#[test]
fn a_container_is_what_its_description_says() {
    let kernel = gvisor().join("kernel");
    let kernel = kernel.to_str().unwrap();
    let alpine = pinned("IMAGE_ALPINE");
    let run = |options: &[&str], script: &str| {
        let mut args = vec!["run", "--kernel", kernel, "--repeatable"];
        args.extend(options);
        args.extend([alpine.as_str(), "sh", "-c", script]);
        keep(&args)
    };
    let says = |options: &[&str], script: &str| {
        let (code, out, err) = run(options, script);
        assert_eq!((code, err.as_str()), (Some(0), ""), "{script}: {out}");
        out
    };
    // What every container has, if nobody says otherwise.
    assert_eq!(
        says(
            &[],
            "echo $PATH; echo $HOSTNAME; hostname; echo $HOME; pwd; id"
        ),
        "/usr/local/sbin:/usr/local/bin:/usr/sbin:/usr/bin:/sbin:/bin\ncontainer\ncontainer\n\
         /root\n/\nuid=0(root) gid=0(root) groups=0(root),1(bin),2(daemon),3(sys),4(adm),\
         6(disk),10(wheel),11(floppy),20(dialout),26(tape),27(video)\n"
    );
    // The environment, over the image's and over what every container has.
    assert_eq!(
        says(
            &[
                "--env",
                "GREETING=hello there",
                "--env",
                "PATH=/bin:/usr/bin"
            ],
            "echo $GREETING; echo $PATH"
        ),
        "hello there\n/bin:/usr/bin\n"
    );
    // A directory that the image does not have is made.
    assert_eq!(
        says(
            &["--workdir", "/srv/new/place", "--hostname", "box"],
            "pwd; hostname; echo $HOSTNAME"
        ),
        "/srv/new/place\nbox\nbox\n"
    );
    // A user of the image, by name: with its own group and directory, and
    // without root's powers.
    assert_eq!(
        says(
            &["--user", "nobody"],
            "id; echo $HOME; touch /etc/mine 2>/dev/null || echo not allowed; \
             touch /tmp/mine && echo allowed"
        ),
        "uid=65534(nobody) gid=65534(nobody) groups=65534(nobody)\n/\nnot allowed\nallowed\n"
    );
    // One that the image lists in more groups than its own.
    assert_eq!(
        says(&["--user", "daemon"], "id"),
        "uid=2(daemon) gid=2(daemon) groups=1(bin),2(daemon),4(adm)\n"
    );
    // With a group that was asked for, that one alone.
    assert_eq!(
        says(&["--user", "daemon:adm"], "id"),
        "uid=2(daemon) gid=4(adm) groups=4(adm)\n"
    );
    // By number, anyone.
    assert_eq!(
        says(&["--user", "1234:5678"], "id -u; id -g; id -G"),
        "1234\n5678\n5678\n"
    );
    let (code, out, err) = run(&["--user", "nosuch"], "id");
    assert_eq!((code, out.as_str()), (Some(125), ""), "{err}");
    assert!(err.contains("the image has no such user"), "{err}");
}

/// The command of a container is put together as Docker does it: the
/// entry point, then the command. Each is the image's unless one was
/// given, and an entry point that was given leaves nothing of the image's
/// command. The image's own user is the command's.
#[test]
fn a_container_has_an_entry_point() {
    let dir = PathBuf::from(env!("CARGO_TARGET_TMPDIR")).join("entry");
    let bin = dir.join("root/bin");
    std::fs::create_dir_all(&bin).unwrap();
    for name in ["goargs", "mhello"] {
        std::fs::copy(guests().join("pages64").join(name), bin.join(name)).unwrap();
    }
    let image = dir.join("entry.tar");
    let status = Command::new(root().join("tools/make_image.py"))
        .arg(&image)
        .arg(dir.join("root"))
        .args(["--entrypoint", "/bin/goargs", "first"])
        .args(["--cmd", "second", "third"])
        .args(["--env", "GREETING=from the image", "--user", "77:88"])
        .status()
        .unwrap();
    assert!(status.success(), "tools/make_image.py failed");
    let image = image.to_str().unwrap();
    let kernel = gvisor().join("kernel");
    let kernel = kernel.to_str().unwrap();
    let run = |options: &[&str], command: &[&str]| {
        let mut args = vec!["run", "--kernel", kernel, "--repeatable"];
        args.extend(options);
        args.push(image);
        args.extend(command);
        let (code, out, err) = keep(&args);
        assert_eq!((code, err.as_str()), (Some(0), ""), "{out}");
        out
    };
    assert_eq!(
        run(&[], &[]),
        "3 arguments: [first second third]\nGREETING is from the image\n"
    );
    // A command takes the place of the image's command only.
    assert_eq!(
        run(&["--env", "GREETING=from outside"], &["--other", "one"]),
        "3 arguments: [first --other one]\nGREETING is from outside\n"
    );
    // An entry point takes the place of both.
    assert_eq!(
        run(&["--entrypoint", "/bin/mhello"], &[]),
        "Hello from musl! 1 argument(s), the first is \"/bin/mhello\".\n"
    );
    assert_eq!(
        run(&["--entrypoint", "/bin/goargs"], &["only"]),
        "1 arguments: [only]\nGREETING is from the image\n"
    );
    // No entry point at all: the command is the program.
    assert_eq!(
        run(&["--entrypoint", ""], &["/bin/mhello", "x"]),
        "Hello from musl! 2 argument(s), the first is \"/bin/mhello\".\n"
    );
}

/// In a container a program prints what it prints when it runs in the
/// first sandbox by itself: assembly, C with and without a C library, and
/// Go with its threads, its garbage collector and its timers.
#[test]
fn programs_print_in_a_container_what_they_print_alone() {
    for name in [
        "chello", "mtest", "malloc", "fresh", "shared", "gohello", "gonil", "gotest",
    ] {
        let alone = guests().join("pages64").join(name);
        let alone = keep(&[alone.to_str().unwrap()]);
        assert_eq!(alone.0, Some(0), "{name} alone: {}", alone.2);
        assert_eq!(container(guest_image(), &[name]), alone, "{name}");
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

/// A container's standard input, output and error are those of `keep`:
/// what is typed reaches it, what it writes to the one and to the other
/// stays apart, and the end of the input is its end of input.
#[test]
fn a_container_has_keeps_streams() {
    let kernel = gvisor().join("kernel");
    let kernel = kernel.to_str().unwrap();
    let alpine = pinned("IMAGE_ALPINE");
    let run = |script: &str, input: &str| {
        let args = [
            "run",
            "--kernel",
            kernel,
            "--repeatable",
            &alpine,
            "sh",
            "-c",
            script,
        ];
        keep_with_input(&args, input)
    };
    assert_eq!(
        run(
            "read first; echo got: $first; echo aside >&2; wc -l",
            "one\ntwo\nthree\n"
        ),
        (Some(0), "got: one\n2\n".into(), "aside\n".into())
    );
    assert_eq!(
        run("cat; echo end", ""),
        (Some(0), "end\n".into(), String::new())
    );
}

/// A container has the host's time: a sleep lasts as long as it says, and
/// the date is today's. With its own time, a sleep takes no time and the
/// clock starts at a fixed moment.
#[test]
fn a_container_has_the_hosts_time() {
    let kernel = gvisor().join("kernel");
    let kernel = kernel.to_str().unwrap();
    let alpine = pinned("IMAGE_ALPINE");
    let now = || {
        std::time::SystemTime::now()
            .duration_since(std::time::UNIX_EPOCH)
            .unwrap()
            .as_secs()
    };

    let (before, started) = (now(), std::time::Instant::now());
    let args = [
        "run",
        "--kernel",
        kernel,
        alpine.as_str(),
        "sh",
        "-c",
        "sleep 2; date +%s",
    ];
    let (code, out, _) = keep(&args);
    assert_eq!(code, Some(0));
    assert!(started.elapsed().as_secs() >= 2, "{:?}", started.elapsed());
    let said: u64 = out.trim().parse().unwrap();
    assert!(before + 2 <= said && said <= now(), "{before} {said}");

    let started = std::time::Instant::now();
    let (code, out, _) = container(&alpine, &["sh", "-c", "sleep 600; date +%s"]);
    assert_eq!(code, Some(0));
    // The fixed moment, the sleep, and the little the rest took.
    let said: u64 = out.trim().parse().unwrap();
    assert!((1_700_000_600..1_700_000_610).contains(&said), "{said}");
    assert!(started.elapsed().as_secs() < 60, "{:?}", started.elapsed());
}

/// A container starts and ends many processes, one after another. The
/// container's kernel is a Go program, and Go gives memory of its heap
/// that it does not use back to the system, on the promise that it reads
/// as zeros when Go takes it again (`madvise` with `MADV_DONTNEED`). With
/// processes that come and go there is such memory. When the promise was
/// not kept, the kernel found what it had put there before, and failed in
/// one way or another in most runs of this.
#[test]
fn a_container_starts_many_processes() {
    let script = "for i in $(seq 1 300); do cat /etc/hostname; done | sort | uniq -c | \
        sed 's/^ *//'; echo done";
    for more in [&[][..], &["--repeatable"]] {
        let kernel = gvisor().join("kernel");
        let alpine = pinned("IMAGE_ALPINE");
        let mut args = vec!["run", "--kernel", kernel.to_str().unwrap()];
        args.extend(more);
        args.extend([
            "--hostname",
            "box",
            "--network",
            "none",
            &alpine,
            "sh",
            "-c",
            script,
        ]);
        let (code, out, err) = keep(&args);
        assert_eq!((code, out.as_str()), (Some(0), "300 box\ndone\n"), "{err}");
    }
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
