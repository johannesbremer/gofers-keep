//! Containers in the background (`keep run --detach`), what they wrote
//! (`keep logs`), and how they are ended from outside (`keep stop`,
//! `keep kill`, `keep rm`).

mod common;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::time::{Duration, Instant};

/// The container's kernel.
fn kernel() -> String {
    common::gvisor()
        .join("kernel")
        .to_str()
        .unwrap()
        .to_string()
}

fn alpine() -> String {
    std::env::var("IMAGE_ALPINE")
        .expect("IMAGE_ALPINE is not set: run the tests inside `nix develop`")
}

/// A new directory for the sockets and logs of a test's containers, the
/// user's alone. On Windows `keep` makes it so itself.
fn sockets(test: &str) -> PathBuf {
    let dir = PathBuf::from(env!("CARGO_TARGET_TMPDIR")).join(test);
    let _ = std::fs::remove_dir_all(&dir);
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt;
        std::fs::create_dir_all(&dir).unwrap();
        std::fs::set_permissions(&dir, std::fs::Permissions::from_mode(0o700)).unwrap();
    }
    dir
}

/// `keep` with these arguments, and with `env` in its environment: its
/// status, and what it wrote to standard output and standard error.
fn keep_with(dir: &Path, env: &[(&str, &str)], args: &[&str]) -> (Option<i32>, String, String) {
    let out = Command::new(env!("CARGO_BIN_EXE_keep"))
        .env("KEEP_DIR", dir)
        .env("KEEP_KERNEL", kernel())
        .envs(env.iter().copied())
        .args(args)
        .output()
        .unwrap();
    (
        out.status.code(),
        String::from_utf8_lossy(&out.stdout).into_owned(),
        String::from_utf8_lossy(&out.stderr).into_owned(),
    )
}

fn keep(dir: &Path, args: &[&str]) -> (Option<i32>, String, String) {
    keep_with(dir, &[], args)
}

/// What the container `name` wrote, once `text` is in it.
fn logs_with(dir: &Path, name: &str, text: &str) -> String {
    let start = Instant::now();
    loop {
        let (status, out, err) = keep(dir, &["logs", name]);
        if out.contains(text) {
            return out;
        }
        assert!(
            start.elapsed() < Duration::from_secs(60),
            "no {text:?} in what {name} wrote: status {status:?}, {out:?}, errors {err:?}"
        );
        std::thread::sleep(Duration::from_millis(50));
    }
}

/// The files that are left in `dir`.
fn left(dir: &Path) -> Vec<String> {
    let mut names: Vec<String> = std::fs::read_dir(dir)
        .unwrap()
        .map(|e| e.unwrap().file_name().into_string().unwrap())
        .collect();
    names.sort();
    names
}

/// A container is started in the background with Docker's ways of writing
/// options, is found by its name, takes a second command, says what it
/// wrote, and is stopped by the signal that asks it to end, which its
/// command handles.
#[test]
fn a_container_runs_in_the_background() {
    let dir = sockets("background");
    let script = "trap 'echo stopped; exit 7' TERM; echo started as $WHO in $PWD; \
                  while true; do sleep 1; done";
    // The kernel is built when it is first asked for, which takes its
    // time and is not what is measured here.
    kernel();
    let start = Instant::now();
    let (status, out, err) = keep(
        &dir,
        &[
            "run",
            "-d",
            "--name=waits",
            "--network=none",
            "-e",
            "WHO=someone",
            "-w/tmp",
            "--rm",
            "-it",
            &alpine(),
            "sh",
            "-c",
            script,
        ],
    );
    assert_eq!((status, out.as_str()), (Some(0), "waits\n"), "{err}");
    // `keep run` does not wait for the container.
    assert!(start.elapsed() < Duration::from_secs(20));
    assert_eq!(keep(&dir, &["ps"]).1, "waits\n");
    assert_eq!(
        logs_with(&dir, "waits", "started"),
        "started as someone in /tmp\n"
    );

    // A second container cannot have the name, and the first one's log is
    // as it was.
    let (status, out, err) = keep(&dir, &["run", "-d", "--name", "waits", &alpine(), "true"]);
    assert_eq!((status, out.as_str()), (Some(125), ""), "{err}");
    assert!(
        err.contains("a container with the name waits is running"),
        "{err}"
    );
    assert_eq!(
        keep(&dir, &["logs", "waits"]).1,
        "started as someone in /tmp\n"
    );

    // It is a container like any other.
    let (status, out, err) = keep(&dir, &["exec", "-e", "A=b", "waits", "sh", "-c", "echo $A"]);
    assert_eq!((status, out.as_str()), (Some(0), "b\n"), "{err}");
    // Not taken away while it runs.
    let (status, _, err) = keep(&dir, &["rm", "waits"]);
    assert_eq!(status, Some(1));
    assert!(err.contains("is running"), "{err}");

    // `keep logs --follow` goes on until the container is over.
    let follow = Command::new(env!("CARGO_BIN_EXE_keep"))
        .env("KEEP_DIR", &dir)
        .args(["logs", "-f", "waits"])
        .stdout(std::process::Stdio::piped())
        .spawn()
        .unwrap();

    let start = Instant::now();
    let (status, out, err) = keep(&dir, &["stop", "waits"]);
    assert_eq!((status, out.as_str()), (Some(0), "waits\n"), "{err}");
    // The command ended by itself: nobody waited ten seconds for it.
    assert!(
        start.elapsed() < Duration::from_secs(8),
        "{:?}",
        start.elapsed()
    );
    assert_eq!(keep(&dir, &["ps"]).1, "");
    let followed = follow.wait_with_output().unwrap();
    assert_eq!(
        String::from_utf8_lossy(&followed.stdout),
        "started as someone in /tmp\nstopped\n"
    );
    // What it wrote is still there, and nothing else is.
    assert_eq!(left(&dir), ["waits.log"]);
    assert_eq!(
        keep(&dir, &["logs", "waits"]).1,
        "started as someone in /tmp\nstopped\n"
    );

    // Stopping what does not run is an error, and so is its second
    // removal.
    assert_eq!(keep(&dir, &["stop", "waits"]).0, Some(1));
    assert_eq!(keep(&dir, &["rm", "waits"]).0, Some(0));
    assert!(left(&dir).is_empty());
    assert_eq!(keep(&dir, &["logs", "waits"]).0, Some(1));
    assert_eq!(keep(&dir, &["rm", "waits"]).0, Some(1));
    assert_eq!(keep(&dir, &["rm", "--force", "waits"]).0, Some(0));
}

/// A container whose command does not want to hear the signal that asks
/// it to end is ended when its time is up; `keep kill` ends one at once, and sends other signals
/// to the command; and a container without a name of its own gets one.
#[test]
fn a_container_that_does_not_end_by_itself_is_ended() {
    let dir = sockets("background-ended");
    let run = |more: &[&str], command: &[&str]| {
        let mut args = vec!["run", "--detach", "--network", "none"];
        args.extend(more);
        let image = alpine();
        args.push(&image);
        args.extend(command);
        let (status, out, err) = keep(&dir, &args);
        assert_eq!(status, Some(0), "{err}");
        out.trim_end().to_string()
    };

    let script = "trap '' TERM; echo started; while true; do sleep 1; done";
    let name = run(&[], &["sh", "-c", script]);
    assert!(!name.is_empty());
    assert_eq!(keep(&dir, &["ps"]).1, format!("{name}\n"));
    logs_with(&dir, &name, "started");
    let start = Instant::now();
    let (status, out, err) = keep(&dir, &["stop", "--time", "1", &name]);
    assert_eq!((status, out.trim_end()), (Some(0), name.as_str()), "{err}");
    assert!(start.elapsed() >= Duration::from_secs(1));
    assert!(
        start.elapsed() < Duration::from_secs(8),
        "{:?}",
        start.elapsed()
    );
    assert_eq!(keep(&dir, &["ps"]).1, "");
    assert_eq!(left(&dir), [format!("{name}.log")]);

    // Signals for the command, and the end without one.
    let script = "trap 'echo one' USR1; trap 'echo two' HUP; echo started; \
                  while true; do sleep 1; done";
    assert_eq!(run(&["--name", "told"], &["sh", "-c", script]), "told");
    logs_with(&dir, "told", "started");
    assert_eq!(keep(&dir, &["kill", "--signal", "USR1", "told"]).0, Some(0));
    logs_with(&dir, "told", "one");
    assert_eq!(keep(&dir, &["kill", "-s", "SIGHUP", "told"]).0, Some(0));
    assert_eq!(logs_with(&dir, "told", "two"), "started\none\ntwo\n");
    let (status, _, err) = keep(&dir, &["kill", "--signal", "NONE", "told"]);
    assert_eq!(status, Some(1));
    assert!(err.contains("not a signal"), "{err}");
    let start = Instant::now();
    let (status, out, err) = keep(&dir, &["kill", "told"]);
    assert_eq!((status, out.as_str()), (Some(0), "told\n"), "{err}");
    assert!(
        start.elapsed() < Duration::from_secs(5),
        "{:?}",
        start.elapsed()
    );
    assert_eq!(keep(&dir, &["ps"]).1, "");

    // Taken away while it runs, if that is asked for.
    assert_eq!(run(&["--name", "short"], &["sleep", "1000"]), "short");
    assert_eq!(keep(&dir, &["rm", "-f", "short"]).0, Some(0));
    assert_eq!(keep(&dir, &["ps"]).1, "");
    assert_eq!(left(&dir), [format!("{name}.log"), "told.log".to_string()]);
}

/// A container whose kernel hears the request to stop and does nothing is
/// ended all the same: its `keep` is ended from outside, and nothing but
/// what the container wrote is left.
#[test]
fn a_container_whose_kernel_does_not_stop_it_is_ended_from_outside() {
    let dir = sockets("background-deaf");
    let (status, out, err) = keep_with(
        &dir,
        &[("KERNEL_DEAF", "1")],
        &[
            "run",
            "--detach",
            "--name",
            "deaf",
            "--network",
            "none",
            &alpine(),
            "sh",
            "-c",
            "trap 'echo stopped; exit 7' TERM; echo started; while true; do sleep 1; done",
        ],
    );
    assert_eq!((status, out.as_str()), (Some(0), "deaf\n"), "{err}");
    logs_with(&dir, "deaf", "started");
    let start = Instant::now();
    let (status, out, err) = keep(&dir, &["stop", "--time", "1", "deaf"]);
    assert_eq!((status, out.as_str()), (Some(0), "deaf\n"), "{err}");
    assert!(
        start.elapsed() < Duration::from_secs(20),
        "{:?}",
        start.elapsed()
    );
    assert_eq!(keep(&dir, &["ps"]).1, "");
    // Its command never heard of it.
    assert_eq!(keep(&dir, &["logs", "deaf"]).1, "started\n");
    assert_eq!(left(&dir), ["deaf.log"]);
}

/// A container that cannot start says so to whoever started it, and
/// leaves nothing.
#[test]
fn a_container_that_does_not_start_in_the_background_says_so() {
    let dir = sockets("background-none");
    let (status, out, err) = keep(&dir, &["run", "-d", "--name", "none", "no-such-image.tar"]);
    assert_eq!((status, out.as_str()), (Some(2), ""), "{err}");
    assert!(err.contains("no-such-image.tar"), "{err}");
    assert!(left(&dir).is_empty());
    assert_eq!(keep(&dir, &["ps"]).1, "");

    // An option that keep does not have is not passed over.
    let (status, _, err) = keep(&dir, &["run", "--privileged", &alpine(), "true"]);
    assert_eq!(status, Some(2));
    assert!(
        err.contains("--privileged: keep has no such option"),
        "{err}"
    );
    let (status, _, err) = keep(&dir, &["run", "-dx", &alpine(), "true"]);
    assert_eq!(status, Some(2));
    assert!(err.contains("-dx"), "{err}");
    let (status, _, err) = keep(&dir, &["run", "--name"]);
    assert_eq!(status, Some(2));
    assert!(err.contains("--name needs a value"), "{err}");
    // In the background, a container needs its name.
    let (status, _, err) = keep(&dir, &["run", "-d", "--repeatable", &alpine(), "true"]);
    assert_eq!(status, Some(2));
    assert!(err.contains("--repeatable"), "{err}");
}

/// What Docker's users write beside the options that do something of
/// their own here: a variable by its name alone, with the value it has
/// outside, a file of variables, names for addresses, the signal that
/// stops the container in place of the image's, and words that say
/// nothing here. An image for another kind of machine is not asked for.
#[test]
fn options_are_written_as_dockers() {
    let dir = sockets("background-options");
    let variables = PathBuf::from(env!("CARGO_TARGET_TMPDIR")).join("background-options.env");
    std::fs::write(
        &variables,
        "# what the container is told\nFIRST=1\n\nSECOND=two words = more\nFROM_OUTSIDE\nNOT_SET\n",
    )
    .unwrap();
    let script = "trap 'echo asked to end; exit 0' USR1; \
                  echo $FIRST/$SECOND/$FROM_OUTSIDE/$ALSO/${NOT_SET-none}/${NEITHER-none}; \
                  grep -c '^192.0.2.9\tdb$\\|^10.0.2.2\tthis-machine$\\|^2001:db8::1\tsix$' /etc/hosts; \
                  echo ready; while true; do sleep 0.1; done";
    let env = [("FROM_OUTSIDE", "outside"), ("ALSO", "also")];
    let (status, out, err) = keep_with(
        &dir,
        &env,
        &[
            "run",
            "-d",
            "--name",
            "said",
            "--env-file",
            variables.to_str().unwrap(),
            "-e",
            "ALSO",
            "-e",
            "NEITHER",
            "--add-host",
            "db:192.0.2.9",
            "--add-host=this-machine:host-gateway",
            "--add-host",
            "six=[2001:db8::1]",
            "--stop-signal",
            "SIGUSR1",
            "--label",
            "a=b",
            "-l",
            "c",
            "--expose",
            "80",
            "--platform",
            "linux/arm64",
            "--pull",
            "never",
            &alpine(),
            "sh",
            "-c",
            script,
        ],
    );
    assert_eq!((status, out.as_str()), (Some(0), "said\n"), "{err}");
    assert_eq!(
        logs_with(&dir, "said", "ready"),
        "1/two words = more/outside/also/none/none\n3\nready\n"
    );
    let start = Instant::now();
    let (status, out, err) = keep(&dir, &["stop", "said"]);
    assert_eq!((status, out.as_str()), (Some(0), "said\n"), "{err}");
    assert!(
        start.elapsed() < Duration::from_secs(8),
        "{:?}",
        start.elapsed()
    );
    assert!(keep(&dir, &["logs", "said"]).1.ends_with("asked to end\n"));
    assert_eq!(keep(&dir, &["rm", "said"]).0, Some(0));

    for (wrong, says) in [
        (&["--platform", "linux/amd64"][..], "arm64 Linux"),
        (&["--stop-signal", "NONE"], "not a signal"),
        (&["--add-host", "db"], "not NAME:ADDRESS"),
        (&["--add-host", "db:somewhere"], "not NAME:ADDRESS"),
        (&["--pull", "sometimes"], "always, missing or never"),
        (&["--env-file", "no-such-file"], "--env-file no-such-file"),
    ] {
        let mut args = vec!["run"];
        args.extend(wrong);
        let alpine = alpine();
        args.extend([alpine.as_str(), "true"]);
        let (status, out, err) = keep(&dir, &args);
        assert_eq!((status, out.as_str()), (Some(2), ""), "{wrong:?}: {err}");
        assert!(err.contains(says), "{wrong:?}: {err}");
    }
}
