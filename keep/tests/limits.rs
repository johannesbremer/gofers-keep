//! How much memory and how much of a processor a tenant gets (`--memory`,
//! `--cpus`).

mod common;
use common::{guests, gvisor, keep};
#[cfg(unix)]
use std::path::PathBuf;
use std::process::Command;
use std::time::Instant;

/// The container's kernel.
fn kernel() -> String {
    gvisor().join("kernel").to_str().unwrap().to_string()
}

fn alpine() -> String {
    std::env::var("IMAGE_ALPINE")
        .expect("IMAGE_ALPINE is not set: run the tests inside `nix develop`")
}

/// A program that takes more memory than it may have is ended, as a
/// process is that Linux ends for the memory it wants, and `keep` says
/// why. It never had more than the limit. With room enough it runs.
#[test]
fn a_program_has_no_more_memory_than_its_limit() {
    let eats = guests().join("eats");
    let eats = eats.to_str().unwrap();
    for (limit, bytes) in [("8m", 8 << 20), ("64m", 64 << 20), ("67108864", 64 << 20)] {
        let (code, out, err) = keep(&["--memory", limit, eats, "100"]);
        assert_eq!((code, out.as_str()), (Some(137), ""), "{limit}: {err}");
        let said = err
            .strip_prefix("keep: more memory was asked for than --memory allows (")
            .and_then(|rest| rest.split_once(" bytes were in use); ended\n"))
            .unwrap_or_else(|| panic!("{limit}: {err}"));
        let used: u64 = said.0.parse().unwrap();
        assert!(used <= bytes, "{limit}: {used} bytes in use");
        // And not much less: it was ended for the page that did not fit.
        assert!(used > bytes - (2 << 20), "{limit}: {used} bytes in use");
    }
    assert_eq!(
        keep(&["--memory", "256m", eats, "100"]),
        (Some(0), "ate 100 MiB\n".into(), String::new())
    );
    // Without a limit there is none.
    assert_eq!(
        keep(&[eats, "300"]),
        (Some(0), "ate 300 MiB\n".into(), String::new())
    );
}

/// What `keep` keeps in its own memory for a program counts as the
/// program's: the supervisor is the program's kernel, and a pipe that
/// nobody reads is memory of the supervisor's, in `keep`'s own process.
/// The limit holds for that too.
#[test]
fn what_keep_keeps_for_a_program_is_within_the_limit() {
    let fills = guests().join("fills");
    let fills = fills.to_str().unwrap();
    let (code, out, err) = keep(&["--memory", "64m", fills, "200"]);
    assert_eq!((code, out.as_str()), (Some(137), ""), "{err}");
    let used: u64 = err
        .strip_prefix("keep: more memory was asked for than --memory allows (")
        .and_then(|rest| rest.split_once(" bytes were in use); ended\n"))
        .unwrap_or_else(|| panic!("{err}"))
        .0
        .parse()
        .unwrap();
    // It got to the limit, give or take what was asked for last.
    assert!(
        used > (48 << 20) && used < (80 << 20),
        "{used} bytes in use"
    );
    assert_eq!(
        keep(&[fills, "200"]),
        (Some(0), "wrote 200 MiB\n".into(), String::new())
    );
}

/// What is no size and no number of processors is refused before anything
/// runs.
#[test]
fn a_limit_has_to_be_one() {
    let eats = guests().join("eats");
    let eats = eats.to_str().unwrap();
    for (option, value) in [
        ("--memory", "1x"),
        ("--memory", "0"),
        ("--memory", "-5m"),
        ("--memory", ""),
        ("--cpus", "0"),
        ("--cpus", "-1"),
        ("--cpus", "half"),
    ] {
        let (code, out, err) = keep(&[option, value, eats, "1"]);
        assert_eq!((code, out.as_str()), (Some(2), ""), "{option} {value}");
        assert!(
            err.starts_with(&format!("keep: {option} {value}: not a ")),
            "{err}"
        );
    }
}

/// With a share of a processor, `keep` uses no more of the processor's time
/// than that share of the time that passes. The share holds whatever else
/// this machine does, so the test does not depend on how fast it is.
#[test]
fn a_program_has_no_more_of_a_processor_than_its_share() {
    // About half a second of work for a whole processor.
    let program = guests().join("spins");
    // What the program used of the processor, as the system counted it
    // for this one child, and the time that passed.
    let used = |share: Option<&str>| {
        let start = Instant::now();
        let mut command = Command::new(env!("CARGO_BIN_EXE_keep"));
        if let Some(share) = share {
            command.args(["--cpus", share]);
        }
        let child = command
            .arg(&program)
            .arg("600")
            .stdout(std::process::Stdio::null())
            .spawn()
            .unwrap();
        let processor = processor_time_of(child);
        (processor, start.elapsed().as_secs_f64())
    };
    // The tests of containers take a processor each: not while this one
    // measures.
    let _alone = ALONE.lock().unwrap();
    let (processor, passed) = used(Some("0.25"));
    // A quarter, one period of a tenth of a second more at most, and what
    // `keep` needs to start.
    assert!(
        processor <= 0.25 * passed + 0.3,
        "{processor} s of the processor in {passed} s"
    );
    // The program had work for more than that: it took its time.
    assert!(passed > 2.0 * processor, "{processor} s in {passed} s");
    // A whole processor or more is no limit.
    let (processor, passed) = used(Some("4"));
    assert!(
        passed < 1.5 * processor + 0.5,
        "{processor} s in {passed} s"
    );
}

/// Wait for `child`, which is to end well: the seconds of processor time
/// it used, as the system counted them for this one child.
#[cfg(unix)]
fn processor_time_of(child: std::process::Child) -> f64 {
    let mut usage: libc::rusage = unsafe { core::mem::zeroed() };
    let mut status = 0;
    let pid = unsafe { libc::wait4(child.id() as i32, &mut status, 0, &mut usage) };
    assert_eq!((pid, status), (child.id() as i32, 0));
    let seconds = |t: libc::timeval| t.tv_sec as f64 + t.tv_usec as f64 / 1e6;
    seconds(usage.ru_utime) + seconds(usage.ru_stime)
}

#[cfg(windows)]
fn processor_time_of(mut child: std::process::Child) -> f64 {
    use std::os::windows::io::AsRawHandle;
    unsafe extern "system" {
        /// When the process started and ended, and its processor time in
        /// the kernel and outside it, each in tenths of microseconds.
        fn GetProcessTimes(
            process: *mut core::ffi::c_void,
            started: *mut u64,
            ended: *mut u64,
            inside: *mut u64,
            outside: *mut u64,
        ) -> i32;
    }
    assert!(child.wait().unwrap().success());
    let mut times = [0u64; 4];
    let [started, ended, inside, outside] = &mut times;
    let asked = unsafe { GetProcessTimes(child.as_raw_handle(), started, ended, inside, outside) };
    assert_ne!(asked, 0);
    (times[2] + times[3]) as f64 / 1e7
}

/// One test at a time starts programs, where a test measures what its
/// children used.
static ALONE: std::sync::Mutex<()> = std::sync::Mutex::new(());

#[cfg(unix)]
/// Run a script in a container with `more` options and the directory
/// `dir` at `/work`: its exit status, and what it wrote.
fn container(dir: &std::path::Path, more: &[&str], script: &str) -> (Option<i32>, String, String) {
    let _alone = ALONE.lock().unwrap();
    let kernel = kernel();
    let volume = format!("{}:/work", dir.display());
    let alpine = alpine();
    let mut args = vec![
        "run",
        "--kernel",
        &kernel,
        "--network",
        "none",
        "--volume",
        &volume,
    ];
    args.extend(more);
    args.extend([alpine.as_str(), "sh", "-c", script]);
    keep(&args)
}

#[cfg(unix)]
/// A directory with the program that takes memory, for a container.
fn with_eats(name: &str) -> PathBuf {
    let dir = PathBuf::from(env!("CARGO_TARGET_TMPDIR")).join(name);
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    std::fs::copy(guests().join("pages64/eats"), dir.join("eats")).unwrap();
    dir
}

/// A container with a limit on its memory. Its processes are told how much
/// is left for them beside the container's kernel. A process that wants
/// more does not get it and ends with a fault, a file in memory grows as
/// far as there is room, and the container goes on: when the memory is
/// given back, the next process has it. The same when every run is the
/// same.
#[cfg(unix)] // A container gets no directory on Windows yet.
#[test]
fn a_container_keeps_within_its_memory() {
    let dir = with_eats("limits-memory");
    let script = "head -1 /proc/meminfo
        /work/eats 100; echo status $?
        /work/eats 400 2>/dev/null; echo status $?
        dd if=/dev/zero of=/tmp/big bs=1M count=400 2>/dev/null; echo status $?
        size=$(stat -c %s /tmp/big); test $size -gt 250000000 && test $size -lt 330000000 && echo most of it
        : > /tmp/big
        /work/eats 250; echo status $?";
    // 512 MiB, of which 192 MiB are the kernel's part.
    let expected = "MemTotal:         327680 kB\n\
        ate 100 MiB\nstatus 0\n\
        status 139\n\
        status 1\n\
        most of it\n\
        ate 250 MiB\nstatus 0\n";
    for more in [
        &["--memory", "512m"][..],
        &["--memory", "512m", "--repeatable"],
    ] {
        let (code, out, err) = container(&dir, more, script);
        assert_eq!((code, out.as_str()), (Some(0), expected), "{more:?}: {err}");
    }
    // Without a limit, all of it fits.
    let (code, out, err) = container(&dir, &[], "/work/eats 400");
    assert_eq!((code, out.as_str()), (Some(0), "ate 400 MiB\n"), "{err}");
}

/// A limit that leaves nothing for the container beside its kernel is
/// refused, with what the kernel takes.
#[cfg(unix)] // A container gets no directory on Windows yet.
#[test]
fn a_container_needs_room_for_its_kernel() {
    let dir = with_eats("limits-small");
    let (code, out, err) = container(&dir, &["--memory", "100m"], "echo started");
    assert_eq!(
        (code, out.as_str(), err.as_str()),
        (
            Some(2),
            "",
            "keep: --memory 100m: a container needs 240m at least, 192m of them for its kernel\n"
        )
    );
}

/// The memory `keep` counts for a container, as `KEEP_MEMORY=1` reports it:
/// all of it but the memory objects, and the part that is translated code.
/// The memory objects are the container's kernel's memory, counted up to
/// the highest page it ever mapped, in its steps of 16 MiB: how high that
/// went depends on when the kernel came to use again what its processes
/// gave back, and is not counted here.
fn counted(script: &str) -> (u64, u64) {
    let _alone = ALONE.lock().unwrap();
    let out = Command::new(env!("CARGO_BIN_EXE_keep"))
        .env("KEEP_MEMORY", "1")
        .args([
            "run",
            "--kernel",
            &kernel(),
            "--network",
            "none",
            "--repeatable",
        ])
        .args([alpine().as_str(), "sh", "-c", script])
        .output()
        .unwrap();
    assert!(out.status.success());
    let err = String::from_utf8(out.stderr).unwrap();
    let line = err
        .lines()
        .find(|l| l.contains("bytes of memory at the end"))
        .unwrap_or_else(|| panic!("{err}"));
    let numbers: Vec<u64> = line
        .split(|c: char| !c.is_ascii_digit())
        .filter_map(|n| n.parse().ok())
        .collect();
    (numbers[1] + numbers[3] + numbers[4], numbers[3])
}

/// A container that starts and ends processes one after another does not
/// take more and more memory for their translated code: the code cache of
/// a sandbox is used again from its start when the sandbox is handed out
/// again. (It was not, and every process left its code behind.)
#[test]
fn processes_that_are_over_leave_no_code_behind() {
    let many = |n: u32| format!("for i in $(seq 1 {n}); do cat /etc/hostname; done > /dev/null");
    let (few_all, few_code) = counted(&many(50));
    let (many_all, many_code) = counted(&many(400));
    assert!(
        many_code < few_code + (4 << 20),
        "{few_code} bytes of code after 50 processes, {many_code} after 400"
    );
    assert!(
        many_all < few_all + (48 << 20),
        "{few_all} bytes after 50 processes, {many_all} after 400"
    );
}
