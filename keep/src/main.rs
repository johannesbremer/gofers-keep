use keep::{Keep, Stop};
use std::process::exit;

fn main() {
    let mut args: Vec<String> = std::env::args().collect();
    // `keep --scan PROGRAM` lists the instruction words in the program's
    // code that the translator does not know, one per line with its
    // address. Not all of them are instructions: code has data in between.
    if args.len() == 3 && args[1] == "--scan" {
        let file = std::fs::read(&args[2]).unwrap_or_else(|e| {
            eprintln!("keep: {}: {e}", args[2]);
            exit(2);
        });
        let image = supervisor::elf::parse(&file, 0, u64::MAX).unwrap_or_else(|e| {
            eprintln!("keep: {}: {e}", args[2]);
            exit(2);
        });
        for s in image.segments.iter().filter(|s| s.exec) {
            for (i, b) in s.data.chunks_exact(4).enumerate() {
                let w = u32::from_le_bytes(b.try_into().unwrap());
                if !translator::supported(w) {
                    println!("{:x} {w:08x}", s.addr + 4 * i as u64);
                }
            }
        }
        exit(0);
    }
    const USAGE: &str = "usage: keep run [OPTION]... IMAGE [COMMAND [ARGUMENT]...]\n       \
        keep [--env NAME=VALUE]... PROGRAM [ARGUMENT]...\n       \
        keep --scan PROGRAM\n\n\
        `keep run` starts a container from IMAGE, a Docker image as `docker save` writes it,\n\
        and runs COMMAND in it, or the command the image names. Its options:\n\n  \
        --kernel KERNEL       the container's kernel (gvisor/build.sh builds it);\n                        \
        without it, $KEEP_KERNEL\n  \
        --env NAME=VALUE      a variable of the environment, over the image's\n  \
        --workdir DIRECTORY   where the command starts, in place of the image's\n  \
        --user USER[:GROUP]   who the command runs as, in place of the image's user:\n                        \
        names of the image's /etc/passwd and /etc/group, or numbers\n  \
        --hostname NAME       the container's name for itself\n  \
        --entrypoint PROGRAM  the program that gets COMMAND as its arguments, in place\n                        \
        of the image's; none if PROGRAM is empty\n  \
        --volume DIRECTORY:PLACE\n                        \
        the container gets DIRECTORY of this machine at PLACE: its files are\n                        \
        copied in when the container starts, and what the container made of\n                        \
        them is written back when its command is over. Symbolic links are\n                        \
        left alone\n  \
        --repeatable          the container's clock and random numbers are its own: the\n                        \
        clock starts at a fixed moment, a sleep takes no time, and the\n                        \
        random bytes are always the same, so that every run is the same\n\n\
        If `keep run` is started at a terminal, the container has the terminal: its\n\
        command reads what is typed and can ask for the terminal's size.\n\
        An interrupt, or another signal that asks keep to end, is passed on to the\n\
        container's command the first time. The second one ends keep at once.\n\
        The second form runs a static arm64 Linux program in the sandbox by itself.";
    let usage = || -> ! {
        eprintln!("{USAGE}");
        exit(2);
    };
    let mut env: Vec<String> = Vec::new();
    // A container has the host's time and random numbers, unless told
    // otherwise. A program by itself has its own.
    let mut real_time = false;
    let container = args.len() > 1 && args[1] == "run";
    let args = if container {
        // keep run [OPTION]... IMAGE [COMMAND [ARGUMENT]...]
        let mut at = 2;
        let mut kernel = std::env::var("KEEP_KERNEL").ok();
        // What the container's kernel is told of the container.
        let mut description: Vec<String> = Vec::new();
        real_time = true;
        loop {
            let option = args.get(at).map(String::as_str);
            let value = args.get(at + 1);
            match (option, value) {
                (Some("--repeatable"), _) => {
                    real_time = false;
                    at += 1;
                    continue;
                }
                (Some("--kernel"), Some(value)) => kernel = Some(value.clone()),
                (Some("--volume"), Some(value)) => {
                    let Some((directory, place)) = value.split_once(':') else {
                        usage();
                    };
                    // The directory is opened here, once. The container
                    // reaches what is in it by calls that take a handle and
                    // one name, never a path.
                    let opened = std::fs::File::open(directory).unwrap_or_else(|e| {
                        eprintln!("keep: {directory}: {e}");
                        exit(2);
                    });
                    if !opened.metadata().is_ok_and(|m| m.is_dir()) {
                        eprintln!("keep: {directory}: not a directory");
                        exit(2);
                    }
                    keep::files::set_directory(opened);
                    description.extend(["--volume".into(), place.into()]);
                }
                // What the container is to be beyond its image: the
                // container's kernel reads these, and knows the image.
                (
                    Some(
                        option @ ("--env" | "--workdir" | "--user" | "--hostname" | "--entrypoint"),
                    ),
                    Some(value),
                ) => description.extend([option.to_string(), value.clone()]),
                _ => break,
            }
            at += 2;
        }
        if at >= args.len() || args[at].starts_with("--") {
            usage();
        }
        let Some(kernel) = kernel else {
            eprintln!("keep: no kernel for the container: give --kernel, or set KEEP_KERNEL");
            exit(2);
        };
        // The image is all of the host's files that the container gets,
        // and only to read: the host layer copies its bytes on request.
        let image = std::fs::File::open(&args[at]).unwrap_or_else(|e| {
            eprintln!("keep: {}: {e}", args[at]);
            exit(2);
        });
        keep::host::set_image(image);
        let mut all = vec![kernel];
        all.extend(description);
        all.push("--".into());
        all.extend(args.split_off(at + 1));
        all
    } else {
        // keep [--env NAME=VALUE]... PROGRAM [ARGUMENT]...
        let mut at = 1;
        while at + 1 < args.len() && args[at] == "--env" {
            env.push(args[at + 1].clone());
            at += 2;
        }
        if at >= args.len() || args[at].starts_with("--") {
            usage();
        }
        args.split_off(at)
    };
    let file = std::fs::read(&args[0]).unwrap_or_else(|e| {
        eprintln!("keep: {}: {e}", args[0]);
        exit(2);
    });
    let arg_refs: Vec<&str> = args.iter().map(String::as_str).collect();
    let env_refs: Vec<&str> = env.iter().map(String::as_str).collect();
    let mut keep = Keep::load(&file, &arg_refs, &env_refs).unwrap_or_else(|e| {
        eprintln!("keep: {}: {e}", args[0]);
        exit(2);
    });
    // `KEEP_TRACE=1` lists the program's system calls when it has stopped.
    if real_time {
        keep.real_time();
    }
    // `KEEP_TRACE=live` shows each one as it is made.
    let trace = std::env::var_os("KEEP_TRACE").is_some();
    if std::env::var("KEEP_TRACE").is_ok_and(|v| v == "live") {
        keep.trace_live();
    } else if trace {
        keep.trace();
    }
    // A container that is started at a terminal has it for its own.
    if container {
        keep::outside::take_terminal();
    }
    let stop = keep.run();
    keep::outside::give_back_terminal();
    if trace {
        for (nr, a, result) in keep.traced() {
            eprintln!(
                "keep: syscall {nr}({:#x}, {:#x}, {:#x}, {:#x}) = {:#x}",
                a[0], a[1], a[2], a[3], result
            );
        }
        for path in keep.missing() {
            eprintln!("keep: no file {path}");
        }
    }
    for (pc, word) in keep.untranslated() {
        match word {
            Some(w) => eprintln!(
                "keep: an application came to instruction {w:#010x} at {pc:#x}, which is not translated yet"
            ),
            None => eprintln!("keep: an application came to {pc:#x}, where no instruction is"),
        }
    }
    // Exit statuses for a program that did not exit by itself follow what a
    // shell reports for a signal: 128 + the signal's number on Linux.
    match stop {
        Stop::Exit(code) => exit(code),
        Stop::Fault {
            signal,
            addr,
            in_region,
        } => {
            let what = match signal {
                libc::SIGILL => "ran an undefined instruction in the code cache",
                _ if in_region => "touched memory it does not have",
                _ => "faulted outside its region",
            };
            eprintln!("keep: the program {what} (address {addr:#x}); stopped");
            exit(128 + 11);
        }
        Stop::Unsupported { pc, word: Some(w) } => {
            eprintln!("keep: instruction {w:#010x} at {pc:#x} is not translated yet; stopped");
            exit(128 + 4);
        }
        Stop::Unsupported { pc, word: None } => {
            eprintln!("keep: the program jumped to {pc:#x}, where it has no memory; stopped");
            exit(128 + 11);
        }
        Stop::BadJump { pc } => {
            eprintln!("keep: the program jumped to {pc:#x}, which is not a code address; stopped");
            exit(128 + 11);
        }
        Stop::Deadlock => {
            eprintln!("keep: every thread of the program waits for another; stopped");
            exit(70);
        }
        Stop::Denied => {
            eprintln!("keep: supervisor bug: the gate did not let the program go on; stopped");
            exit(70);
        }
        Stop::Refused { at, word } => {
            eprintln!(
                "keep: translator bug: the checker refused {word:#010x}, emitted for code-cache address {at:#x}; stopped"
            );
            exit(70);
        }
    }
}
