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
    // keep [--env NAME=VALUE]... PROGRAM [ARGUMENT]...
    let mut env: Vec<String> = Vec::new();
    let mut at = 1;
    while at + 1 < args.len() && args[at] == "--env" {
        env.push(args[at + 1].clone());
        at += 2;
    }
    if at >= args.len() || args[at].starts_with("--") {
        eprintln!(
            "usage: keep [--env NAME=VALUE]... PROGRAM [ARGUMENT]...\n       keep --scan PROGRAM\n\nRuns a static arm64 Linux program in the sandbox."
        );
        exit(2);
    }
    let args = args.split_off(at);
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
    let trace = std::env::var_os("KEEP_TRACE").is_some();
    if trace {
        keep.trace();
    }
    let stop = keep.run();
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
