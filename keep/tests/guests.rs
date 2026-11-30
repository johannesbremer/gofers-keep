//! Runs the guest programs of `guest/` in the sandbox.

mod common;
use common::{guests, run};
use std::process::Command;

#[test]
fn hello() {
    assert_eq!(
        run("hello"),
        (Some(0), "Hello, world!\n".into(), String::new())
    );
}

#[test]
fn a_c_program() {
    assert_eq!(
        run("chello"),
        (
            Some(0),
            "Hello from C!\nfib(20) = 6765\n".into(),
            String::new()
        )
    );
}

#[test]
fn a_c_program_with_a_c_library() {
    let (code, out, err) = run("mhello");
    let path = guests().join("mhello");
    assert_eq!(
        (code, out, err),
        (
            Some(0),
            format!(
                "Hello from musl! 1 argument(s), the first is \"{}\".\n",
                path.display()
            ),
            String::new()
        )
    );
}

#[test]
fn the_c_library_computes_what_it_should() {
    // The expected lines were computed outside the sandbox, from the
    // definitions of the operations, not by running the program elsewhere.
    let expected = "format: abc-00042-beef-1234567890123-z (30)\n\
        sorted: -8 -3 0 1 5 5 9 14 27 100\n\
        string: 19 quick brown fox 32 brown fox\n\
        parse: -12345 255 511\n\
        hash: 95f06194f90f5fe1\n\
        divide: -27027 -4 41237113 46 -7642478347751\n\
        sum: 5050 shift: 53e43d7f84000000 ff2be0c329f21ebf\n";
    assert_eq!(run("mtest"), (Some(0), expected.into(), String::new()));
}

/// The atomic instructions of ARMv8.1 from four threads: counters by
/// ldadd in three sizes and by a loop of cas, and set, clr, eor and swp,
/// which give what was there. The expected line is computed from the
/// definitions.
#[test]
fn newer_atomics_are_atomic() {
    assert_eq!(
        run("atomics"),
        (
            Some(0),
            "atomics: 40000 120000 40000 64; 100 1f0 1f0 10f ab; 40000\n".into(),
            String::new()
        )
    );
}

/// Exclusive loads and stores of pairs: four threads add to a counter of
/// 128 bits, none of their additions is lost, and a store without an open
/// pair does not go through.
#[test]
fn exclusive_pairs_are_atomic() {
    assert_eq!(
        run("pairs"),
        (
            Some(0),
            "pairs: 8 13497, a store without a pair failed\n".into(),
            String::new()
        )
    );
}

/// SIMD and floating-point instructions: structure loads and stores, single
/// lanes, the registers across a system call and across an instruction the
/// supervisor emulates, and scalar floating point. The program compares
/// each with plain C on bytes.
#[test]
fn vector_instructions_compute_what_they_should() {
    assert_eq!(
        run("vectors"),
        (
            Some(0),
            "vectors: 21 of 21 checks held\n".into(),
            String::new()
        )
    );
}

/// `malloc`, `realloc`, `calloc` and `free`, through `brk` and `mmap`. The
/// numbers were computed outside the sandbox.
#[test]
fn the_c_library_gets_memory_from_the_system() {
    let expected = "list: 50005000\n\
        grown to 1048576 bytes: 9dd29076f2080000\n\
        large: 0 bytes not zero, the last one now 42\n\
        again: the last one is 0\n\
        5 GiB: refused\n";
    assert_eq!(run("malloc"), (Some(0), expected.into(), String::new()));
}

/// Memory a program says it does not need any more reads as zeros
/// afterwards, as Linux promises (`madvise` with `MADV_DONTNEED`). The Go
/// runtime counts on that for the memory of its heap that it gives back
/// and takes again.
#[test]
fn memory_that_is_not_needed_reads_as_zeros() {
    let expected = "mmap: 1 1 1
again: 1
brk: 1 1 1
";
    assert_eq!(run("fresh"), (Some(0), expected.into(), String::new()));
}

/// A program that writes machine code and runs it: when it writes other
/// code in the same place and says so, or maps the place anew, the new
/// code runs. Also where a function that stayed as it was calls one that
/// was written anew.
#[test]
fn code_that_is_written_anew_is_what_runs() {
    let expected = "first: 50000\nwritten anew: 150000\nmapped anew: 5000\n\
        one calls another: 50050\nthe other written anew: 350050\n";
    assert_eq!(run("rewrites"), (Some(0), expected.into(), String::new()));
}

/// The Go runtime: it starts threads, sets up its heap and its signal
/// handlers, and prints. `println` writes to standard error.
#[test]
fn a_go_program() {
    assert_eq!(
        run("gohello"),
        (Some(0), String::new(), "Hello from Go!\n".into())
    );
}

/// Goroutines over channels, a mutex under contention, garbage for many
/// collections, a map, formatted floating point, a timer. The expected
/// output is what the program prints when it runs natively.
#[test]
fn the_go_runtime_at_work() {
    let expected = "sums: [500500 2001000 4501500 8002000 12502500 18003000 24503500 32004000]\n\
        counter: 40000\n\
        garbage: 9999500000\n\
        words: 9 the: 3 BROWN\n\
        floats: 3.141593 1.414e+10 0.3333333333333333 -3\n\
        fma: -5366162204393472\n\
        timer: slept at least 30ms: true\n";
    assert_eq!(run("gotest"), (Some(0), expected.into(), String::new()));
}

/// Eight goroutines add to one counter and swap another, 20,000 times
/// each. An update lost between an exclusive load and its store would
/// show in the sums.
#[test]
fn atomic_updates_are_not_lost() {
    assert_eq!(
        run("goatomic"),
        (
            Some(0),
            "added: 160000 swapped: 480000\n".into(),
            String::new()
        )
    );
}

/// Signals in a C program: a handler runs and returns with the registers
/// as they were; a blocked signal arrives when it is unblocked, on the
/// alternate stack; an ignored one does nothing; one without a handler
/// ends the program, with the status a shell reports for it.
#[test]
fn signals_are_delivered() {
    let expected = "handler ran for signal 10 (10 in its info), on the ordinary stack: 1\n\
        after it: 3 42\n\
        while blocked: 0\n\
        after unblocking: 12, on the alternate stack: 1\n\
        an ignored signal does nothing\n";
    assert_eq!(
        run("signal"),
        (Some(128 + 10), expected.into(), String::new())
    );
}

/// A goroutine spins without calling a function. The Go runtime takes the
/// processor back from it with a signal; without delivery the program
/// would never end.
#[test]
fn go_preempts_a_spinning_goroutine() {
    assert_eq!(
        run("gopreempt"),
        (
            Some(0),
            "the main goroutine ran again while another one spins\n".into(),
            String::new()
        )
    );
}

/// A fault in the guest's own code is its signal: the handler is told the
/// address, and can jump out or change the interrupted registers and
/// return. Without a handler the fault ends the program.
#[test]
fn a_fault_is_a_signal_for_the_guest() {
    let (code, out, err) = run("segv");
    assert_eq!(
        out,
        "a load at 0x18 faulted, and the handler jumped out\n\
         a load at 0x2000 faulted, and the handler made it give 77\n"
    );
    assert_eq!(code, Some(139));
    assert!(
        err.contains("touched memory it does not have (address 0x8)"),
        "{err}"
    );
}

/// A handler that gives the missing memory and returns makes the
/// instruction run again. For that the registers at the fault have to be
/// as they were before the instruction, for every kind of load and store,
/// also when half of it was done, and for a jump to where no code is.
#[test]
fn an_instruction_runs_again_after_a_fault() {
    assert_eq!(
        run("restart"),
        (
            Some(0),
            "47 of 47 instructions ran again after a fault, as if there had been none\n".into(),
            String::new()
        )
    );
}

/// Memory without an address is the same bytes at every place it is
/// mapped, and a store to a read-only mapping of it faults.
#[test]
fn memory_is_shared_between_the_places_it_is_mapped() {
    let expected = "at the second place: written at the first place\n\
        at the first and the second place: written at the third place, written at the third place\n\
        a store to the read-only place: 1 fault, then at the first place: x\n\
        after plain memory was put at the first place: written at the first place\n\
        after the first place is gone: written at the third place\n\
        giving a page back: Not supported\n\
        asking for a page ahead: done\n";
    assert_eq!(run("shared"), (Some(0), expected.into(), String::new()));
}

/// A program in the sandbox can be a kernel that runs an application in a
/// second sandbox. The application's system calls and faults come back to
/// the kernel, which answers them; the application cannot reach the
/// kernel's memory; the kernel can ask for its thread back; and two
/// applications can have the same memory, one of them to read only.
#[test]
fn a_kernel_in_the_sandbox_runs_applications() {
    let expected = "a sandbox for the application: 1\n\
        the application writes: hello from the application\n\
        the application faults at 0x30000, to read\n\
        the application faults at 0x40008, to write\n\
        the application reaches for the kernel's memory, and has none there\n\
        the application faults at 0x50070, to run\n\
        the application exits with 37\n\
        its data, as the kernel sees it: 27 and 1234\n\
        its registers: x20 = 1234, x21 = 3, x24 = 7\n\
        the kernel's memory: as it was\n\
        asked for before: back at once\n\
        asked for by another thread: back, still in its loop: yes\n\
        at a word that is no instruction: back\n\
        the second application stores to the first one's data: a fault at 0x20000, to write\n\
        the first one's data: 27\n\
        a sandbox handed out again: the same, and in it a fault at 0x10000, to run\n";
    // The application is sent to a word that is no instruction, on
    // purpose. Its kernel is told, and `keep` says so too.
    let noted = "keep: an application came to instruction 0x00000000 at 0x10064, \
        which is not translated yet\n";
    assert_eq!(run("kernel"), (Some(0), expected.into(), noted.into()));
}

/// Go turns the fault of a nil pointer into a panic that the program
/// recovers from.
#[test]
fn go_recovers_from_a_nil_pointer() {
    let expected = "2 <nil>\n\
        0 recovered: runtime error: invalid memory address or nil pointer dereference\n\
        0 recovered: runtime error: invalid memory address or nil pointer dereference\n\
        at the end: assignment to entry in nil map\n";
    assert_eq!(run("gonil"), (Some(0), expected.into(), String::new()));
}

/// A program gets the arguments and the environment it is started with.
#[test]
fn arguments_and_environment_reach_the_program() {
    let out = Command::new(env!("CARGO_BIN_EXE_keep"))
        .args(["--env", "GREETING=hello"])
        .arg(guests().join("goargs"))
        .args(["one", "two words", "--three"])
        .output()
        .unwrap();
    assert_eq!(out.status.code(), Some(0));
    assert_eq!(
        String::from_utf8(out.stdout).unwrap(),
        "3 arguments: [one two words --three]\nGREETING is hello\n"
    );
}

/// The guest's threads take the same turns on every run: two runs make
/// the same system calls with the same arguments and results, in the same
/// order.
#[test]
fn a_run_with_threads_can_be_repeated() {
    let trace = || {
        let out = Command::new(env!("CARGO_BIN_EXE_keep"))
            .arg(guests().join("gotest"))
            .env("KEEP_TRACE", "1")
            .output()
            .unwrap();
        assert_eq!(out.status.code(), Some(0));
        String::from_utf8(out.stderr).unwrap()
    };
    let first = trace();
    // How many calls there are depends on how often the threads take
    // turns: about 850 since blocks jump to each other without the
    // nucleus, more before.
    assert!(
        first.lines().count() > 500,
        "the trace is too short to mean much"
    );
    assert!(first.contains("syscall 220("), "no thread was started");
    assert_eq!(first, trace());
}

#[test]
fn registers_stack_and_flags_are_kept() {
    assert_eq!(run("regs"), (Some(0), ".".into(), String::new()));
}

#[test]
fn a_store_far_outside_stays_in_the_region_and_faults() {
    let (code, out, err) = run("fault");
    assert_eq!((code, out.as_str()), (Some(139), ""));
    assert!(
        err.contains("touched memory it does not have (address 0xf0000000)"),
        "{err}"
    );
}

#[test]
fn a_load_past_the_region_hits_the_guard_zone() {
    let (code, out, err) = run("guard");
    assert_eq!((code, out.as_str()), (Some(139), ""));
    // 0xfffffff8 + 32760
    assert!(
        err.contains("touched memory it does not have (address 0x100007ff0)"),
        "{err}"
    );
}

#[test]
fn a_jump_to_no_memory_stops_the_program() {
    let (code, _, err) = run("wild");
    assert_eq!(code, Some(139));
    assert!(
        err.contains("jumped to 0x12345678, where it has no memory"),
        "{err}"
    );
}

#[test]
fn a_jump_into_an_instruction_stops_the_program() {
    let (code, _, err) = run("odd");
    assert_eq!(code, Some(139));
    assert!(err.contains("which is not a code address"), "{err}");
}

#[test]
fn an_unknown_instruction_stops_the_program() {
    let (code, _, err) = run("unsupported");
    assert_eq!(code, Some(132));
    assert!(err.contains("instruction 0xd5382040 at 0x"), "{err}");
}
