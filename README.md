# gofers-keep

Runs unmodified Docker images natively on macOS, Windows, Linux and FreeBSD
as an ordinary user-space program, with a machine-checked proof that a
container cannot leave its sandbox. Each tenant runs under its own gVisor
Sentry inside a software sandbox, and a small proven nucleus stands between
the sandbox and the host. The design is in [docs/DESIGN.md](docs/DESIGN.md).

Containers start from unmodified images of Docker's registry, on macOS on
Apple Silicon, on arm64 Linux and on arm64 Windows. Eighty-seven of
Docker's official images are started on all three on every push, and
each does what it is for ([docs/IMAGES.md](docs/IMAGES.md)):

```console
$ export KEEP_KERNEL=gvisor/out/kernel      # the container's kernel, built by gvisor/build.sh
$ export KEEP_PULL=pull/out/pull.tar        # the program that fetches images, built by pull/build.sh
$ keep run hello-world                      # by its name: fetched from Docker's registry the first time
keep: hello-world:latest is not here yet: fetching it
layer 1 of 1: 0 MiB
sha256:8c1bdbe92e92a6c632bd8ece95b3547a40c7607df1e44fd91f649a030a4abdd1
Hello from Docker!
This message shows that your installation appears to be working correctly.
...
$ keep run $IMAGE_HELLO_WORLD               # or a file: the image, pinned by digest in flake.nix
Hello from Docker!
...
$ keep run $IMAGE_ALPINE sh -c 'head -2 /etc/os-release; ls / | wc -l; uname -sm'
NAME="Alpine Linux"
ID=alpine
17
Linux aarch64
$ keep run $IMAGE_ALPINE                    # at a terminal: the image's shell, with a prompt
/ # tty
/dev/pts/0
/ # exit
$ keep run $IMAGE_ALPINE sh -c 'apk add --no-cache curl >/dev/null && curl -sI https://example.com | head -1'
HTTP/2 200
$ echo from the Mac > notes/a.txt           # a directory of this machine, as it is
$ keep run --volume $PWD/notes:/notes $IMAGE_ALPINE sh -c 'cat /notes/a.txt; echo from the container > /notes/b.txt'
from the Mac
$ cat notes/b.txt
from the container
$ keep run --memory 512m --cpus 0.5 $IMAGE_ALPINE head -1 /proc/meminfo
MemTotal:         327680 kB
$ keep run --name web $IMAGE_ALPINE sleep 8 &
$ keep ps
web
$ keep exec web ps -o pid,args              # a second command in the container that runs
PID   COMMAND
    1 sleep 8
    2 ps -o pid,args
```

An image is named as Docker names it (`redis:7`, `grafana/grafana`,
`ghcr.io/OWNER/NAME:TAG`) and fetched from its registry the first time, or
it is a file as `docker save` writes it. What fetches an image is a program
in a container of its own, so the code that speaks to a registry and
unpacks what it sends is as untrusted as the image. The container's kernel is
gVisor's, and it runs in a sandbox itself; each process of the container
runs in a further sandbox. No code of an image or of gVisor runs as it is:
it is rewritten by an untrusted translator, every word of the result passes
the proven checker, and only then is it written into a code cache, the only
memory a sandboxed thread can execute ([The first run](#the-first-run)).

This is a first run, not a product. A container has its standard input,
output and error, a terminal if it is started at one, the host's time and
random numbers, a network, and one directory of the host if it is given
one, whose files it reads and writes where they are.
Its connections are made for it by `keep`, one by one, to any address but
this machine's own loopback. It has nothing else of the host, and
one thread of the host for all its processes ([Limits](#limits) and the
list at the end of [The first run](#the-first-run)).

Among the images that do what they are for, unchanged:
`ubuntu`, `debian`, `nginx`, `httpd`, `redis`, `memcached`, `postgres`,
`mariadb`, `mongo`, `python`, `node`, `perl`, `ruby`, `php`,
`eclipse-temurin` (Java), `golang`, `rust`, `caddy`, `registry`,
`haproxy`, `eclipse-mosquitto`, `nats`, `traefik`, `tomcat`, `rabbitmq`,
`influxdb`, `couchdb`, `zookeeper`, `solr`, `neo4j`, `varnish`,
`wordpress`, `cassandra`, `elasticsearch`, `ghost`, `adminer` and `gcc`. [docs/IMAGES.md](docs/IMAGES.md)
has all of them, what each was asked to do, how long it took, and what does not work.

The rest is the proof side. The sandbox items below chain into one theorem
about a whole run of such a program (`keep_run`): from the memory setup,
through sandboxed code and every entry into the nucleus, to the return to
the host, the machine is only ever in sandboxed code that is confined to
its region, in the nucleus's own 45 instructions, or in the handler. What
the theorem assumes is listed under [The first run](#the-first-run).

- **The sandbox rules** (`sfi/`): a first proof, on a toy arm64 machine,
  that code accepted by the checker cannot load, store or jump outside its
  sandbox.
- **The checker** (`checker/`): the Rust code that decides which 32-bit
  instruction words may enter the code cache, proven to decide exactly as
  the rules.
- **The sandbox rules on real arm64** (`sfi-arm64/`): the same result for
  the checker on real instruction words, on the arm64 semantics of the
  Arm64 verification engine (its decoder, its memory with permissions, its
  step relation).
- **The nucleus core** (`nucleus/`, `lean/`, `refinement/`): the operations
  the nucleus offers, as a Lean model, a Rust implementation, and a proof
  that the Rust code behaves as the model.

The core and its model were written for an earlier design in which the
nucleus was an OS kernel serving many tenants (until 2026-11-18). The proofs
still hold. Which of them still matter in user space is listed under
[Limits](#limits) and in the design notes. The call contract (`contract/`)
is older still and not connected to the core.

| Path | What it is | Status |
|---|---|---|
| `sfi/Sfi/Rules.lean`, `Machine.lean` | Toy arm64 machine (15 instruction forms), a checker that judges each instruction on its own, and the proof that checked code stays in its sandbox over arbitrary runs, with the nucleus replacing code at any time | Checked by Lean, no `sorry`, axioms `propext`, `Classical.choice` and `Quot.sound` only |
| `sfi/Sfi/Word.lean`, `WordTest.lean` | The checker on real 32-bit instruction words, for a whitelist of 63 encodings: 35 of integer arithmetic (the checksums among them), loads, stores and branches, and 28 of floating point and vectors; tested against 82 words from a real assembler | Checked by Lean |
| `tools/sfi_mutants.py` | Drops or weakens one checker rule at a time (36 mutants) and expects the proof to fail | All 36 fail |
| `sfi/CheckerOracle.lean` | The word-level rules compiled to a program | Built by `lake build` |
| `checker/` | Rust checker: `accepts_word(layout, address, word)`. `no_std`, no `unsafe`. The checker allocates nothing; the gate, in the same crate, allocates one table for each sandbox, a byte for each page of its region | `cargo test` passes |
| `checker/tests/model.rs` | Runs 240k instruction words (biased towards the whitelist and the reserved registers) through the checker and through the oracle, under four layouts | Passes, about 1 s |
| `refinement/Checker/` | The Rust checker translated to Lean by Aeneas. Generated and checked in | Type-checks; no axioms added |
| `refinement/CheckerProof/` | Proof that the translated checker never panics and decides as `Sfi.acceptsWord` | Checked by Lean, no `sorry`, same three axioms |
| `checker/src/policy.rs`, `refinement/CheckerProof/Policy.lean` | The two decisions that are made before the host layer acts for a tenant, in the proven crate: what one name of a file is (`one_name`), and where a tenant may connect (`may_connect`). Each is proven to say yes for exactly what is written down in Lean (`IsName`, `MayConnect`), and not to panic. The gate asks them before it hands the host layer a name or an address, and that it does is proven too (`named_asks`, `connect_asks` in `Gate.lean`) | Checked by Lean, no `sorry`, same three axioms (the build fails otherwise); `checker/tests/policy.rs` tries the edges on the compiled code |
| `tools/checker_mutants.py` | Puts one bug at a time into the checker, the layout constructor, `may_install`, `in_code`, the gate with its count of memory, its memory setup, the account with its note of where a tenant's sandboxes lie, the check that two sandboxes lie apart, the two decisions about names and addresses and the gate's asking of them (202 mutants) and expects both the tests and the proof to fail | The 3 added on 2026-12-01 for logical immediates fail both; the other 199 failed both in the last full run, before that change |
| `sfi-arm64/` | The checker on real instruction words (`Sfi.acceptsWord`) against the Arm64 verification engine: its decoder agrees with the engine's on all 63 whitelist entries, for each floating-point, vector and checksum entry every step of the engine on the word leaves memory, `sp` and every general-purpose register but the one the rules know it writes as they were, and the engine executes it (`Vector.lean`), and accepted code stays in its sandbox on the engine's arm64 semantics, over arbitrary runs, with the nucleus replacing code at any time. `Reads.lean` says what accepted code reads: from two states that are the same but for memory outside the tenant's region and the code cache, the same steps lead to two such states again (`steps_alike`, `run_alike`) | Checked by Lean, no `sorry`, axioms `propext`, `Classical.choice` and `Quot.sound` only (the build fails otherwise) |
| `cpu/`, `sfi-arm64/CpuOracle.lean` | The model of the CPU against a CPU: words of every kind on the whitelist, run one by one on the machine with random registers and memory, and compared with what the engine's model says of the same word and state | `cargo test` passes on the Mac it was written on (18600 words agree); CI runs it on arm64 macOS, Linux and Windows |
| `refinement/CheckerProof/Arm64.lean` | The two results joined (`rust_run_safe`): confinement on the engine's arm64 semantics for runs in which the nucleus writes a word into the code cache only after the Rust checker returned `true` for it. `rust_run_alike` is the same for what such runs read | Checked by Lean in one session with both proofs, no `sorry`, same three axioms (the build fails otherwise) |
| `checker/src/gate.rs` | The gate. `setup` is the only way to make one: it reserves the region and the code cache, checks where the host put them, and writes the nucleus's page of machine code (the entry code, the way out, the prologue and the start code, 45 words that are constants of this file) and the entry slot. After that the gate is the only way to write to the code cache (`install`, which asks the checker and never touches the entry slot), to the tenant's region (`read`, `write`, `output`), to give the tenant memory and take it away (`map`, `unmap`), to make memory without an address and give it addresses in the region, more than one if asked (`new_object`, `map_object`), to copy bytes of the container's image, of standard input and of the host's random numbers into the region (`read_image`, `input`, `random`), to ask for the time and to let time pass (`clock`, `wait`), to ask for the size of the terminal and for the signals that were sent to `keep` (`terminal`, `signals`), to make a call on the files of the one directory of the host a tenant may be given (`file`, and `named` for a call that goes by a name: the gate hands the host layer no name that is not one name) or on its sockets (`net`, and `connect`: the gate has the host layer connect only where a tenant may connect), and to choose where sandboxed code starts and goes on (`start`, `resume`). Untrusted code holds a gate and has nothing else | `cargo test` passes |
| `refinement/CheckerProof/Gate.lean` | Proof that whatever is called on the gate, in any order and with any arguments, the invariant of the sandbox proof holds afterwards (`calls_keep`, `start_inv`, `resume_inv`). The host layer behind the gate is an assumption (`HostOk`) | Checked by Lean, no `sorry`, same three axioms (the build fails otherwise) |
| `refinement/CheckerProof/Setup.lean` | Proof of the memory setup (`setup_spec`): a gate from `Gate::setup` has a layout of the rules, and memory is as the run theorems assume. `page_words` proves that the 45 words of the Rust constant are the words the machine-code proofs are about. The setup changes no byte that is not one of the new sandbox. What the host layer's calls do during setup is an assumption (`SetupOk`) | Checked by Lean, no `sorry`, same three axioms (the build fails otherwise) |
| `refinement/CheckerProof/WholeRun.lean` | One theorem about a whole run (`keep_run`), from a gate that `Gate::setup` made to the return to the host: every state of every run is in sandboxed code with the invariant, stopped there, at the handler, back in the host with its registers, or on the nucleus's page on the way to one of these. For a tenant with several sandboxes: while a run is in one of them the others stay set up, also when the handler calls their gates (`handling_keep`); when the run is back in the host every sandbox can be entered, and the next run is good again, whichever sandbox it is in (`again`); and one more sandbox can be set up between two runs (`grow`) | Checked by Lean in one session with all the proofs it joins, no `sorry`, same three axioms (the build fails otherwise) |
| `tools/run_mutants.py` | Weakens one assumption of the whole-run theorem at a time, or lets the model of a run do more, or lets the host layer change the account of memory, or lets a new sandbox lie where another one is (82 mutants), and expects the proof to fail | All 82 fail |
| `translator/` | Rewrites guest arm64 code, a block at a time, into code the checker accepts, and makes the stubs that move the guest's registers, stack pointer and flags to the tenant's own memory and back around each entry into the nucleus. Floating-point and SIMD instructions that the checker accepts it emits as they are; loads and stores of SIMD registers, also `ld1` and `st1` of structures, go through general-purpose registers; the rest it sends to the supervisor. Untrusted; Rust without `unsafe` and without the standard library | `cargo test` passes: for 200k random guest blocks, and for the stubs, the checker accepts every emitted word |
| `supervisor/` | Loads the program (ELF reader, initial stack), finds or translates the block for a guest address, emulates the guest's system calls and the floating-point and SIMD instructions that the checker does not accept, and, for a program that is a kernel of its own, further sandboxes for its applications (`platform.rs`: six calls to get a sandbox, map memory objects into it, and let a thread go on in it until the application makes a system call or faults); it runs the guest's threads one at a time on the sandbox's one host thread, with a clock of its own. Untrusted; Rust without `unsafe` and without the standard library, acts only through the gate | `cargo test` passes (the address space; floating point against the machine's own, 600k cases); also tested through `keep/` |
| `keep/` | Runs a static arm64 Linux program in the sandbox on arm64 macOS, Linux and Windows. What is trusted and not proven is here: the host layer (the host's system calls for memory, output, input, time, files, sockets, the terminal and signals, as the gate asks, and the count of the memory it gave and took for itself; `host.rs`, `heap.rs`, `files.rs`, `net.rs` and `outside.rs`), the share of a processor (`limits.rs`), and outside the sandbox the way in for a second command (`os/unix_control.rs`, `os/windows_control.rs`, `exec.rs`) what starts a container in the background and ends one (`background.rs`), where the volumes lie (`volumes.rs`), where the images that were fetched lie (`images.rs`) and which containers are in which network (`networks.rs`), the handler the entry code calls, the call of the prologue, and the fault handler. Everything that names the system (its C library, its descriptors, its signals) is behind one module, `os/`: `os/unix.rs` for what macOS and Linux do in the same way, `os/macos.rs` and `os/linux.rs` for what each does in its own way, and `os/windows.rs`, which shares none of it. What is the same on every system is outside it: the tables of handles and sockets, which pages a tenant has, the account, the layout of what a call writes. `tools/ci.sh` fails if anything outside `os/` names the system. No machine code is written here any more | `cargo test` passes in the debug and the optimised build: twenty-eight tests with guest programs pass, seventeen more start containers or gVisor's own program (`tests/containers.rs`), four give a container a directory of the host (`tests/directory.rs`), seven try the limits on memory and processor time (`tests/limits.rs`), six run second commands in containers or play a hostile container to `keep exec` (`tests/exec.rs`), five start containers in the background, read what they wrote, end them, and write options as Docker does (`tests/background.rs`), three give containers several directories, single files, volumes and files in memory (`tests/mounts.rs`), three fetch images by their names from a registry on this machine, also one that sends something else, and with fetching programs that leave something else (`tests/images.rs`), two read names of images (in `src/images.rs`), two make the file calls and the socket calls at random, hundreds of thousands of them (`tests/files_random.rs`, `tests/net_random.rs`), two try the file calls on real directories (`tests/files.rs`, and `tests/files_read.rs` for a directory that is only to be read) and one the socket calls on real sockets (`tests/net.rs`), six give a container a network with servers on this machine or with another container (`tests/network.rs`), one connects to a container that takes no connections (`tests/peers.rs`), five run a container at a pseudo-terminal or send `keep` signals (`tests/terminal.rs`), and the gate's setup and `install` are tried on real memory. On arm64 Linux the same 94 tests pass in CI, in the debug build; the two that look for macOS's mark on a file, and for a symbolic link's own permission bits, ask for what Linux does there. On arm64 Windows 90 tests pass in CI, in the debug build, with guest programs, a kernel and images that the Linux job built: the 28 with guest programs, 16 of the 17 with containers and 3 of the 4 with a directory (not the two whose tests make symbolic links of the host's own kind), the two of the file calls on real directories, the three with several directories, single files and volumes, the 5 of the images by name, the 6 with a network, the 2 of the socket calls, the 7 of the limits, the 2 of the gate on real memory, 4 of the second commands and one more at a console, the 5 in the background, the 3 that send `keep` signals, and 3 at a console of Windows (a pseudo-console: a container's terminal, the bytes a console gives a container, the interrupt key). Not there: the file calls at random, and the two tests that play a hostile container to `keep exec` over a socket of Unix |
| `gvisor/` | The container's kernel. A platform package for gVisor (`overlay/pkg/sentry/platform/keep`, about 250 lines of Go) that asks the supervisor for sandboxes with the six calls of `supervisor/src/platform.rs`; the start of a container (`overlay/runsc/cmd/kernel`, about 2200 lines of Go): gVisor's kernel is set up with gVisor's own network stack, the image's files are read where they lie in the image, through a file system of ours (`overlay/pkg/sentry/fsimpl/imagefs`, about 500 lines of Go), with what the container writes in memory above them (gVisor's overlay), `/proc`, `/sys` and `/dev` are mounted, and the container's command is started as its description and its image say (command and entry point, environment, directory, user, name), with a pseudo-terminal of gVisor's kernel as its terminal if `keep` was started at one, and with a second network stack as the container's gateway, which turns every connection of the container into a socket call, and answers the questions for the names of the containers of its network (`peers.go`); one file of ours in gVisor's package for pseudo-terminals (`overlay/pkg/sentry/fsimpl/devpts/keep.go`, about 120 lines), so that the start-up program can hold a terminal's other end, and so that a key that sends a signal sends it when it comes; three patches (`patches/`): a layout for an address space of 4 GiB, the memory file in pieces of 16 MB, and two lines that call the last; and `build.sh`, which puts these into gVisor's source at the commit pinned in `flake.nix` and compiles it. Untrusted, and only ever run inside the sandbox | Containers start from three images of Docker's registry, unchanged (`hello-world`, Alpine, busybox), and from an image of the guest programs, which print in a container what they print alone (`keep/tests/containers.rs`, seventeen tests), and from 87 of Docker's official images in CI on the three systems (`tools/images.py`) |
| `sfi-arm64/SfiArm64/EntryCode.lean` | The instruction words of the nucleus's page: the entry code (10), the way out (13), the prologue (11) and the start code (8), and the word of the entry slot | Proven equal to the Rust constants the setup writes (`page_words`, `slot_word`) |
| `sfi-arm64/SfiArm64/Entry.lean` | The entry code and the start code run on the engine's arm64 semantics: from the entry slot to the call of the handler (`entry_call`), from its return back into the sandbox (`entry_return`), that an entry into the nucleus and back keeps the invariant if the handler does its part (`entry_inv`), and what the start code does to the registers (`start_run`) | Checked by Lean, no `sorry`, same three axioms (the build fails otherwise) |
| `sfi-arm64/SfiArm64/Exit.lean` | The rest of the machine code run on the engine: the prologue saves the host's registers and the start code follows (`enter_run`); the way out loads them and returns to the host (`exit_run`); a handler that returned 0 leads to the way out (`leave_run`). Each also says that the machine stays on the nucleus's page meanwhile | Checked by Lean, same three axioms (the build fails otherwise) |
| `sfi-arm64/SfiArm64/Setup.lean` | The memory setup on the machine's memory (`ready_of_setup`): after the reservations and the three writes, memory has the layout's permissions, an empty code cache with the entry slot, and the page as the proofs above assume it | Checked by Lean, same three axioms (the build fails otherwise) |
| `refinement/CheckerProof/Entry.lean` | Machine code and Rust in one theorem each: an entry into the nucleus and back keeps the invariant (`gate_entry_inv`), and the start code run with the gate's `start` values reaches a state that satisfies it (`gate_start_inv`) | Checked by Lean in one session with both proofs, same three axioms |
| `pull/` | The program that fetches an image from a registry (`pull.go`, about 500 lines of Go with Go's standard library alone). It asks for a token where a registry wants one, takes the image for arm64 Linux out of a list of images for several machines, hashes the manifest, the configuration and every layer, packed and unpacked, as they arrive, and writes one file of the format `docker save` writes, with the layers unpacked. For an image of Docker's registry it asks two registries that keep copies when Docker's does not answer. A registry on this machine is asked without TLS, every other one over TLS or not at all. `build.sh` compiles it and makes an image of it and the certificates of the pinned environment. Untrusted, and only ever run in a container: it has a network and one empty directory | Tested by `keep/tests/images.rs` against a registry on the loopback that the test serves, and in CI against Docker's registry on the three systems |
| `guest/` | Guest programs in arm64 assembly, in C without a C library, in C with musl (`guest/musl/`) and in Go (`guest/go/`), built as static Linux executables by `guest/build.sh` | Built by the tests of `keep/` |
| `tools/sfi_arm64_mutants.py` | Drops or weakens one checker rule, one whitelist entry or one layout assumption at a time, lets the nucleus do more to memory, puts another instruction into the nucleus's machine code, or assumes less of the handler, the stack and the memory setup, or lets states count as alike that differ in more (137 mutants), and expects the proof in `sfi-arm64/` to fail | The 3 added on 2026-12-01 for logical immediates fail; the other 134 failed in the last full run, before that change |
| `abi/abi.json` | Machine-readable contract, generated from `CALLS` and checked in | Drift-checked by a test |
| `contract/` | Rust crate: `CALLS`, table-driven `decode`, `Call`, the `HostAbi` trait, `dispatch` | `cargo test` passes |
| `contract/tests/isolation.rs` | Toy nucleus fuzzed with 200k random raw calls from other tenants; checks `Inv` and the victim's view after each call | Passes |
| `lean/HostAbi.lean` | Abstract model of the nucleus: `alloc`, `release`, `map`, `unmap`; per-core TLBs that the hardware fills and evicts at any time; the context switch; reclaim requests, stopping a tenant and taking its frames back; read-only image frames | Checked by Lean 4.36, no `sorry`, axioms `propext`, `Classical.choice` and `Quot.sound` only |
| `tools/lean_mutants.py` | Removes one check or step from the model at a time (16 mutants) and expects the proofs to fail | All 16 fail |
| `lean/Oracle.lean` | The model compiled to a program: reads operations, runs the model's `step`, prints the whole state after each | Built by `lake build` |
| `nucleus/` | Rust core: state and one operation in, new state and hardware effects out. `no_std`, no allocation, no `unsafe` | `cargo test` passes |
| `nucleus/tests/model.rs` | Runs 100k random operations through the core and through the oracle and compares the whole state after each one. Builds the oracle first, which rechecks the proofs if the model changed | Passes, about 5 s |
| `tools/core_mutants.py` | Puts one bug at a time into the core (15 mutants) and expects the comparison to fail | All 15 fail |
| `flake.nix`, `flake.lock` | Pinned development environment, one for the whole repository: one Lean, one Rust, Charon, Aeneas, and clang and lld for the guest programs | `nix develop` works on `aarch64-darwin` |
| `refinement/Nucleus/` | The Rust core translated to Lean by Aeneas. Generated by `tools/translate_core.sh` and checked in | Type-checks; no axioms added |
| `refinement/Refinement/` | Proofs that the translated core behaves as the model: one file per operation, `Step.lean` for `step`, `Run.lean` for whole runs and noninterference | Checked by Lean, no `sorry`, same three axioms |
| `tools/proof_mutants.py` | Puts the same 15 bugs into the core, translates it again and expects the proofs to fail | All 15 fail, each in the proof of the operation it breaks |

## Commands

All tools come from one pinned environment. Install [Nix](https://nixos.org)
with flakes enabled, then:

```sh
nix develop                             # Lean, Rust, Charon, Aeneas, and the guest toolchain with musl and Go, at pinned versions

cd keep && cargo test                   # build the guest programs and gVisor, run programs and start containers
cd keep && cargo test --release         # the same with the optimised build
gvisor/build.sh                         # the container's kernel, as gvisor/out/kernel
keep/target/release/keep run --kernel gvisor/out/kernel $IMAGE_ALPINE echo hello
cd supervisor && cargo test             # the guest's address space: brk, mmap, munmap, mprotect
tools/no_std_check.sh                   # checker, translator and supervisor build where there is no standard library
guest/build.sh && keep/target/debug/keep guest/out/hello

cd translator && cargo test             # the translator emits only what the checker accepts
cd sfi && lake build                    # check the sandbox proof
cd checker && cargo test                # Rust checker against the Lean rules
tools/checker_mutants.py                # mutation tests for the checker and the gate, about 2.5 hours
tools/images.py                         # eighty-seven official images, each doing what it is for: docs/IMAGES.md
tools/sfi_mutants.py                    # mutation tests for the checker rules, about 1 min

cd sfi-arm64 && lake build              # check the sandbox proof on the engine's arm64 semantics; fetches the engine the first time (about 1 min)
tools/sfi_arm64_mutants.py              # mutation tests for it, about 20 min

cd nucleus && cargo test                # core against the Lean model; rechecks the proofs
cd lean && lake build                   # check the model's proofs, build the oracle
tools/translate_core.sh                 # Rust core to Lean (refinement/Nucleus), with Aeneas
tools/translate_core.sh --check         # fail if the checked-in translation is stale
cd refinement && lake build             # check the proofs about the Rust code: core against the model, checker against the rules, and the joined sandbox theorem (fetches Mathlib the first time)
tools/run_mutants.py                    # mutation tests for the whole-run theorem
tools/lean_mutants.py                   # mutation tests for the model, about 1 min
tools/core_mutants.py                   # mutation tests for the core, about 1.5 min
tools/proof_mutants.py                  # mutation tests for the refinement proof, about 25 min
cd contract && cargo test               # call contract and decoder
cd contract && UPDATE_ABI=1 cargo test  # accept a reviewed contract change
cd cpu && cargo test                    # the whitelist on this machine's CPU, against the model of the CPU

tools/ci.sh proofs                      # every proof in Lean, and that the translation of the Rust code is current
tools/ci.sh tests                       # every crate's tests, the programs and the containers
```

GitHub runs the last two on every push and every pull request
(`.github/workflows/ci.yml`), on an Apple Silicon Mac, in the same pinned
environment, and `keep`'s own tests on arm64 Linux as well
(`tools/ci.sh keep`), in that environment without Lean, and on arm64
Windows, with the runner's Rust and with guest programs, a kernel and
images that the Linux job built. On all three it starts the images that
many people run (`tools/ci.sh images`, the optimised build, the runner's
Rust). `proofs` fails if a proof does not check, if a main theorem
comes to rest on another axiom, if a `sorry` is anywhere, or if the
checked-in Lean translation of the Rust code is not the current one.
Mathlib comes built from its own cache and is not checked again;
everything else is built from source. The mutation suites are not run
there: they take hours.

## The sandbox result

```lean
theorem step_safe (L : Layout) (cpu : Cpu) {s : State} (h : Inv L s) :
    Safe L (step L cpu s)

theorem run_safe (L : Layout) (cpu : Cpu) {s : State} (h : Inv L s) (es : List Event) :
    (∀ a ∈ (run L cpu s es).accesses, inRegion L a) ∧
    (∀ s', (run L cpu s es).final = some s' → Inv L s' ∧ s'.reg SP = s.reg SP)
```

`Inv` says: the reserved registers hold valid values (the two base
registers, two data-address registers of which one is the guest's stack
pointer, two code-address registers), the program counter is in the code
cache, and the checker accepts every instruction in the code cache where it
stands.

`Safe` says what one step may do: run and keep `Inv`, with every load and
store inside the tenant's region; or fault on the guard zone; or enter the
nucleus (`svc`, `dc cvau`, `ic ivau`, `isb`) with `Inv` still holding. In
no case does it change `x18` or `sp`, which belong to the host.

`run_safe` extends this to arbitrary runs. Between any two steps of the
tenant, the nucleus may be asked to install any instruction anywhere in the
code cache, which it does only if the checker accepts it, and the host may
overwrite `x18`. Whatever happens, every address the tenant loads or stores
is inside its region, and unless the tenant faulted the final state
satisfies `Inv` and `sp` is where it was.

The machine itself does not protect anything: a load or store outside
region and guard zone is carried out. Only the checker stands in the way.

The Rust checker is tied to these rules by

```lean
theorem accepts_word_spec {l : checker.Layout} {L : Sfi.Layout} (hl : LayoutRel l L)
    (a : U64) (w : U32) :
    checker.accepts_word l a w ⦃ b => b = Sfi.acceptsWord L a.val w.bv ⦄
```

For every address and every 32-bit word, the Rust function does not panic
and returns what the rules say. `LayoutRel` says the Rust layout has the
same three numbers as the rules' layout and that the code cache does not
wrap around the end of the address space. `Sfi.acceptsWord` decodes the word
with a whitelist of 62 arm64 encodings (`sfi/Sfi/Word.lean`) and applies the
rules to the result.

Two more Rust functions are proven with it (`refinement/CheckerProof/Layout.lean`):

- `layout(base, guard, code_base)` gives a layout only if the proofs apply
  to it (`layout_spec`): a guard zone of at least 8 bytes; region, guard
  zone and code cache below 2^47, so nothing wraps around and no host
  ignores the top byte of an address; a code cache at a multiple of 4 and
  not at address 0; and a code cache that does not overlap the region or
  its guard zone.
- `may_install(l, a, w)` is the one question the nucleus asks before it
  writes to the code cache. It says yes exactly when `a` is an address of
  the code cache and the rules accept `w` there (`may_install_spec`).

## The sandbox result on real arm64 semantics

`sfi-arm64/` replaces the toy machine by the trusted arm64 model of the
Arm64 verification engine (`arm64-semantics/Arm64/Trusted/ISA`): `decode`
on 32-bit words, the instruction semantics, memory with per-byte
permissions, and `Step`, which fetches the instruction from memory at the
pc. The checker is `Sfi.acceptsWord` from `sfi/Sfi/Word.lean`, unchanged.

```lean
theorem decode_agree {w : Word} {i : Sfi.Instr} (h : Sfi.decode w = some i) :
    ∃ j, Arm64.decode w = some j ∧ Rep i j

theorem step_exec_safe {L : Layout} (hL : Fits L) {prog : Program} {s s' : State}
    (h : Inv prog L s) (hx : prog.externAt? s.pc = none) (hs : Step prog s s') :
    Inv prog L s' ∧ Confined L s s'

theorem steps_safe {L : Layout} (hL : Fits L) {prog : Program} (hn : NoHooks L prog)
    {s s' : State} (h : Inv prog L s) (hs : Steps prog s s') : Inv prog L s' ∧ Confined L s s'

theorem run_safe {L : Layout} (hL : Fits L) {prog : Program} (hn : NoHooks L prog)
    {s s' : State} (h : Inv prog L s) (hr : Run prog L s s') : Inv prog L s' ∧ Frame L s s'

theorem run_inv {L : Layout} (hL : Fits L) {prog : Program} (hk : HooksKeep L prog)
    {s s' : State} (h : Inv prog L s) (hr : Run prog L s s') : Inv prog L s'
```

`decode_agree`: whenever the checker's decoder reads a word as a rule
instruction, the engine's decoder reads the same word as an engine
instruction that the rule instruction stands for (`Rep`). There is one
lemma per whitelist entry (for example `decode_addUxtw`, `decode_ldrImm`,
`decode_cbz`).

Until 2026-12-01 the theorem had one exception: a logical instruction with
an immediate whose bit mask the engine does not know, which the checker
read and the engine did not. The assumption was that a CPU does not
execute such a word. That was wrong for some of them, and running the
whitelist on a CPU showed it ([The model against a CPU](#the-model-against-a-cpu)):
where the rotation of the mask is beyond its element, a CPU ignores the
bits that are too many and executes the word, and the engine refuses it.
Such a word does what any logical instruction does, so the rules covered
it; but the model said that the machine stops, and the machine went on.
These words are off the whitelist now (`maskOk`), with those whose element
is all ones, which no CPU has. No assembler writes either kind, and the
translator takes the surplus bits of a rotation off.

`Inv prog L s` is `Sfi.Inv` on the engine's state:

- `x28` and `x27` hold the two bases, `x26` and `x25` addresses in the
  tenant's region, `x24` and `x30` addresses of instructions in the code
  cache, and the pc is in the code cache.
- Every aligned word of the code cache is one the checker accepts at its
  address, or zero (`CodeOk`). Zero is what memory holds that was never
  written; the engine does not decode it and halts. The entry points of
  the nucleus (the hooked addresses of `prog`) are exempt: there the
  nucleus runs, whatever the word is.
- Memory has the layout's permissions (`MemOk`): the guard zone without
  permissions, the code cache readable and executable and not writable.
  Nothing is asked of the tenant's region: it may be mapped or not, and an
  access to memory that is not mapped faults. Nothing is assumed about any
  other address; it stands for the nucleus's own memory.

This is the shape of the running system in `keep/`: a region of which only
the used pages are mapped, a code cache that is zero where nothing was
installed, and an entry slot at its start.

`Confined L s s'` says what a step leaves alone: every byte outside the
tenant's region, with its permission bits; every permission; `x18`; `sp`.
A step may end the run: a load or store that touches the guard zone sets
the status to a permission fault. `Inv` does not mention the status, so it
holds in that state too.

`Fits L` lists what the rules leave open because they count in natural
numbers and the machine counts modulo 2^64: `base + 2^32 + guard ≤ 2^64`,
`codeBase + 2^34 ≤ 2^64`, and `0 < codeBase`. The last is needed because
`Sfi.target` gives 0 for a branch to before address 0, where the machine
wraps around. `Fits` also says that the code cache does not overlap the
region or its guard zone.

`run_safe` is about runs of the whole system (`Run`). Between any two
steps of the tenant:

- the nucleus may change any bytes of the code cache, as long as every word
  is accepted or zero afterwards (`installWord_run` shows that writing one
  accepted word is such a change);
- the nucleus may change the tenant's region in any way: give it memory,
  take memory away, write to it. Nothing outside the region changes;
- the host may overwrite `x18`.

`Frame` says what such a run leaves alone: every byte outside the tenant's
region and the code cache, every permission outside the tenant's region,
and `sp`.

`steps_alike` and `run_alike` (`Reads.lean`) say what accepted code reads.
The engine's machine keeps no list of the addresses a step reads, so it
is said with two states. `Alike L s t`: `t` is `s` with other memory, and
the two memories hold the same, contents and permissions, in the tenant's
region and in the code cache. Everywhere else they may differ in any way:
that is the nucleus's own memory, and the memory of other tenants.

- `step_alike`: from two states that are alike and satisfy `Inv`, a step
  of the engine from the one is matched by a step from the other, and the
  two states after it are alike. `steps_alike` is the same over any number
  of steps.
- `run_alike` is the same over runs of the whole system: where the nucleus
  puts code into the code cache or changes the region in the one run, the
  matching run is the one in which it puts the same bytes there, and where
  the host overwrites `x18`, it does so with the same value.
  `rust_run_alike` (`refinement/CheckerProof/Arm64.lean`) is the same with
  the Rust checker deciding what gets into the code cache.

So no register, no flag, no byte of the region and no decision of
accepted code depends on a byte outside the tenant's region and the code
cache. How it is proven: every instruction on the whitelist but the loads
and the stores does the same whatever memory holds (`Quiet`: one theorem
for each of the 29 kinds of floating-point, vector and checksum
instruction in `Vector.lean`, and `rep_quiet` for the rest). A load reads
through a checked addressing mode: if the machine lets it through, its
bytes are bytes of the region (`load_in_region`), which the two memories
share; if not, it faults in both. A store writes the same bytes into
both.

This is about accepted code while it runs. It says nothing of what the
nucleus reads for a tenant when sandboxed code enters it (the gate hands
out bytes of the tenant's region and of what the host layer gives it:
the image, standard input, files, sockets, the time), and nothing of
time: how long a step takes is not in the model.

Entering the nucleus is left out of `steps_safe` and `run_safe`: accepted
code has no `svc`, and `NoHooks` says that no address in the code cache is
one of the engine's hooked entry points. `run_inv` allows them, each
assumed to keep `Inv` (`HooksKeep`): then `Inv` holds after every run of
tenant steps, entries into the nucleus, installs and host writes to `x18`.
In such a run a step of the tenant is confined by `step_exec_safe`, and
`move_frame` says the same for every move that is not an entry. So whatever
changes outside the tenant's region and the code cache, the nucleus changed.

The theorems are not empty: `step_exists` shows that from a running state
with `Inv` and an accepted word at the pc the engine fetches and executes
an instruction, and `exState_inv` gives a state that satisfies `Inv` for a
layout that fits.

Mutation tests: the 10 mutants of the whitelist fail in `decode_agree`,
whose proof names each pattern, so that failure alone does not show the
mutated pattern is wrong. For three of them (`mov` with a shifted source,
SIMD loads and stores, any extension in `[xn, wm, uxtw]`) the proof was
adapted to the mutated pattern by hand; it then fails in the lemma for that
entry, at the goal the mutant makes false.

The four mutants about what accepted code reads: one lets the guard zone
be readable and fails in `load_in_region`. Three let states count as alike
that differ in more (the code cache, the region, the registers). They fail
at lemmas that only restate the definition (`alike_setMem`, `Alike.symm`),
before the theorem is reached, so that failure alone shows less than the
others do. That `step_alike` needs each part is plain from its proof: the
fetch uses the code cache, a load the region, and the instruction's
meaning the registers.

## The model against a CPU

The proofs on arm64 are about the engine's model of the CPU. That a CPU
does what the model says is the largest assumption that no proof here
touches, and `cpu/` tries it on the machine it runs on.

- It makes instruction words of every kind the checker's decoder reads.
  The kinds are not listed in the test: it reads every `w & MASK == VALUE`
  from the checker's source, so a new entry of the whitelist is tried
  without a change.
- It runs each word by itself: a piece of machine code loads every
  register from a block of memory, runs the word, and stores every
  register back. Registers, flags and vector registers are chosen at
  random, with the values at which arithmetic and floating point turn
  among them. A load or a store gets a base that points into 64 KiB of
  known bytes; a branch has places to land before and behind it, so that
  it shows where it went. `x18` is never written: the system may own it.
- `cpu_oracle` (`sfi-arm64/CpuOracle.lean`) is the model as a program. It
  runs the engine's `decode` and `execInst` on the same word and state,
  and compares everything: `x0` to `x30`, `sp`, the flags, FPSR, `v0` to
  `v31`, where execution went on, and the memory.

CI runs it on three CPUs, on arm64 macOS, Linux and Windows, 300 words of
each of the 62 patterns on each. A word that a CPU refuses and the model
executes is an instruction that CPU does not have; it is counted and
reported, and is no difference, since a refused word is a fault and the
theorems have that.

What it found the first time it ran (2026-12-01): 55 of 9300 words
differed, all logical instructions with an immediate whose rotation is
beyond its element. See `decode_agree` above for what was done. On the
Mac it was written on, all 18600 words agree since.

What it does not show: anything about words it did not try, and about
values it did not choose. FPCR is 0 throughout, which is the only value
the model knows. The words run in a frame that is not the sandbox, so it
is the instructions that are tried, and not the sandbox.

## The first run

`keep [--env NAME=VALUE]... PROGRAM [ARGUMENT]...` runs a static arm64
Linux executable on macOS on Apple Silicon, on arm64 Linux or on arm64
Windows, as an ordinary process: no VM, no special rights. The program is told that pages
are 64 KiB: `keep` maps memory in pieces of 16 KiB, the page size of
macOS, which is no page size a Linux program knows, and 64 KiB is a
multiple of it that Linux programs know. On Linux `keep` maps in the same
pieces, so the host's pages have to be 4 KiB or 16 KiB.

1. **Memory.** The gate's `setup` asks the host layer for a region of 4 GiB
   with a guard zone behind it, and for a code cache of 16 GiB with one
   page before it. It checks where the host put them, writes the nucleus's
   45 instructions onto that page, and writes the entry slot. The region is
   never executable. The code memory is executable, and writable only by a
   thread that has switched itself to writing (`MAP_JIT`), which no
   accepted instruction can do. While the program runs it gets more memory
   through the gate's `map`, and gives it back through `unmap`. Both refuse
   every range that is not in the region. Where in the region the memory
   goes is the untrusted supervisor's business.
   Memory can also be without an address at first (`new_object`), and get
   one or more through `map_object`, which keeps to the region in the same
   way. Then the same bytes are at several places, read-only at some if
   asked. This is what Linux's `memfd_create` with a shared `mmap` needs,
   and what a kernel in the sandbox needs to share memory with the
   programs it runs.
2. **Loading.** The untrusted supervisor reads the program's file and puts
   its segments and a Linux start stack into the region, through the gate.
   The program's code is data there; it never runs.
3. **Translating.** When execution reaches a guest address for the first
   time, the translator rewrites the block of code that starts there. The
   guest's `x0` to `x15`, `x19` to `x23` and `x29` stay in the same host
   registers. Its stack pointer lives in `x25` as an address in the region.
   Its `x16` to `x18`, `x24` to `x28` and `x30` live in memory inside the
   region. Every memory access goes through `add x26, x28, wN, uxtw`.
4. **Checking.** Each word the translator returns goes through the gate's
   `install`, which asks `may_install` and writes the word only on a yes.
   A translator that emits anything else stops the program (`translator
   bug: the checker refused ...`).
5. **Entering the sandbox.** The host calls the prologue on the nucleus's
   page as an ordinary function, with the five values of the gate's `start`
   as arguments. The prologue saves the host's registers on the stack. The
   start code puts the arguments into the registers the sandbox relies on
   and jumps to the first block.
6. **Entering the nucleus.** The first word of the code cache is the entry
   slot: one `b` to the entry code at the start of the nucleus's page,
   where no accepted branch leads. Before a block jumps there, translated
   code saves the guest's registers into the tenant's own region. The entry
   code is 10 instructions: it keeps the flags, calls the handler on the
   nucleus's stack, where `sp` has pointed all along, and jumps to the
   address the handler returns. The handler's address is a word on the same
   page, which nothing can write. The handler lets the untrusted supervisor
   serve the system call and find the next block, and returns only an
   address that the gate's `resume` gave, or 0. The registers the sandbox
   relies on survive because the host's calling convention makes the
   handler keep them.
7. **Leaving the sandbox.** When the handler returns 0, the entry code
   branches to the way out, also on the nucleus's page: it loads the host's
   registers from the stack and returns from the host's call of the
   prologue.
8. **Faults.** The fault handler runs on the nucleus's stack, because
   sandboxed code never moves `sp`. For a fault with the program counter in
   the code cache it sends the thread on, with its registers as they were,
   to one of two places. One is a stub of translated code, at an address
   the gate's `resume` gave: the stub saves the guest's registers like any
   block that enters the nucleus, and the supervisor then tells the guest,
   as the signal Linux would send. The other is the way out, which ends
   the program: for a fault in the stub itself, or when the guest has no
   handler.

What the guest programs in `guest/` show:

| Program | What happens |
|---|---|
| `hello` | Prints its greeting one byte at a time: a loop, a call, the stack, 15 system calls |
| `chello` | C, compiled with `-O1`: prints a greeting and `fib(20)` in decimal. Recursion, the stack with pairs of registers and write-back, a division by a constant, 32-bit arithmetic |
| `mhello` | C with musl: `printf` with a number and a string. musl's start-up code, its thread pointer, buffered output, `writev` |
| `mtest` | C with musl: formatting, `qsort`, string and memory functions, parsing numbers, hashing, signed and unsigned division. Each line of output is compared with a value computed outside the sandbox |
| `malloc` | C with musl: 10,000 small blocks, a block that grows to 1 MiB with `realloc`, 64 MiB from `calloc` twice, and a request for 5 GiB, which is refused. `brk`, `mmap` and `munmap` |
| `regs` | Checks the registers kept in memory, the stack pointer and the flags, each across a trip through the nucleus |
| `fault` | Stores through the pointer `0xfffffffffffff000`. Only the low 32 bits count, so the store lands in its own region and faults there |
| `guard` | Loads past the end of the region with the largest offset an instruction can carry, hits the guard zone and faults |
| `wild`, `odd` | Jump to an address without memory, and into the middle of an instruction. Both stop the program |
| `gohello` | Go: `println`. The Go runtime starts: its heap, its signal handlers, two more threads, floating point and SIMD in its start-up code |
| `gotest` | Go: eight goroutines over a channel, four on one mutex, fifty rounds of garbage for the collector, a map, sorting, formatted floating point, a fused multiply-add, a timer. The output is what the program prints natively, and two runs make the same system calls in the same order |
| `signal` | C with musl: a handler runs and returns with the registers as they were; a blocked signal arrives when it is unblocked, on the alternate stack; an ignored one does nothing; one without a handler ends the program |
| `gopreempt` | Go: a goroutine spins without calling a function, and the runtime takes the processor back from it with a signal |
| `segv` | C with musl: a load faults, and the handler is told the address and jumps out; another handler changes the interrupted registers and returns; a fault without a handler ends the program |
| `restart` | C with musl: 47 instructions each reach into a missing page. The handler finds the registers as they were before the instruction, maps the page and returns, and the instruction runs again: loads and stores of every form, pairs whose second half faults, vectors, and a call to where no code is |
| `shared` | C with musl: memory without an address (`memfd_create`) mapped at three places. A store at one shows at the others; a store to a read-only place faults, the handler makes the place writable, and the store runs again; plain memory put over a place is the program's own |
| `kernel` | C with musl: a small kernel that runs an application in a second sandbox. It prints what the application writes, maps pages when the application reaches for them (to read, to write, to run), and gets its thread back when it asks, also from another thread. The application cannot reach the kernel's memory. A second application has the first one's data to read only, and a sandbox that was given back is empty when it is handed out again |
| `gonil` | Go: a nil pointer becomes a panic, and the program recovers from it, twice |
| `goargs` | Go: prints its arguments and a variable of its environment |
| `goatomic` | Go: eight goroutines add to one counter and swap another, 160,000 times in all. No update is lost |
| `fresh` | C with musl: memory the program says it does not need any more (`madvise` with `MADV_DONTNEED`) reads as zeros afterwards, from `mmap` and from `brk`, and what is beside it stays |
| `eats` | C with musl: takes as many MiB of memory as it is told and writes to every page, for the tests of a limit on memory |
| `fills` | C with musl: writes into a pipe that nobody reads, which is memory the supervisor keeps for the program in `keep`'s own process, for the test that a limit on memory holds for that too |
| `mapped` | C with musl: a file mapped into memory, for the tests with a directory of the host. What is written through the mapping is read from the file, what is written to the file is in the mapping, and a second process with a mapping of its own sees the same memory |
| `unsupported` | Reads a system register that only an operating system may read. The translator does not know the instruction; the checker would refuse it anyway |

How far the proof reaches into this program. `keep_run`
(`refinement/CheckerProof/WholeRun.lean`) is one theorem about a whole run.
It starts from a gate that the Rust `Gate::setup` returned. Untrusted code
calls the gate as it likes. The host calls the prologue with the values of
the gate's `start`. From there a run is any sequence of these moves:

- the machine executes an instruction, on the nucleus's page or in the code
  cache;
- the handler runs: untrusted code calls the gates of the tenant's
  sandboxes as it likes, and the handler returns an address that the gate's
  `resume` gave, or 0;
- a thread that stopped in sandboxed code continues at the way out, or in
  sandboxed code at an address that the gate's `resume` gave;
- the host overwrites `x18` while sandboxed code runs;
- bytes of the tenant's region change while sandboxed code runs (memory
  that is at more than one place).

The theorem says that every state of every such run is one of:

- sandboxed code running, with the invariant of the sandbox theorem. Each
  of its instructions then changes no byte and no permission outside the
  tenant's region (`Good.confined`);
- sandboxed code stopped, by a fault or by a word that is no instruction;
- the machine at the call of the handler;
- the machine back in the host, at the return address of the host's call,
  with `sp` and the registers the calling convention wants kept as they
  were (`Good.returned`, `done_host`);
- the machine on the nucleus's page, on its way to one of the four by
  machine steps alone.

A tenant can have several sandboxes: a kernel in the first one runs its
applications in the others. Sandboxed code gets from one to another only
through the host: out by the way out, in by the prologue. So the life of
such a tenant is one run after another, each in one sandbox, and the
theorem above holds for each of them:

- while a run is in one sandbox, the others stay set up, also when the
  handler calls their gates (`handling_keep`);
- when the run is back in the host, every sandbox of the tenant can be
  entered, and a run from the prologue of any of them is good again
  (`Good.done_setup`, `again`);
- nothing outside the tenant changes (`Good.kept`): whenever the machine
  is in sandboxed code, at the handler or back in the host, every byte
  that is no byte of a sandbox of the tenant and not one of the 176 bytes
  of the nucleus's stack is as it was at the call of the prologue;
- the host sets up one more sandbox between two runs with the same proven
  `setup`. It changes no byte of a sandbox that lies apart from the new
  one (`grow`), and the proven `apart` decides whether one does
  (`apart_spec`). `setup` asks it itself, for every sandbox that the
  tenant's account has noted, and gives no gate for a sandbox that shares
  a byte with one of them (`grow_apart`).

The table says what the theorem rests on.

| What the run needs | Supplied by | Status |
|---|---|---|
| The checker decides as the rules; the layout is one the proofs apply to | `checker/` | Proven, of the Rust code |
| Accepted words are confined when they run | The rules, on the engine's model of arm64 | Proven |
| The region, its guard zone, the code cache, the nucleus's page and the entry slot are where and what the invariant asks | The gate's `setup` | Proven, of the Rust code (`setup_spec`) |
| The nucleus's own 45 instructions do what the run needs: save the host's registers and start the sandbox, call the handler and go on where it says, load the host's registers and return | Constants of `checker/src/gate.rs`, written by `setup` | Proven, of the words the setup writes, on the engine's model (`enter_run`, `entry_call`, `entry_return`, `leave_run`, `exit_run`, `page_words`) |
| Words enter the code cache only through `may_install`, and the entry slot stays | The gate's `install` | Proven, of the Rust code |
| Whatever untrusted code does in the nucleus keeps the code cache, the permissions outside the tenant's region and the nucleus's memory as the invariant asks | The gate | Proven, of the Rust code (`calls_keep`) |
| Memory is given to the tenant and taken away only in the tenant's region, also memory that is at more than one place | The gate's `map`, `unmap` and `map_object` | Proven, of the Rust code (`map_spec`, `unmap_spec`, `map_object_spec`) |
| Two sandboxes of a tenant share no byte: region, guard zone, nucleus's page and code cache of the one and of the other | `apart`, which the gate's `setup` asks for the new sandbox and every sandbox that the tenant's account has noted (`checker/src/account.rs`), before it gives a gate | Proven, of the Rust code: `apart` decides it (`apart_spec`); `setup` gives a gate only for a sandbox that lies apart from all that are noted, and notes it (`setup_spec`, `place_spec`, `grow_apart`); what is noted lies apart, each from each other, and no call of a gate changes what is noted (`PlacesApart`, `calls_account`). Nothing in `keep/` asks any more. Assumed, as for the count of memory: that the host layer hands every gate of a tenant the same account (`AccountKept`) |
| The sandbox starts with the right registers and goes on only at an address of the code cache | The gate's `start` and `resume` | Proven, of the Rust code |
| Only a thread whose pc is in the code cache is taken out of the sandbox after a fault | `in_code` | Proven, of the Rust code (`in_code_spec`) |
| Standard input and the host's random bytes reach a tenant as copies in its region; the time and waiting touch no memory | The gate's `input`, `random`, `clock` and `wait` | Proven, of the Rust code (`input_spec`, `random_spec`, `wait_spec`, `calls_keep`); that the host layer does only that is assumed |
| Asking for the terminal's size and for the signals that were sent to `keep` touches no memory | The gate's `terminal` and `signals` | Proven, of the Rust code (`terminal_spec`, `signals_spec`, `calls_keep`); that the host layer does only that is assumed |
| A call on a tenant's sockets reads and writes memory of its region only, and connecting touches no memory | The gate's `net` and `connect` | Proven, of the Rust code (`net_spec`, `connect_spec`, `calls_keep`) |
| Where a tenant may connect is decided as it is said: not at all without a network, never to this machine's own loopback unless that was allowed, never to an address that begins with 0, and never to an address for many machines | `may_connect` in `checker/src/policy.rs` | Proven, of the Rust code, in both directions (`may_connect_spec`): it says yes for these addresses and for no others, and does not panic |
| The host layer is asked to connect only to an address a tenant may connect to, by what the host layer itself says of the network and the loopback | The gate's `connect`, the only way to the host layer's `connect`. The address is a value and no memory, so what is asked about is what is connected to | Proven, of the Rust code, with nothing assumed of the host layer (`connect_asks`); and `connect_spec` is proven against a host layer that is assumed to connect only for such addresses (`HostOk.connect`), so a gate that did not ask would not pass |
| The host layer connects to the address the gate gave it and nowhere else (for a tenant in a network of containers, an address of that network is the container with that number there, see the next row), says of the network and the loopback what the user said, connects to nothing in its other calls, and a tenant takes connections only on ports that `keep` opened for it before it started | `keep/src/net.rs`, about 350 lines, the socket calls of `keep/src/os/` (`unix.rs`, with `macos.rs` or `linux.rs`), and the system's sockets | Assumed, tested through the gate (`keep/tests/net.rs`, `keep/tests/net_random.rs`, `keep/tests/network.rs`). The connections are `keep`'s own: a container reaches what the user who started `keep` reaches, apart from the loopback |
| A tenant in a network of containers reaches the sockets of that network's members and no other container's, as a member of that network: for an address of the network the host layer connects to the socket of the container whose file in the network's directory has the address's last byte as its name, writes there what the connection is for (a port, and the network's name) before the tenant writes anything, and never waits for the other container. The network's directory is written by `keep` alone, under a lock, before a container starts: a container's file is there while it runs under the name whose socket it holds | `keep/src/networks.rs`, about 200 lines, `connect` in `keep/src/net.rs`, and `with_networks` and `connect_at_once` in `keep/src/os/unix_control.rs` and `windows_control.rs` | Assumed, tested (`keep/tests/network.rs` with containers of the same network, of another and of none; `keep/tests/peers.rs` against a member that takes no connections). The gate did not change, and its proof says what it said: an address of the network is an address the tenant may connect to, and what the host layer does with it is this row. Whether a container takes such a connection is its own kernel's to say, in the sandbox, as with a second command: a container's kernel that takes connections from another network gives away only its own container. On Windows it is assumed, and not tried, that a connection to a socket with no room is refused at once |
| At a terminal, the host does nothing with the keys and the output but pass them on, and gives the terminal its settings back when `keep` ends; a second signal that asks `keep` to end does end it | `keep/src/outside.rs`, about 200 lines, the terminal and signal calls of `keep/src/os/unix.rs`, and the system's terminal | Assumed, tested (`keep/tests/terminal.rs`). What a terminal does with lines and keys is done by the container's kernel, inside the sandbox |
| The gate gives a tenant no memory beyond its limit, whatever is called on it: every page is counted where it is mapped (the tenant's own pages, memory objects up to their highest page that was asked for, code memory up to the last page written), on one account for all of the tenant's sandboxes; what is taken and given back is the change in what is mapped; and the calls that map nothing leave the count alone | The gate's `map`, `unmap`, `map_object`, `install` and `setup`, and the account (`checker/src/account.rs`, `checker/src/gate.rs`) | Proven, of the Rust code (`take_spec`, `give_spec`, `reach_spec`, `held_spec`, `note_spec`, `map_spec`, `unmap_spec`, `map_object_spec`, `install_spec`, `setup_spec`, `calls_account`), given that the host layer keeps the account (`AccountKept`, which the example host meets). Each theorem is about one call on one gate; that the counts of several sandboxes add up to the account is one step from them and is not written down in Lean. Tested on the compiled code (`checker/tests/account.rs`) |
| The host layer keeps one account for the process, hands the same one to the gate at every call, changes nothing in it but what `keep` holds for the tenant itself, and ends the container when the gate says the limit would be passed; every byte `keep` takes from the system for itself counts against the same limit | `keep/src/host.rs`, about 70 lines for the account and for ending the container, and `keep/src/heap.rs`, about 60 lines around the system's allocator | Assumed, tested (`keep/tests/limits.rs`). Also assumed: that a mapping the host refuses leaves no memory behind, and that a page costs the host nothing before the gate maps it. Not counted: what macOS keeps for the process on its own |
| A tenant has no more of a processor than its share, however long it stays away from the nucleus | `keep/src/limits.rs`, about 90 lines: an account kept in the handler of a timer that runs on the processor time the process uses, and macOS's clocks | Assumed, tested (`keep/tests/limits.rs`) |
| Commands for a running container come from the user who started it and from nobody else, a tenant gets no connection but those that come in on the socket `keep` made for it, and no two containers that run have one name | `keep/src/os/unix_control.rs`, about 230 lines: a socket in a directory that is the user's alone, opened once and checked as it is open, and a lock that `keep` holds for as long as it lives; `net.rs` gives the tenant the connections that come in there, as it does for a published port | Assumed, tested (`keep/tests/exec.rs`). The gate did not change: a second command is bytes on a connection, and the container's kernel makes a process of them, inside the sandbox |
| A container that is to be ended is ended, whatever it does: `keep stop`, `keep kill` and `keep rm --force` end the `keep` process that the system names for the container's socket (on Windows, the one that `keep` wrote into a file the system takes away with it), only while the container's lock is held, and no other process. A container in the background is the `keep run` it was asked for, and what it writes is in a file only the user reads | `keep/src/background.rs`, about 200 lines, with `end` and the log's file in `keep/src/os/unix_control.rs` and `windows_control.rs`, and `background` in `keep/src/os/`: outside the sandbox with the user's rights, in a `keep` that has no container | Assumed, tested (`keep/tests/background.rs`), also against a kernel that hears the request and does nothing. The request to end by itself is a message to the container's kernel like a second command, and no more trusted |
| Fetching an image changes nothing of this machine but the one file that is the image of that name. The program that fetches is started as any container is, with a network and one new, empty directory; when it is over, what it left there under the agreed name is taken only if it is a file, and no link, and becomes the file of the image's name, which is one step of a path made of the name's bytes | `keep/src/images.rs`, about 240 lines without its tests, and `images` in `keep/src/os/unix_control.rs` and `windows_control.rs`: outside the sandbox with the user's rights, in a `keep` that has no container | Assumed, tested (`keep/tests/images.rs`), also against fetching programs that leave a link to a file of this machine, a directory, or nothing. Not trusted: `pull/pull.go`, TLS and the unpacking with it. That the file is the image its name names is the fetching program's to say, which checks every digest but is untrusted, and the registry's: nothing outside the sandbox reads an image, and a container from whatever file it is, is in the sandbox. Not limited: the disk a fetch fills |
| `keep exec` takes what the container's kernel sends as bytes for its standard output and error and as a status, and as nothing else | `keep/src/exec.rs`, about 230 lines, outside the sandbox with the user's rights | Assumed, tested (`keep/tests/exec.rs`). A message is at most 1 MiB, and what is no message ends `keep exec`. What the bytes do to the terminal they are written to is the terminal's affair, as with any program's output |
| A call on the files of a tenant's directory reads and writes memory of its region only | The gate's `file` and `named` | Proven, of the Rust code (`file_spec`, `named_spec`, `calls_keep`) |
| What counts as one name of a file is decided as it is said: 1 to 255 bytes, no `/` and no zero byte among them, and none of `.`, `..` and `..namedfork`, the last in small or capital letters | `one_name` in `checker/src/policy.rs` | Proven, of the Rust code, in both directions (`one_name_spec`): it says yes for these names and for no others, and does not panic |
| The host layer gets a name of a file only if it is one name, and a second name only if it is one name too | The gate's `named`, the only way to the host layer's `named`. A name is a value and no memory, so what is asked about is what is used | Proven, of the Rust code, with nothing assumed of the host layer (`named_asks`); and `named_spec` is proven against a host layer that is assumed to work only for such names (`HostOk.named`), so a gate that did not ask would not pass |
| A call on a tenant's files reaches only what is in the directories that `keep` opened for the tenant, and the single files it opened for it, and changes nothing in one that was given to read only: it takes a handle and at most two names, uses as a name only what the gate gave it as one, never takes a path, and follows no symbolic link, to open, to look, to rename, or to change permission bits or times. A link is read and made as the text it is. A file that is given by itself is one more handle that the host opened before the tenant started, to read only if it was given so; the path to it is the user's own word, and the host follows it as the system does | `keep/src/files.rs`, about 500 lines, the file calls of `keep/src/os/unix.rs`, and macOS's or Linux's `openat`, `fstatat`, `renameat`, `readlinkat`, `symlinkat`, `fchmodat` and `utimensat`, none of which follows a link as they are called | Assumed, tested through the gate (`keep/tests/files.rs`, `keep/tests/files_read.rs`, `keep/tests/files_random.rs`). That macOS does with one name what one expects of one name is assumed too. A tenant puts into its directory what it likes, links that point out of it too: a program of the host that follows links there, or runs files from there, does what the tenant wrote |
| Of the host's files a tenant gets the bytes of one, its image, as copies in its region | The gate's `read_image`, and the host layer, which opens the image before the tenant starts | Proven, of the Rust code, that the copy goes into the region only (`read_image_spec`); that the host layer reads that file and no other is assumed |
| The host layer does what the gate asks: reserved region memory cannot be accessed; reserved code memory is zero, executable, and written only through the gate, and the CPU runs a word written there no later than the next time sandboxed code runs (`code_written` flushes the instruction cache in batches; until then it may run the word that was there before, which the gate wrote too, or zero); mapping changes the region only; making a memory object changes no memory that has an address; and a memory object is mapped nowhere but where the gate said | `keep/src/host.rs`, about 580 lines, and the memory calls of `keep/src/os/` (about 1600 lines in all, with all of the host layer's calls of the system: `unix.rs` for both systems, `macos.rs`, `linux.rs`; `windows.rs`, about 2000 lines, is Windows's own). On Linux two things are the host layer's that macOS does by itself: it asks for addresses below the one under which the gate takes a layout, and code memory is at two ranges of addresses that show the same bytes, one that runs and cannot be written and one that is written and cannot run. On Windows every 16 KiB of a region is by itself a placeholder, private memory or a view of a section; code memory is made writable and not runnable while it is written, and runnable and not writable before it runs; and a page of code memory that was never written is committed, as zeros, by the fault handler when it is first touched | Assumed (`SetupOk`, `HostOk`), tested. The example host in `refinement/CheckerProof/Example.lean` meets the assumptions, so they do not contradict each other |
| A store to memory that is at more than one place shows at the other places, all of them in the tenant's region | macOS's shared memory, Linux's memory file or a section of Windows, mapped by the host layer where the gate said | Assumed (`Move.share`: while sandboxed code runs, bytes of the region may change in any way) |
| The handler returns the address the gate's `resume` gave, or 0; keeps `sp` and `x25` to `x28` as the host's calling convention says; and changes the memory the theorem is about only through the gates of the tenant's sandboxes, and by itself only bytes of their regions | About ten lines of Rust in `keep/`, compiled, the supervisor behind them, and `handler_entry`, about 40 instructions around them that move the guest's SIMD registers into the context block (in the region) and back | Assumed (`Handled`, with `Handling.region` for what the host writes by itself; the Rust compiler) |
| The host calls the prologue with the gate's `start` values, with 176 bytes of stack below `sp` that are no byte of any sandbox of the tenant; between two runs it changes no byte that the set-up of a sandbox rests on, and sets up a new sandbox only then | A call through a function pointer in `keep/`, compiled | Assumed (the Rust compiler), tested in the debug and the optimised build |
| A thread that stopped in sandboxed code continues, with nothing else changed, at the way out or at the address the gate's `resume` gave for the supervisor's fault stub | The fault handler in `keep/`, about 40 lines, and macOS's delivery of the fault | Assumed (`Move.fault`, `Move.refault`), tested |
| Untrusted code can do nothing but call the gate | Rust: no `unsafe` and no standard library in translator and supervisor (so no files, network, clock or threads to call), private fields | Assumed (the Rust compiler); `tools/no_std_check.sh` builds them for a target without a standard library |
| The CPU behaves as the engine's model | Hardware | Assumed by design |

No piece of code that decides something about the sandbox is unproven any
more. What is left to trust is listed in the rows marked "Assumed": the host
layer and three short pieces of Rust in `keep/`, the Rust compiler with
Aeneas, macOS, Linux or Windows, and the model of the CPU.
`refinement/CheckerProof/Example.lean` gives a host layer written in Lean
that meets `SetupOk` and `HostOk`, so the two assumptions about the host
layer do not contradict each other. That the real host layer meets them is
not shown.

Where the theorem's model of a run is narrower than the real process:

- **Memory at more than one place.** The engine's memory is one array of
  bytes, and a store changes one place. Memory of a memory object can be
  at several places of the region. The theorem covers this with a move
  and not with a model of such memory: while sandboxed code runs, the
  bytes of the region may change in any way (`Move.share`), and the
  invariant holds all the same, because it rests on no byte of the region.
  That such memory is at places of the region only is proven for the gate
  and assumed of the host layer.

- **`x18` while the nucleus's own code runs.** The host may overwrite
  `x18` at any time. The theorem has that move while sandboxed code runs,
  and not during the 45 instructions of the nucleus's page. None of them
  names `x18`.
- **The nucleus's private memory.** The handler's and the fault handler's
  own stack frames and the supervisor's data are not part of the memory the
  theorem is about. The assumption is that they change nothing else.
- **Other signals.** Only faults in sandboxed code are a move. A fault on
  the nucleus's page cannot happen under the assumptions; in the real
  process it ends the process. Signals from outside are not in the
  theorem, and the real process has them: the timer that holds a
  container to its share of a processor (`keep/src/limits.rs`) and the
  signals that are passed on to a container (`keep/src/outside.rs`) run
  a handler of `keep` at whatever instruction they find the process,
  sandboxed code too. Such a handler runs on the nucleus's stack below
  `sp`, which sandboxed code cannot move, writes only `keep`'s own
  memory, and returns to where it came from with every register as it
  was. (On Windows it is another thread that stops the one that runs
  the tenant, or runs beside it.) That is assumed of these handlers and
  of the system that calls them. It is not a move of `Run`, so
  `keep_run` says nothing about a run in which one of them ran. To be
  closed: a move that leaves the machine as it is.
- **Reads.** `keep_run` is about what a run writes and where it executes.
  What sandboxed code reads is a theorem of its own, about the steps of
  accepted code and the nucleus's changes to the code cache and the
  region between them (`run_alike`, `rust_run_alike`): nothing outside
  the tenant's region and the code cache. It is not joined with
  `keep_run`: the nucleus's own 45 instructions and the handler are not in
  it. The 45 instructions read the nucleus's stack and the handler's
  address; what the handler reads for a tenant is the gate's and the host
  layer's, as before.
- **Ending.** Nothing says that a run ends.

What the run does not have yet:

- **Parallel threads.** The guest's threads all run on the one host
  thread of the sandbox, one at a time. The untrusted supervisor switches
  between them when a thread enters the nucleus, which translated code
  does for every system call, and by itself after some thousands of jumps
  that it counts. So the theorem's machine, one thread of
  execution, is still the machine that runs, and a run can be repeated
  exactly. There is no parallelism inside a tenant.
- **Time and random numbers.** A container has the host's: its clock goes
  with the host's, a sleep lasts as long as it says, and `getrandom` gives
  the host's random bytes, all through the gate. With `--repeatable`, and
  for a program run by itself, the clock is the guest's own (it moves with
  the guest's steps and jumps ahead when every thread waits), the random
  bytes are always the same, and every run is the same.
- **Stores that fault half way.** At a fault the guest's registers are as
  they were before the instruction, so a handler that gives the missing
  memory and returns makes the instruction run again (the `restart`
  guest). For that, an instruction that loads more than once tries its
  last load first. A store of several parts is different: its first part
  may be in memory when the second faults. A real CPU allows itself the
  same, and running the store again gives the right result.
- **Containers.** What a container does not have yet:
  - All of a network. A container has TCP and UDP to addresses of the
    Internet protocol version 4, each connection made for it by `keep`
    as a socket of this machine, and ports of this machine that were
    opened for it (`--publish`). It has no version 6 beyond its own
    loopback, no echo requests (`ping` gets no answer) and no raw
    packets. It reaches whatever the user who
    started `keep` reaches, the local network too, except this machine's
    own loopback (`--host-loopback` allows that, as the address
    10.0.2.2). There is no finer rule than that yet. The loopback is all
    that is kept from it of this machine: a service here that listens on
    all of the machine's addresses is reached through the machine's
    address on the local network. A published port is
    open before the container listens: until then a connection is taken
    and ended. Names are asked of the servers this machine asks; if it
    asks only itself, of 8.8.8.8 and 8.8.4.4, as Docker does. With
    `--repeatable` there is no network.
  - All of a network between containers. Containers that are put into
    one network (`--network NAME`, with any name; `keep network ls`,
    `create`, `rm`) reach each other by their names (`--name`, and
    `--network-alias` for more), on any port, and reach no container of
    another network or of none:
    `keep run -d --name db --network app postgres` and
    `keep run --network app my-app`, which connects to `db:5432`. A
    member's address is 198.18.0.N, an address no machine has. The
    question for a name's address is answered in the container's own
    kernel, whichever server it was sent to; the connection is one to
    the other container's own socket, made by `keep`, which says there
    which port it is for and which network it comes from; and the other
    container's kernel connects it to that port, if it is in that
    network. No packet goes from one container to another. Not there:
    - Datagrams between containers (UDP), echo requests, and version 6.
    - The other container's view of who connects: every connection
      comes from its own gateway (10.0.2.2), not from the address of
      the container that made it.
    - A network that keeps a container from the Internet (`--internal`),
      addresses of one's choice (`--subnet`, `--ip`), and more than one
      network for a container.
    - A name asked for over TCP, or of a server that is asked over TLS:
      only questions sent as datagrams to port 53 are answered here.
    - A container that is started by another's name alone (`--link`),
      and Compose itself: its files are not read.
  - All of what Linux does with files, in a directory of the host. A
    container's own files are in memory and gone when it ends. A
    directory of the host that it is given (`--volume DIRECTORY:PLACE`,
    `--mount type=bind,...`, as often as wanted) is the host's
    files as they are: what the container writes is on the host at once,
    and what a program of the host changes, the container reads next
    (`gvisor/overlay/runsc/cmd/kernel/hostfs.go`, in the sandbox). One
    that is given to read only (`:ro`, `readonly`) is not written: the
    host layer refuses every call that would change it, whatever the
    container's kernel asks for. One file can be given in place of a
    directory (`--volume FILE:PLACE`), over a file of the image or
    where there is none: the host opens that file and nothing beside
    it, and the container reads and writes it where it lies. A name in
    place of a directory
    (`--volume NAME:PLACE`) is a volume: a directory that `keep` keeps
    in its own (`~/.keep/volumes`), makes when it is first named, lists
    (`keep volume ls`) and takes away (`keep volume rm NAME`). Files in
    memory can be put at a place (`--tmpfs PLACE`), and the container's
    own files can be made read-only (`--read-only`); both are the
    kernel's doing, in the sandbox. Not as on Linux:
    - A file that is given is the file that was there when the
      container started. A program of the host that puts a new file in
      its place, as many editors do when they save, changes nothing the
      container sees; one that writes into the file does. So it is with
      Docker. The container cannot take such a file away or give it
      another name, and a file is given at the place of a file only,
      a directory at the place of a directory.
    - What is neither a directory nor a file is not given: a socket of
      the host (Docker's own, say), a device.
    - A directory of the host that is not there is not made.
    - A directory to read only that lies inside one that may be written
      is written through that one: the two are given apart, and the host
      layer knows a file by the directory it was reached from.
    - A volume on a Mac is a directory of the Mac's file system, where
      `Makefile` and `makefile` are one file (see below).
    - Nothing asks whether a container that runs has a volume that is
      taken away.
    - A file that is mapped into memory is a copy there, for all the
      container's processes together. What they change through the
      mapping is on the host when a program asks for it (`msync`,
      `fsync`), closes the file, or lets the last mapping of a page go,
      and when the container ends; not if `keep` is killed before. A
      program of the host does not see it before, and what it changes
      meanwhile is not seen in pages that are mapped. A program of the
      host and one of the container that both write one mapped file (a
      database in use from both sides) spoil it.
    - Locks on a file hold among the container's processes, not against
      programs of the host.
    - A program that waits to be told about changes (inotify) is told
      about the container's, not about the host's.
    - Whoever looks at a file is its owner, root or not, and changing the
      owner does nothing: the files are one user's on the host.
    - A file has one name (no hard links), and there are no sockets,
      pipes or devices in the directory: those of the host are not shown
      and none can be made. A rename that must not replace anything
      (`RENAME_NOREPLACE`) is refused.
    - A symbolic link is the container's to follow, among its own files:
      one that points out of the directory leads to the container's
      files, not the host's. A link the container makes can say
      anything, and a program of the host that follows it goes where it
      says.
    - Names are the host's: on a Mac, `Makefile` and `makefile` are one
      file. One name is refused, `..namedfork`, which macOS reads in a
      path as something else than a name.
    - The directory itself is as it was given: the container changes
      what is in it, not its own permission bits or time. Of permission
      bits it sets the nine for reading, writing and running, and no
      others.
    - What a container makes or writes there gets macOS's mark for what
      came from elsewhere (quarantine), as a download gets it: macOS asks
      before it opens such a file as a program. A file the container
      only read gets none, and a symbolic link has none. On Windows the
      mark is the one a browser gives a download there (a stream
      `Zone.Identifier` that says the file is from the Internet), and a
      directory has none. Linux has no such mark and nothing that asks:
      there, what a container put into its directory is to be handled as
      a file from elsewhere.
    - On Windows the directory is kept as the Windows Subsystem for
      Linux keeps one, so that the two agree about it. Permission bits
      are kept with each file (its extended attribute `$LXMOD`), and a
      file that has none counts as one that everyone may read and run. A
      symbolic link is a link of that subsystem's kind, which nobody
      needs a right to make; Windows itself does not follow it, and its
      own links are no links to a container. The directory has to tell
      names apart that differ in case only (`fsutil.exe file
      setCaseSensitiveInfo DIRECTORY enable`), and is refused until it
      does. A name with a character that Windows gives a meaning of its
      own (`\ : * ? " < > |`, the control characters), or with a dot or
      a space at its end, is refused.
    - The free space is made up (1 TiB, half of it free).
    - What is known about every file that was looked at stays in the
      kernel's memory until the file is removed, and each step of a path
      asks the host again.
  - A way out of a container at a terminal that does not answer. At a
    terminal every key is the container's, the interrupt key too, so
    `keep` has to be sent a signal from another terminal, twice. `keep`
    that is killed outright leaves the terminal without its settings
    (`stty sane` brings them back).
  - A terminal when only one of standard input and standard output is
    one, and a way to ask for none at a terminal. Without a terminal, a
    read from standard input is not ended by a signal for the process:
    it goes on after the signal's handler.
  - The rest of a container's description. It has a command and an
    entry point, an environment, a directory to start in, a user and a
    name (`--env`, `--workdir`, `--user`, `--hostname`, `--entrypoint`,
    and what the image says). It has no powers that can be taken from
    root or given to another user.
  - What Docker does around a running container. A second command can be
    run in one (`keep exec NAME COMMAND`), with the container's
    environment, directory and user or its own (`--env`, `--workdir`,
    `--user`), with a terminal if it is started at one, and `keep ps`
    lists the names of the containers that run. A container is found by
    the name it was given (`--name`), or else by the number of its `keep`
    process. A container can run in the background (`keep run
    --detach`): `keep` writes its name and ends, and the container goes
    on as a `keep` of its own with no terminal and no standard input.
    What it writes to standard output and standard error is in one file
    of the user's (`keep logs NAME`, `--follow`), until `keep rm NAME`
    or the next container with the name. `keep stop NAME` sends the
    container's command the signal by which the image asks to be
    stopped, or else the one that asks a process to end, and ends the
    container if it is still there after ten seconds (`--time`); `keep
    kill NAME` ends it at once, or sends its command another signal
    (`--signal`). The container is asked first, over the connection a
    second command comes in on, and a container that does not do as it
    was asked is ended from outside: the system ends its `keep`, and
    nothing is asked of the container for that. The options can be
    written as Docker writes them (`-d`, `-e`, `-v`, `-p`, `-w`, `-u`,
    `-h`, `-m`, `--name=NAME`); `-i`, `-t` and `--rm` are taken and
    change nothing, and so are `--label` and `--expose`. A variable is
    given with its value, by its name alone for the value it has
    outside, or in a file of such lines (`--env-file`); a name gets an
    address in the container's own list (`--add-host NAME:ADDRESS`,
    with `host-gateway` for this machine); `--stop-signal` names the
    signal `keep stop` sends in place of the image's; `--pull always`
    fetches the image anew and `--pull never` not at all; and
    `--platform` is taken if it says arm64 Linux. Any other option of
    Docker's is refused, and not passed over: `--cap-add`,
    `--privileged`, `--restart`, `--health-cmd`, `--init`, `--pid`,
    `--ipc`, `--device`, `--gpus`, `--ulimit`, `--shm-size` among them.
    Not there:
    - A container that is kept when it is over. Its files were in
      memory: there is nothing to start again, no status to ask for
      afterwards, and no list of containers that ran. `keep rm` takes
      away what one wrote in the background, which is all that is left.
    - What a container in the foreground wrote: `keep logs` has only
      what was written in the background, standard output and standard
      error in one, with no times.
    - The first process's deafness. On Linux a container's first process
      gets only the signals it asked for. Here it gets every signal, so
      a command that does nothing about the signal to end is ended by
      it, where Docker waits ten seconds.
    - Anyone but the user who started it. The way in is a socket in a
      directory of that user's alone (`~/.keep`, or `$KEEP_DIR`), which
      `keep` refuses to use if others can get into it. The container
      itself has no way to that socket.
    - A second command for a container that was started with
      `--repeatable`: what comes in from outside is not the same on
      every run.
    - Trust in what a second command shows. `keep exec` writes to its
      standard output and error what the container's kernel sends, and
      ends with the status it sends: both are the container's to say.
    - A command that outlives its `keep exec` without a terminal goes on
      in the container, and what it writes is dropped; with a terminal
      it is hung up on.
  - Images by their names. `keep run NAME` starts a container from the
    image that Docker calls NAME: `alpine`, `redis:7`,
    `grafana/grafana`, `ghcr.io/OWNER/NAME:TAG`, `localhost:5000/NAME`,
    or any of them with `@sha256:...` behind it. An image that is not
    here yet is fetched first, by a program in a container
    (`pull/pull.go`); `keep pull NAME` fetches one anew, `keep images`
    lists the names of those that were fetched, and `keep rmi NAME`
    takes one away. They lie in `~/.keep/images` (or under `$KEEP_DIR`),
    each as one file. A word that starts with `/`, `.` or `~` or ends
    in `.tar` is a file and not a name, as before. `keep` finds the
    container's kernel and the fetching program in `$KEEP_KERNEL` and
    `$KEEP_PULL`, or as the files `kernel` and `pull.tar` beside
    itself. Not there:
    - Registries that want a name and a password (`docker login`).
      Anyone's token is asked for, as the public registries want it.
    - Images for another machine (`--platform`): the one for arm64
      Linux is taken, and an image that has none is not fetched.
    - Layers packed with zstd. Go's standard library does not unpack
      them, and the fetching program has no other code.
    - Layers that images share. An image is one file with all its
      layers unpacked: two images over the same base have it twice, and
      fetching one again fetches all of it.
    - A tag that follows its registry. What was fetched under a tag is
      what the tag names here until `keep pull` or `keep rmi`. `keep
      images` says names and nothing more: no sizes, no digests, no
      dates.
    - A limit on what a fetch writes. The fetching program writes into
      its directory what it likes until it is over, and the file of an
      image is as large as its layers are.
    - Making images (`docker build`, `docker commit`), other names for
      one (`docker tag`), sending them to a registry (`docker push`),
      and `docker save` and `docker load`: an image's file is read as
      a file, where it is.
  - Limits as Linux has them. A container can be given a limit on its
    memory and a share of a processor (`--memory`, `--cpus`), and `keep`
    holds both, whatever the container's kernel does:
    - The memory is counted as what the container can touch: its own
      memory that is mapped, shared memory up to the highest page that
      was ever mapped, translated code up to the last page that was
      written, and what `keep` itself has from the system to keep track
      of the container. The first three are counted by the gate, and
      that it gives nothing beyond the limit is proven. That is never less than what it uses of memory a
      program can count; what macOS keeps for the process on its own
      (its tables for the mappings, what sockets hold) is not in it.
      `keep` gives nothing beyond the limit, and ends a container that
      asks for it, at once (status 137). The count includes the container's kernel, which takes about
      140 MiB by itself: 192 MiB of a limit are set aside for it, and a
      limit below 240 MiB is refused.
    - So that it does not come to that, the kernel gives the container's
      processes and files in memory what is left, and no more. A process
      that wants more is refused the memory and ends with a fault (status
      139, not Linux's 137); a write to a file in memory fails. This part
      is the kernel's and is not trusted. If the kernel itself grows past
      its part, the container as a whole is ended.
    - Memory that a container has touched stays counted when it is
      freed, where macOS does not take it back: pages of shared memory,
      which is where the processes' memory is. A container's count is
      what it had at its largest.
    - A container never has more than one processor. With a share below
      one, `keep` earns that share of the time that passes, saves up to
      a tenth of a second's worth, and sleeps when it has used more. A
      timer of the system sees to it, whatever code is running. There are no limits on the number of processes
      (at most 63 at a time, a limit of the design), on open files, or
      on what is written to the directory of the host.
  - Speed. The image is unpacked into memory at every start, and the
    vector and floating-point instructions that the checker does not
    accept are emulated.
  - Pages of 4 KiB. A container has pages of 64 KiB, because gVisor takes
    its page size from the host and does not know macOS's 16 KiB. A
    program linked for smaller pages does not load. Each process has
    4 GiB of address space.
  - Every instruction. The vector instructions that musl, Go and glibc's
    string routines use are emulated, and tested against the CPU
    (`supervisor/tests/vector.rs`, about 600 forms). A program that comes
    to another one gets Linux's signal for an instruction that does not
    exist, and `keep` says which it was.
  - gVisor does not put the vector registers into a signal's frame on
    arm64, on any platform.
- **A kernel and its applications.** That an application cannot reach its
  kernel is not a theorem. An application's code is confined to its own
  region, proven as for any sandboxed code. What is mapped into that
  region, and that its system calls go to the kernel and nowhere else, is
  the supervisor's work, untrusted and tested (`kernel`). A bug there lets
  an application harm its own tenant, and nothing outside it.
- **Sandboxes stay.** A sandbox that a kernel gives back is emptied and
  handed out again, but its 20 GiB of address space are not returned to
  the host. There can be 64 in a tenant.
- **Memory objects stay.** A memory object is never given back to the
  host, and neither are its pages: macOS has no call for that on shared
  memory that I found. `fallocate` says so to the guest, which then has to
  write zeros itself. There can be 256 objects in a process.
- **Code that changes in place.** Translations are dropped when their
  memory is unmapped or mapped anew, and when the program says that it
  has written code there (`ic ivau`, which a program on arm64 has to do,
  and which a compiler's clear-cache call does). A program that
  overwrites code it has already run and does not say so goes on running
  the old translation.
- **4 GiB of address space** for the container's kernel and for each
  process of a container: the size of a sandbox's region. A program that
  reserves more fails: `mariadb` does, unless it is told to reserve less
  for its buffer pool ([docs/IMAGES.md](docs/IMAGES.md)).
- **Most of Linux.** The supervisor emulates what the Go runtime and a C
  library need to start and to run in memory: output, `exit`, memory
  (`brk`, `mmap` without a file, `munmap`, `mprotect`), threads (`clone`,
  `futex`, `nanosleep`, `sched_yield`), time, a poller with an event
  counter (`epoll`, `eventfd`), pipes, and signals. Of files there are
  only a few entries of `/proc` that are built into the supervisor; no
  file of the host can be reached. A program by itself has no network. Memory the guest has is readable and writable whatever
  protection it asked for; only `PROT_NONE` is kept, as address space
  without memory.
- **Floating point and SIMD, as far as the model goes.** The instructions
  that the Arm64 model of the proofs executes are on the whitelist and run
  as they are: scalar floating point in single and double precision,
  moves and conversions between general and SIMD registers, the integer
  instructions on vectors, AES, SHA-1, SHA-256, SHA-512, SHA-3 and
  polynomial multiplication. The model does not have floating point on
  vectors (`fadd v0.4s`), multiplications by a lane, the scalar forms of
  vector instructions, half precision, and loads and stores of two to
  four interleaved structures; the checker refuses those, and the
  supervisor emulates them on the guest's registers in the context block
  (tested against the machine's own arithmetic), which is slow. Not
  emulated either: half precision, and SIMD instructions the programs so
  far did not use. `tools/image_code.py` and `tools/coverage` list them
  for an image. The proofs say nothing about the values in SIMD
  registers, and need not: these instructions write no memory and no
  register the sandbox relies on.
- **Atomic instructions.** The guest is told the CPU has floating
  point, SIMD, AES, polynomial multiplication, SHA-1, SHA-256, SHA-3,
  SHA-512 and the checksums, whose instructions run as they are, and the
  newer atomic instructions (compare and swap, swap, and load with add,
  clear, set, exclusive or, maximum or minimum), which some programs
  require (Amazon Linux's loader). The translator builds most of those
  from a load and a store; the pairs and the maximum and minimum are
  emulated. Exclusive loads and stores are there too. The guest's
  threads run one at a time, so a pair is atomic if no other thread had
  its turn in between and no signal handler ran. The load notes in the
  context block that a pair is open; the supervisor takes the note away
  when it gives the context block to another thread or calls a handler;
  and the store goes through only if the note is there, and says so, as
  on the machine. (Until 2026-11-26 the store always went through and the
  supervisor tried not to switch inside a pair, for a while. It also took
  every atomic load for the start of a pair. A switch inside a pair lost
  an update.)
- **Speed.** Translated code takes about twice the time of the same code
  on the machine (1.4 to 1.9 times in C, more where the guest uses the
  registers that are the sandbox's own). Blocks are linked, and a jump
  through a register finds its block in a table without entering the
  nucleus; what is left is the cost of the guards and of the guest
  registers that live in memory ([docs/IMAGES.md](docs/IMAGES.md)).

## The core's model: main result

```lean
theorem noninterference {u} (ops ops' : List Op) {s s' : State} (h : Inv s) (h' : Inv s')
    (he : Eqv u s s') (hv : Valid s ops) (hv' : Valid s' ops')
    (hp : ops.filter (vis u) = ops'.filter (vis u)) :
    Eqv u (run s ops) (run s' ops')
```

`Eqv u s s'` says tenant `u` cannot tell the states `s` and `s'` apart: its
page tables, its TLB entries on every core, the frames it owns, the registers
of its virtual CPUs and its memory accounting are the same. Take two runs
that start in such states and contain the same operations visible to `u`.
Whatever the other tenants hold and do in the two runs, `u` cannot tell the
final states apart.

The operations visible to `u` are its own calls and code, the policy's
decisions about `u` (when its virtual CPUs run, whether an allocation
succeeds, how many frames it is asked to return, whether it is stopped), and
image loads. Those decisions are the only way other tenants' behaviour
reaches `u`; the theorem does not limit what they reveal.

Further results:

| Theorem | Statement |
|---|---|
| `unaffected`, `reads_unaffected` | Operations `u` does not see change nothing `u` can observe or read |
| `reads_determined`, `regs_determined` | What `u` loads from memory and reads from registers is the same in both runs |
| `reach_owned` | A translation, cached or not, reaches only a frame of its own tenant, or read-only a frame of an image that tenant was granted |
| `free_unreachable` | No translation reaches a free frame, so there is no use after `release` or `reap` |
| `stop_above_floor`, `keeps_frames` | A tenant at or below its floor is never stopped, and a tenant loses a frame only by releasing it or by being stopped |

`Inv` has four parts: every mapping points at a frame its holder may map that
way, every TLB entry on every core agrees with the page table, the reverse
map lists every mapping of a frame, and frames are only asked back from above
the floor.

Mutation tests: for some mutants the first error is in a helper lemma whose
proof script no longer fits, not in the theorem that is actually violated.
In all 16 cases a stated theorem is false for the mutant.

## The result for the Rust code

```lean
theorem core_noninterference (u : HostAbi.TenantId) {n n' : Nucleus} {m m' : Machine}
    {s s' : HostAbi.State} (hinv : HostAbi.Inv s) (hinv' : HostAbi.Inv s')
    (h : Sim n m s) (h' : Sim n' m' s') (he : HostAbi.Eqv u s s') (es es' : List Event)
    (hok : EventsOk es) (hok' : EventsOk es')
    (hv : HostAbi.Valid s (modelOps es)) (hv' : HostAbi.Valid s' (modelOps es'))
    (hp : (modelOps es).filter (HostAbi.vis u) = (modelOps es').filter (HostAbi.vis u)) :
    runSys n m es ⦃ r => runSys n' m' es' ⦃ r' =>
      ∃ t t', Sim r.1 r.2 t ∧ Sim r'.1 r'.2 t' ∧ HostAbi.Eqv u t t' ⦄ ⦄
```

`Nucleus` is the Rust core's state as Aeneas translates it, and `Machine` is
the hardware state (TLBs, frame contents, register files). `Sim n m s` says
they describe the same system as the model state `s`. An `Event` is an
operation of the core (`Nucleus::step`) or a step the hardware takes on its
own while tenant code runs: a store, a register change, a TLB fill or
eviction.

Take two runs of the Rust core that start in states tenant `u` cannot tell
apart, and whose events are the same where `u` can see them. Then neither
run panics, and `u` cannot tell the final states apart. `same_view` spells
that out for the core's own state: `u` has the same page tables, TLB
entries, frames with the same contents, saved registers and frame count.

| Theorem | Statement |
|---|---|
| `alloc_spec`, `map_spec`, ... (one per operation) | The Rust function does not panic and ends in a state related to the model's operation |
| `step_spec` | The same for `Nucleus::step`; an operation outside the core's sizes is refused and changes nothing |
| `hwStep_spec` | A step of the hardware keeps core and model related |
| `run_spec` | A whole run never panics and stays related to the model's run, which keeps satisfying `Inv` |
| `rmap_length_le` | The core's count of a frame's mappings cannot overflow |

"Does not panic" covers array indices out of bounds and integer overflow and
underflow, which abort a Rust program.

## Limits

Of the sandbox proof on the toy machine (`sfi/`; `sfi-arm64/` lifts the
first limit and the 64-bit wrap-around, for the whitelist of `Word.lean`):

- **A toy machine.** Fifteen decoded instruction forms, not arm64's
  encodings. Registers hold natural numbers, without 64-bit wrap-around.
  Every access is eight bytes at one address. Which registers are reserved
  is a choice of the toy.
- **`svc` stands for the call into the nucleus.** Real accepted code
  contains no `svc`: the translator emits a jump to a trampoline, and the
  real checker has to reject `svc` and the cache-maintenance instructions.
- **The code cache is not writable by the tenant.** In the model stores
  never change code. On a real host that is a memory-protection fact.
- **One thread.** Other cores appear only as instructions being installed
  between steps.
- **A whitelist of 63 encodings.** The integer arithmetic of arm64 in
  64-bit and 32-bit forms, loads and stores with one addressing mode,
  branches, the flags read into a register and written from one, and
  floating point and SIMD as far as the Arm64 model goes, none of which
  touches memory. No loads or stores of SIMD registers, no exclusives, no
  other system register. Pairs and the other addressing modes are not on
  it either: the translator builds them.
- **The toy has no nucleus.** Entering the nucleus, the memory setup and
  the host layer are not on the toy machine. They are in `sfi-arm64/` and
  `refinement/CheckerProof/`.

Of the sandbox proof on real arm64 semantics (`sfi-arm64/`):

- **The engine's model is trusted.** Its decoder and instruction semantics
  are tested against Sail and Unicorn by its authors, not proven. Here
  they are tried on CPUs, for the words of the whitelist
  ([The model against a CPU](#the-model-against-a-cpu)): that is a test
  with words and registers chosen at random, and no proof. A fault is a
  change of the status, not a signal delivered to the nucleus. A store
  that faults writes nothing.
- **What a step reads** is covered for accepted code and the nucleus's
  changes to the code cache and the region (`run_alike`), and not for the
  nucleus's own instructions and the handler.
- **The whitelist only.** 63 encodings. No load or store of SIMD
  registers or of pairs, no exclusives, and of the system registers only
  the flags.
- **Floating point, SIMD and checksums by what they change.** For these 29 encodings
  the proof is about what a step of the engine changes: no memory, not
  `sp`, no general-purpose register but the one the rules are told of;
  and that the engine executes the word rather than giving up on it. It
  does not use what the engine computes. The engine pins the
  floating-point control register at 0 (round to nearest, no traps), and
  so does the host: it sets it to 0 when it enters a sandbox, and the
  guest cannot change it (the translator makes a write to it do nothing,
  and the checker accepts none).
- **One thread**, as on the toy. `x18` is an ordinary register of the
  engine; the host overwriting it is a move of `Run`.
- **What the nucleus does when entered is an assumption of `run_inv`**
  (`HooksKeep`): each entry keeps the invariant. The theorem about a whole
  run (`keep_run`) does not assume it: there the nucleus's machine code
  runs on the engine, and the handler acts through the proven gate.
- **The layout conditions** (`Fits`: region, guard zone and code cache do
  not wrap around, and the code cache does not start at address 0) are
  not part of the rules: `Sfi.target` gives 0 for a branch to before
  address 0, where the machine wraps. The Rust constructor `layout`
  checks them, and `rust_layout_run_safe` uses that.

How the pieces chain together: the Rust checker decides as
`Sfi.acceptsWord` (`accepts_word_spec`), and code accepted by
`Sfi.acceptsWord` is confined on the engine's arm64 semantics (`run_safe`).
`rust_run_safe` in `refinement/CheckerProof/Arm64.lean` states the two as
one theorem, checked in one Lean session:

```lean
theorem rust_run_safe {l : checker.Layout} {L : Sfi.Layout} (hl : LayoutRel l L) (hL : Fits L)
    {prog : Program} (hn : NoHooks L prog) {s s' : State} (h : Inv prog L s)
    (hr : RustRun prog l s s') : Inv prog L s' ∧ Frame L s s'

theorem rust_run_inv {l : checker.Layout} {L : Sfi.Layout} (hl : LayoutRel l L) (hL : Fits L)
    {prog : Program} (hk : HooksKeep L prog) {s s' : State} (h : Inv prog L s)
    (hr : RustRun prog l s s') : Inv prog L s'
```

A `RustRun` is any sequence of three moves: the tenant runs one
instruction; the nucleus writes a word at an address, after the Rust
function `may_install` returned `true` for them; the host overwrites `x18`.
`rust_layout_run_safe` is the same theorem for a layout that the Rust
function `layout` gave, with no assumption about the layout left. The engine is pinned by commit in
`sfi-arm64/lakefile.lean` and fetched by Lake. It names Lean 4.34 as its
toolchain; its instruction-set model builds unchanged with the Lean of this
repository, so everything is checked by one Lean.

Of the core, after the move to user space:

- **Keep their meaning:** the refinement proof (the Rust core behaves as
  the model, never panics, refuses out-of-range operations), and
  `reach_owned`, `image_readonly` and `free_unreachable`.
- **No longer the main theorem:** `noninterference` and
  `core_noninterference` separate tenants inside one nucleus. Now each
  tenant has its own host process, and the host separates them.
- **Irrelevant to our code now:** everything about TLBs, cores and
  scheduling (`preempt`, `dispatch`), and reclaim (`reclaimReq`, `stop`,
  `reap`). The host kernel does these.
- **Missing:** regions as address ranges, and the theorem that the
  nucleus's host calls touch only the tenant's own resources.

What the refinement proof assumes:

- **The hardware.** `hwModel` in `refinement/Refinement/Basic.lean` says what
  the five hardware operations the core calls do: zero a frame, write a
  frame, invalidate a TLB entry on all cores, read and load a core's
  registers. `hwStep` says what the hardware does on its own. In user space
  these become host calls; the layer that makes them is not written.
- **Aeneas and Charon.** The proof is about their translation of the Rust
  code. They are not verified, and neither is the Rust compiler.
- **The sizes.** The proof is for the core's current sizes (3 tenants, 8
  frames, 2 cores, 2 address spaces of 3 pages each), which appear as numbers
  in the proofs. Other sizes need those numbers changed.
- **Atomic operations.** Each operation of the core is one step. The lock
  that makes this true when several threads call the core is not modelled.

What the core's model leaves out (several of these no longer matter in user
space, see above):

- Counting. The model trusts the nucleus's count of a tenant's frames, and
  does not prove that a tenant below its floor can always allocate (that
  needs the sum of floors to fit in memory).
- Image contents are public in the theorem. `reach_owned` restricts mapping
  an image to tenants with a grant, but nothing states that a tenant without
  a grant learns nothing about the image.
- Registers are one value per core, so a context switch that restores some
  registers and not others cannot be expressed.
- Time. When a reclaim deadline has passed is the policy's decision.
- TLB details: the model's TLB is tagged by tenant and address space, so it
  assumes ASIDs are never shared or rebound without a flush. It has no cached
  intermediate walk entries, and `unmap` invalidates all cores synchronously.
- That `release` succeeds once a frame is unmapped everywhere.
- Tenant creation and teardown. Limits, floors and grants are fixed.
- Upcalls, `wait` and `kick`.
- Capability tables (handle to frame lookup) as part of the state.
- `resume`, the packet rings and `blk_read`: the shared-memory rings need the
  tenant modelled as writing concurrently while the nucleus reads.
- Timing, memory-pressure, cache and branch-predictor channels (see
  [docs/DESIGN.md](docs/DESIGN.md)).
