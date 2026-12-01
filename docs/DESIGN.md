# Design notes

State of the design as of 2026-11-18, after the move to user space decided
that day. The starting point was Google DeepMind's AlphaProof Code paper,
which proved Signal's security properties against the compiled AArch64 binary
of libsignal in Lean.

## Goal

Run unmodified Docker images natively on macOS, Windows, Linux and FreeBSD,
with a machine-checked proof that a container cannot leave its sandbox.

The nucleus is an ordinary user-space program, written in Rust and
cross-compiled for each host. It uses no VM, no hypervisor API and no kernel
driver. Each tenant gets its own host process.

The first targets are arm64 images on arm64 hosts: Apple Silicon, Windows on
Arm, and Graviton. x86-64 needs its own isolation rules and checker later.
Running images of one architecture on another is out of scope.

## Layers

```
 tenant applications    untrusted  sandboxed   one region per address space
 gVisor Sentry (runsc)  untrusted  sandboxed   implements Linux for the applications
 shim                   untrusted  sandboxed   implements Linux for the Sentry
 translator             untrusted  safe Rust   rewrites arm64 code into sandboxed code
 ─────────────────────────────────────────────────────────────────────────────────────
 checker                proven     decides which instructions enter the code cache
 nucleus's page         proven     45 instructions: enter and leave sandboxed code
 nucleus core           proven     checks every call from the sandbox
 host layer             trusted    the core's hardware operations as host calls
 host OS, hardware      trusted
```

Everything above the line can be wrong or hostile without the tenant leaving
its sandbox.

- **Why software fault isolation (SFI).** As a user-space process the
  nucleus has no CPU privilege boundary under it. Something else must stop
  tenant code from making host system calls or touching memory outside its
  region. macOS and Windows offer no supported user-space way to trap
  another program's system calls: no seccomp, and no usable `ptrace`. So
  the nucleus uses SFI on every host, Linux included. That gives one
  enforcement mechanism and one proof.
- **Translator.** It rewrites the image's arm64 code block by block at run
  time, following the rules of LFI (Lightweight Fault Isolation, ASPLOS
  2024). Every load, store and jump is confined to the tenant's region plus
  a guard zone. System calls and cache-maintenance instructions become calls
  into the nucleus. It is safe Rust with no `unsafe`, so the only way it
  acts on the system is through its output.
- **Checker.** It verifies every translated instruction before the nucleus
  installs it into the code cache. Sandboxed code can execute the code cache
  and nothing else, and cannot write it.
- **Sentry and shim.** gVisor's Sentry is a Linux arm64 binary. It and the
  shim run inside the sandbox like any tenant code and reach the host only
  through the nucleus's contract. The Sentry still makes about 37 Linux
  system calls of its own, which the shim emulates
  ([gvisor-host-syscalls.md](gvisor-host-syscalls.md)).
- **Nucleus core.** The pure Rust core that is already proven against the
  Lean model. Its hardware operations (`hwModel`) become host calls:
  `mmap` or `VirtualAlloc`, and thread switches.

## Rules

- **One host process per tenant.** Spectre and other side channels are
  outside the proof. Separate processes are the mitigation, the position V8
  and Chrome take.
- **Each instruction is safe on its own.** The checker never accepts an
  instruction that is only safe as half of a pair. Then any mix of old and
  new instructions in the code cache is safe, which is what another core
  sees while a block is being replaced.
- **Tenant code never touches `x18` or `sp`** (decided 2026-11-18). The
  checker rejects every instruction that writes either, or addresses memory
  through `sp`.
  - `x18` belongs to the platform on macOS and Windows; on Windows it points
    to the thread's control block. The host may change it at any time.
  - `sp` stays on a stack of the nucleus that no region contains. Windows
    runs its exception dispatcher on the faulting thread's stack, and POSIX
    hosts do the same for signals unless told otherwise. If that stack were
    the guest's, another sandboxed thread could overwrite the dispatcher's
    frames. Native Client had this hole on Windows and closed it with a
    debugger process and a patch to `ntdll`. Keeping `sp` out of the
    sandbox avoids both.
  - The guest's own `x18` and stack pointer are ordinary values to the
    translator: the stack pointer lives in a reserved data-address register,
    `x18` in the guest's saved registers in its region.
  - Reading `x18` is still accepted. It is no escape, but on Windows it
    gives the tenant the address of the thread's control block, and it
    makes the host's writes visible to the tenant. To be refused together
    with the theorem about reads (next steps, 3), so that the rule is
    proven and not decoration.
- **The nucleus never follows a frame pointer or a return address of
  sandboxed code.** `x29` and `x30` are the tenant's to set. A fault
  handler identifies sandboxed code by the program counter alone.
- **Everything lies below 2^47.** On Linux, and probably on Apple Silicon,
  the CPU ignores the top byte of a data address, which the proofs' model
  of memory does not know. The guards only form a base plus 32 bits, so it
  is enough that the layout constructor refuses a region, guard zone or
  code cache above that limit.
- **Host conventions are checked register by register.** The checker is a
  whitelist of encodings, so state that only other encodings reach (system
  registers such as the thread pointer, floating-point control,
  pointer-authentication keys, Apple's switch for writing the code cache)
  is out of reach by default. What a whitelisted instruction can reach is
  memory, which the theorems cover, and the general registers. Of those,
  hosts give a meaning to `x18` and `sp` (above), `x29` and `x30`
  (previous rule), and `x16` and `x17` (scratch for linker stubs, which
  only matters inside host code). SIMD registers are not on the whitelist
  yet. The prologue saves the callee-saved ones (`d8` to `d15`) all the
  same, and the way out loads them again.
  V8 answers the same question with a list of registers its compilers may
  allocate, which leaves out `x18`; it does not check the code they emit.
- **Code-cache reuse.** A block of the code cache may be reused only once no
  thread can still be executing in it.
- **Generated code is data until it is jumped to.** Code from a JIT compiler
  (Java's HotSpot, Node.js) is translated and checked like any other code
  when the program first jumps to it. `DC CVAU`, `IC IVAU` and `ISB` become
  "drop the translations for this range", with write-protection of
  translated guest pages as a fallback. Bugs here hurt correctness and
  speed, not confinement.

## What the proof will say

| Guarantee | State |
|---|---|
| Confinement: code the checker accepts loads and stores only inside the tenant's region; an access to the guard zone or to unmapped memory of the region faults | Proven on a toy machine ([sfi/](../sfi)) and on the Arm64 engine's arm64 semantics ([sfi-arm64/](../sfi-arm64)), for a whitelist of 34 encodings. On arm64 the theorem covers what a step changes; reads are covered for loads only |
| Control: accepted code runs only instructions of the code cache and leaves only through the nucleus's entry points | Same |
| Code cache: only accepted instructions get in, at any time, in any interleaving with running tenant code | Same, for the model's `install`. That sandboxed code cannot write the cache is a host assumption |
| Calls: the core checks every call from the sandbox, never panics, and refuses what is out of range | Proven for the current core ([refinement/](../refinement)). That its host calls touch only the tenant's own resources is not stated yet |
| Entering and leaving: the prologue and the start code set up the reserved registers; the entry code calls the handler and goes on where the gate says; the way out restores the host's registers without trusting any register of the sandbox | Proven at machine-code level on the Arm64 engine's semantics, of the 45 words that the proven memory setup writes ([sfi-arm64/](../sfi-arm64), `refinement/CheckerProof/Setup.lean`) |
| One run: from the memory setup to the return to the host, the machine is only in confined sandboxed code, in the nucleus's 45 instructions, or in the handler | Proven as one theorem (`keep_run` in `refinement/CheckerProof/WholeRun.lean`). The host layer, the handler's calling convention and the fault delivery are its assumptions |
| Tenant against tenant | Host process separation (assumed), plus the rows above |
| Spectre and other side channels | Not covered |
| Translator, shim, Sentry | Not covered. Their bugs hurt only their own tenant |
| Availability | Not covered |

## How the existing model and core map onto user space

The model and the core were written for a kernel that owns physical frames,
cores and TLBs and serves many tenants. In user space, one nucleus instance
serves one tenant inside one host process.

| Concept | In the kernel design | In user space |
|---|---|---|
| Frame | Physical frame | A page of the tenant's host memory object (memfd, Mach memory entry, section object) |
| `alloc`, `release` | Take from and return to the frame pool | Commit and decommit pages of that object |
| Address space | Page table, tagged by an ASID | One sandbox region of the process's address space |
| `map`, `unmap` | Page-table store and TLB invalidation | Map the page at a fixed address inside the region, or remove it. Never anywhere else |
| TLB, ASIDs | Modelled; ASIDs were an open question | The host kernel's business. Gone from our side |
| Cores, vCPUs | The nucleus scheduled vCPUs onto cores | A vCPU is a host thread. The host schedules |
| `preempt`, `dispatch` | Context switch between tenants | Gone between tenants. Entering and leaving sandboxed code is the trampolines' job |
| Hardware operations (`hwModel`) | Privileged instructions | Host calls |
| Tenants per nucleus | Many | One |
| Reclaim: floor, debt, `stop`, `reap` | Nucleus policy between tenants | The host kernel manages memory between processes. The per-tenant limit stays |
| Image frames | Read-only frames shared by tenants | Read-only file mappings; the host page cache shares them |
| Devices | virtio drivers | Host files and sockets |

What that means for the existing proofs. None is deleted yet.

- **Keep their meaning:**
  - The refinement proof (`refinement/`): the Rust core behaves as the
    model, never panics, and refuses operations outside its sizes. For the
    memory operations (`alloc`, `release`, `map`, `unmap`, `img_load`) this
    is the bookkeeping the user-space nucleus needs.
  - `reach_owned`, `image_readonly`, `free_unreachable`: a region only maps
    pages of the tenant's own object, image pages are never writable, and no
    mapping outlives `release`.
- **Still true, but no longer the system's main theorem:** `noninterference`
  and `core_noninterference`. They separate tenants inside one nucleus. With
  one tenant per process, the host separates tenants.
- **Irrelevant to our code:**
  - TLBs: `tlb`, `tlbFill`, `tlbEvict`, the coherence invariant, and the TLB
    parts of the `unmap` and `reap` proofs.
  - Cores and scheduling: `preempt`, `dispatch`, `cur`, `creg`, `saved`.
  - Reclaim: `reclaimReq`, `stop`, `reap`, `stop_above_floor`,
    `keeps_frames`.
- **The model should change:**
  - Drop tenants as a dimension, and drop TLBs, cores and reclaim.
  - Keep frames, regions, mappings, the limit and images.
  - Add regions as address ranges, so that "`map` only ever maps inside the
    tenant's regions" can be stated. That is the property that keeps the
    nucleus's own memory and the code cache out of the sandbox.
  - Add the calls the nucleus makes to the host, with the theorem that they
    touch only the tenant's own memory object, regions, files and sockets.

## Proof stack

| Part | Method |
|---|---|
| Checker rules | Lean: a toy machine in `sfi/`, and the Arm64 engine's model of the real instruction set in `sfi-arm64/` |
| Checker code | Rust (`checker/`), translated by Aeneas and proven to decide as the Lean rules. Done for a whitelist of 34 encodings |
| Trampolines | Machine-code proofs in the paper's style |
| Nucleus core against its model | Proven with Aeneas, and tested on every `cargo test` |
| Translator, shim, Sentry | Not proven. Tested |

### Keeping model and code together

A mistake in the model or in the code has to show up in the ordinary
edit-and-test loop, not in a later proof pass.

- **One command.** `cargo test` in `nucleus/` builds the Lean model, which
  rechecks its proofs if it changed, and then compares the core with it.
- **The model is the oracle.** `lean/Oracle.lean` compiles the model's own
  `step` into a program. The test runs 100k random operations through the
  core and through that program and compares the whole state after each one.
- **The core is proven against the model.** Aeneas translates the safe Rust
  of the core into Lean (`refinement/Nucleus/`, generated and checked in),
  and `refinement/Refinement/` proves every operation against the model's.
- **The checks are checked.** Four mutation scripts in `tools/` put one bug
  at a time into the model, the core, the translated core and the SFI
  checker, and expect the tests or proofs to fail.

The same pattern is planned for the checker: Lean rules, a Rust
implementation, a differential test, an Aeneas proof, and mutants.

### Development environment

The proof toolchain has parts that must match each other, so they are pinned
together in `flake.nix` and `flake.lock`. There is one environment and one
version of each tool for the whole repository. `nix develop` gives:

| Tool | Pinned by |
|---|---|
| Aeneas and Charon | The Aeneas commit in `flake.nix` |
| Rust (the nightly Charon is built against), used for all builds and tests | Charon's toolchain file, through Aeneas's lock |
| Lean (the version Aeneas's Lean library is built against) | Version and hash of the official release binary in `flake.nix` |
| Aeneas's Lean library and Mathlib | Commits in `refinement/lake-manifest.json`, fetched by Lake |
| The Arm64 verification engine | Commit in `sfi-arm64/lakefile.lean`, fetched by Lake |
| Rust crates | `Cargo.lock` |
| clang and lld, for building the guest programs | The nixpkgs in `flake.lock` |
| musl and the compiler's runtime library for arm64 Linux, for guest programs with a C library | The same nixpkgs, fetched from the binary cache |
| Go, for guest programs and for gVisor | The same nixpkgs |
| gVisor's source (its `go` branch) and the Go modules it needs | The commit in `flake.nix`, and a hash of the modules there |
| Three images of Docker's registry, to start containers from in tests | Their digests in `flake.nix` |

The environment is large: about 21 GB in the Nix store, plus 7 GB for
Mathlib. Only `aarch64-darwin` is set up so far.

## Trusted assumptions

- **The instruction-set model matches the CPU.** This includes that a load
  or store which touches unmapped memory faults. The model is proven to
  decode every word the checker accepts (`decode_agree`). Until
  2026-12-01 there was one kind of word that the checker accepted and the
  model refused, a logical instruction with an immediate whose bit mask
  the model does not know, and the assumption was that the CPU does not
  execute it. A test on a CPU (`cpu/`) showed that it executes some of
  them; they are off the whitelist. The same test tries the assumption
  for every kind of word on the whitelist, on three CPUs, in CI. It is a
  test and no proof.
- **The host OS.** It separates processes, and its calls behave as the
  nucleus expects: memory mapping and protection, threads, fault delivery.
  In particular, sandboxed code cannot write the code cache.
- **The host layer.** About 770 lines of Rust with `unsafe` in `keep/`
  (`host.rs`, and `files.rs` for the files of a tenant's directory)
  that turn the gate's requests into the host's system calls. The proofs
  assume what `SetupOk` and `HostOk` say of it: reserved region memory
  cannot be accessed; reserved code memory is zero, executable, and
  written only through the gate; mapping changes the region only, also
  when it maps a memory object. Beyond what the proofs can say, it is
  trusted to read no file but the tenant's image and to reach nothing
  outside the tenant's directory.
- **Memory at more than one place.** A memory object can be mapped at
  several places of a region, and a store shows at all of them. The
  engine's memory has no such thing. The run theorem allows for it with a
  move: while sandboxed code runs, bytes of the region may change in any
  way. Assumed: such memory appears at places of regions only, which is
  proven for the gate and assumed of the host layer and of macOS.
- **The Rust compiler and Aeneas**, until machine-code proofs exist for
  the Rust too. That covers the translator: it is untrusted for what it
  outputs, but as safe Rust it is assumed not to corrupt the process. It
  also covers three short pieces in `keep/`: the handler (that it returns
  what the gate gave and keeps to the calling convention), the call of the
  prologue, and the fault handler.
  The linker was on this list while the nucleus's machine code was
  hand-written assembly: an optimised build once lost the start code,
  because the macOS linker took a label inside it for the start of a
  separate piece and dropped it. The proofs were about the code as
  assembled, and that build ran something else (it crashed on entry). Now
  that code is 45 constants of the proven crate, written into memory by the
  proven setup, and the linker has no part in it.
- **Lean's kernel.**

Two rules keep the untrusted crates (`translator/`, `supervisor/`) both
harmless and repeatable. They have no `unsafe`, and they have no standard
library. With the first they cannot touch memory behind the gate. With the
second they have nothing to call but the gate: no files, no network, no
clock, no randomness, no threads. So what they do depends only on the calls
made on them and the gate's answers. Time, randomness and every other input
from outside have to come through the host layer behind the gate, where a
test can supply them. New dependencies of these crates have to keep to the
same rules; `tools/no_std_check.sh` fails when one does not.

Side channels are outside the theorem. Tenants in separate host processes
is the mitigation, not a proof.

## Open questions

- **Guest threads.** There is one thread today. How guest threads map to
  host threads decides two things at once, so it is to be decided on
  purpose when threads come, not by the first implementation that works.
  - *One host thread per tenant.* The supervisor schedules the guest's
    threads and switches only at entries into the nucleus. The proofs'
    machine, one thread of execution with the nucleus acting between its
    steps, stays the machine that runs. Runs are deterministic: with the
    schedule chosen from a seed, the same seed gives the same run, which is
    what deterministic simulation testing needs. Exclusive loads and stores
    need care only at a switch. The cost: no parallelism inside a tenant,
    and a guest thread that loops without leaving its block must be
    interrupted some other way.
  - *Guest threads on host threads, in parallel.* Fast, and what gVisor
    does. Runs are not repeatable any more. The proofs have to cover code
    that is installed while other threads run, registers kept in memory per
    thread, and exclusive instructions for real.
  Decided on 2026-11-19: the first, until a Go "hello world" runs and
  there is something to measure.
- **Region size.** The guard instruction confines an address to 4 GiB.
  Programs that need more address space than that (large Java heaps,
  databases) do not fit, and whether the Sentry's Go runtime is content with
  4 GiB is untested. Larger regions need a two-instruction guard with one
  more reserved register, each instruction still safe on its own.
- **Cost of the reserved registers.** LFI reserves registers at compile
  time. We translate finished binaries that use all of them. Eight guest
  registers (`x18`, `x24` to `x28`, `x30`, `sp`) cannot stay where they are:
  the stack pointer moves to a reserved register, the others live in memory
  and are loaded around each use. Nothing is measured.
- **Fault delivery per host.** Guard-zone hits and page faults arrive as
  signals on Linux and FreeBSD, Mach exceptions on macOS, and structured
  exceptions on Windows. With `sp` on a nucleus stack the handler runs on
  safe ground on all of them, but only macOS can be tried on this machine.
  Windows stays unverified until there is a Windows on Arm machine to test
  on.
- **Writing the code cache.** Apple Silicon needs `MAP_JIT` and a per-thread
  write switch; other hosts need two mappings of the cache. The nucleus has
  to flush the instruction cache after an install, and needs a way to know
  that no thread is still inside a block before reusing it.
- **Interrupting sandboxed threads.** The Go runtime preempts its threads
  with signals, and guests get signals too. The nucleus needs a host
  mechanism per platform to stop a thread at any instruction. The
  per-instruction rule means the state it finds always satisfies the
  invariant.
- **Number of address spaces.** Each region with its guard zone takes 4 GiB
  or more of the process's address space, which bounds the processes of one
  tenant at some thousands.
- **Network.** gVisor's netstack wants raw packets, which an unprivileged
  process cannot send. Either the nucleus does user-mode NAT over host
  sockets, or the Sentry's sockets are forwarded to host sockets.
- **Files of the host.** Three ways to give a container a directory:
  a copy made at the start and written back at the end; the host's files
  as they are, with files that are mapped into memory as copies; and the
  same with mapped files shared with the host. Decided on 2026-11-26: the
  second. The first cannot do "edit on the host, run in the container".
  The third needs a new method of the gate with its proof and new trusted
  code to map a file of the host into a region, and a program of the host
  that shortens a mapped file would make the next access fault, also
  while the container's kernel is the one touching the memory. The second
  needs no proof and no new kind of trusted code: more file calls of the
  kind there was (a handle and one name). Its cost is that a mapped file
  reaches the host only when it is synced, closed or unmapped.
- **A second command in a running container.** It has to come from
  another process of the host into the sandbox. Either a new call of the
  gate that hands the container's kernel a command, or a connection that
  the container's kernel takes like any other and reads the command
  from. Decided on 2026-11-26: a connection. The gate has the call for
  it already, with its proof, and what a command is stays the business
  of untrusted code on both ends of a pipe of bytes. What is trusted is
  small and of a known kind: a socket that only its owner reaches.
- **Limits on memory.** Who holds a limit, and how memory is counted.
  The container's kernel cannot hold it: it is not trusted. macOS does
  not hold one for part of a process, and what it reports of a process's
  memory is no use: memory that is shared is counted once for each place
  it is mapped, and not at all when it is mapped nowhere, though it is
  still there (tried on 2026-11-26). Asking macOS page by page what is in
  memory is exact and takes 60 ms for one memory object. So `keep` counts
  itself, at the calls that map memory: what a tenant can touch, which
  is never less than what it uses. Decided on 2026-11-26. What it costs:
  memory that is mapped and not touched counts, so the container's
  kernel has to map its memory in small pieces; and memory that macOS
  does not take back stays counted.

  The count was in the host layer at first, trusted and not proven. It
  is in the gate now, in the proven crate (2026-11-26). Three things
  were decided for that:
  - The gate knows which pages are the tenant's own: a table in each
    gate, a byte for each page of its region. `map`, `unmap` and
    `map_object` take ranges of whole pages only, and write the table.
    The host layer keeps its own two tables of what is mapped and what
    can be written, for the calls that copy into a tenant's memory: what
    such a call writes is the host layer's to say (`files.rs`,
    `net.rs`), so the gate cannot ask the question for it.
  - One account for all sandboxes of a tenant, and the host layer keeps
    it. The other way was to pass the account into each call of the
    gate: then the supervisor would hold it, the host layer would not be
    trusted to keep it, and every call that maps memory in the
    supervisor would carry it. I took the first: the host layer is
    trusted with the memory itself already, the gate's methods are as
    they were for the supervisor, and the theorems that a tenant stays
    in its sandbox did not change. The assumption is named
    (`AccountKept`) and the example host meets it.
  - A memory object is counted up to the highest of its pages that was
    asked to be mapped, not page by page. That is one number for each
    object in place of a table, and never less than what a tenant can
    touch of it. It is more where an object is mapped with holes; the
    container's kernel maps its memory file from the start, in pieces of
    16 MiB, so the two are close. Code memory is counted the same way,
    up to the last page written.
  What the gate refuses, the supervisor could pass on to the container's
  kernel as "no memory". It does not: the host layer is told
  (`Host::over`) and ends the container, as before, because a kernel
  that is refused memory in the middle of its own work does not go on
  well.
- **Speed.** The Sentry itself runs translated. Indirect jumps need a lookup
  from guest address to code-cache address. Nothing is measured.
- **Sizes.** The refinement proofs name the core's sizes as numbers. They
  should become parameters.

## Rejected

| Option | Why not |
|---|---|
| The nucleus as an OS kernel (the design until 2026-11-18) | Superseded. A user-space program runs on four host systems, and there is no need to write an OS: drivers, boot, scheduling and paging come from the host |
| A VM per container (the usual way to run Linux containers on macOS and Windows) | Rejected by the user: not native |
| Hypervisor-API platforms (Hypervisor.framework, WHP, KVM) | Rejected by the user |
| Trapping system calls with the host's own means (seccomp, `ptrace`) | Works on Linux only; macOS and Windows have no supported equivalent |
| Linux host, whole-kernel proof | Millions of lines of concurrent C, changing weekly |
| Linux + hardened gVisor + staged proofs | Without hardware memory safety a partial proof gives no guarantee |
| FreeBSD Jails / illumos Zones | Their Linux emulation runs in the kernel and has to follow Linux indefinitely |
| CheriBSD + Capsicum + gVisor | No production CHERI hardware |
| Redox | No isolation model for tenants, no gVisor, moving target |
| Arm MTE as an assumption | 1/16 per guess, tags leak through speculation, forged pointers bypass it |
| seL4 + per-tenant VMs | A VM per tenant |
| Emulating gVisor's systrap platform | Puts Linux's process model into proven code |
| Linux system calls for the Sentry inside the nucleus | Same work as the shim, but trusted, and it changes whenever Go or gVisor does |
| Instruction pairs in the checker (LFI's rule for some guards) | Unsafe while another core replaces code |
| Verus for the core | Replaced by Aeneas, so that the Lean model is the specification directly |
| Software transactional memory in the nucleus | Its effects cannot be rolled back; retries are unbounded |

Decisions of the kernel design that no longer apply: one lock for all
cores, time-sharing cores between tenants, self-paging with a reserved
floor, fixed ASIDs, and virtio drivers. The host does all of that now.

## Next steps

Ordered for the shortest way to a working prototype whose security claim is
proven end to end, on macOS on Apple Silicon first, since that is the
machine at hand.

1. **The checker for real instruction words.** Done. `checker/` takes
   32-bit words and decides, for a whitelist of 34 encodings. The translator
   rewrites everything, so the checker only has to accept what the
   translator emits, not everything a compiler emits. `sfi/Sfi/Word.lean`
   decodes the same words in Lean, and `refinement/CheckerProof/` proves
   the Rust checker decides as the Lean rules. The layout comes from a
   proven constructor (`layout`), and `may_install` is the one function
   the nucleus calls before a write to the code cache.
2. **A first run.** Done. `keep/` runs a static arm64 Linux "hello world"
   on macOS, through the translator (`translator/`), the checker, the code
   cache and entry code in assembly, with `write` and `exit` served by the
   nucleus. From here on every further step can be tried on a running
   system. How it enters and leaves the sandbox:
   - One entry slot, the first word of the code cache: a `b` to entry
     code on the page before the cache. No accepted branch leads to that
     page, so the entry code only runs from its start.
   - While sandboxed code runs, `sp` points at a frame on the nucleus's
     stack. It holds the handler's address and argument, and the fault
     handler finds the sandbox through it.
   - The entry code keeps no register of the guest. Translated code saves
     the guest's registers into a context block inside the region (guest
     address `0x4000`) before it enters, and loads them again when the
     nucleus comes back. The sandbox can write that block; the nucleus
     treats what it reads there as untrusted. The registers the sandbox
     relies on survive the call because the host's calling convention
     makes the handler keep `x25` to `x28`; `x24` and `x30` are set from
     the handler's result.
   - **Trusted code is kept to what cannot be untrusted.** Translating,
     finding blocks and emulating system calls are untrusted code without
     `unsafe` (`translator/`, `supervisor/`). They act only through the
     gate (`checker/src/gate.rs`), which is proven: whatever is called on
     it, the invariant holds afterwards.
   The theorem's invariant describes a process of this shape (see 3).
3. **The real instruction set under the proof.** Done for the whitelist.
   `sfi-arm64/` proves, on the trusted arm64 model of the paper's Arm64
   engine, that the checker's decoder agrees with the engine's for all 32
   encodings and that accepted code is confined, over single steps and over
   runs with code replacement and the host overwriting `x18`. Only the
   engine's core library is needed. Lake fetches it at a pinned commit, and
   it builds with the Lean of this repository in under a minute.
   `rust_run_safe` joins this with step 1 in one Lean session: confinement
   for runs in which a word enters the code cache only after the Rust
   checker accepted it, under a layout from the Rust constructor
   (`rust_layout_run_safe`). Open:
   - Done: the invariant has the shape of the running system. Memory of
     the region may be unmapped, a word of the code cache may be zero, and
     the entry slot is the theorem's entry point of the nucleus
     (`run_inv`, `rust_run_inv`). What each entry must do is the assumption
     `HooksKeep`. The gate's part of it is proven (`resume_inv`); the entry
     code's part is step 5.
   - Reads: a theorem that the state after a step does not depend on the
     nucleus's memory, nor on `x18`, with a rule that refuses reads of
     `x18`.
   - Entry into the nucleus, which the main theorems leave out.
4. **Grow the whitelist and the nucleus's services** until a static C
   program runs, then threads and signals, then the shim and the Sentry.
   C programs run, also with a C library (musl, linked statically):
   `printf`, `qsort`, the string functions. For that the whitelist grew
   from 16 to 32 encodings, which is the integer arithmetic of arm64 in
   64-bit and 32-bit forms and the branch on one bit. Each entry went
   through the rules, the arm64 proof, the Rust checker and its proof.
   Everything else is the translator's work, with no new trusted code:
   - Addressing modes, pairs and loads that sign-extend are built from the
     one addressing mode and the arithmetic on the whitelist.
   - The SIMD and floating-point registers live in the tenant's memory.
     The instructions that only move them are emulated with copies. This
     keeps all of SIMD off the whitelist for now, at a cost in speed.
   - The thread pointer (`tpidr_el0`) is a slot in the tenant's memory.
   - Exclusive loads and stores are plain ones while there is one thread.
     With more threads the store goes through only if no other thread had
     its turn since the load (2026-11-26).

   Memory from the system (`brk`, `mmap`, `munmap`, `mprotect`) works, so
   `malloc` does. The gate has two more methods, `map` and `unmap`. They
   are the first that change permissions. Proven of the Rust code: they
   reach the host layer only with a range of the tenant's region
   (`map_spec`, `unmap_spec`), and whatever untrusted code calls, no byte
   and no permission outside the region and the code cache changes
   (`calls_keep`). The sandbox theorem allows the nucleus to change the
   region in any way between two steps of the tenant (`Move.region`), so
   the invariant does not depend on what memory the tenant has. Assumed of
   the host layer: mapping a range of the region changes nothing outside
   it. It maps whole pages at a fixed address over its own reservation,
   never executable. Which addresses the guest gets is decided by the
   untrusted supervisor.

   Go programs run: the Go runtime with its threads, garbage collector and
   timers. What that took, and what was decided on the way:
   - **Guest threads on one host thread** (the open question above,
     decided). The stubs around each entry into the nucleus leave the whole
     guest thread in the tenant's memory: registers, stack pointer, flags.
     The supervisor switches threads by copying that block. For the flags
     the whitelist got two entries, `mrs` and `msr` of `nzcv`, with their
     proofs; nothing else in the proven crate changed.
   - **Time is the guest's own.** A count that moves with each entry into
     the nucleus and jumps ahead when every thread waits. With that and the
     one host thread, two runs of a program make the same system calls in
     the same order (a test checks it). Real time has to come through the
     gate later, as a mode.
   - **Floating point and SIMD are emulated by the supervisor,** one trip
     through the nucleus for each instruction. No new trusted code, and
     slow. Which of them go onto the whitelist is to be decided by
     measurement, instruction by instruction.
   - **The 4 GiB region is enough for the Go runtime** in these programs:
     its reservations of address space fit, because address space without
     memory costs nothing here.
   - The guest is told the CPU has no newer atomic instructions and no
     AES, so the runtime takes its portable paths.

   - **Signals that are sent are delivered** when their thread next has
     its turn, with Linux's frame on the thread's stack. Go preempts with
     them. All of it is in the untrusted supervisor.

   - **A fault is a signal for the guest.** The trusted fault handler
     does one thing more than before: it may send the faulted thread, with
     its registers as they were, to an address that the gate's `resume`
     gave, in place of the way out. That address is a stub of translated
     code, which saves the guest's registers and enters the nucleus as any
     block does. Everything else is untrusted: the supervisor maps the
     faulting address in the code cache back to the guest instruction and
     builds the signal frame. The whole-run theorem has the new move
     (`Move.refault`): a stopped state with the pc set to a gate-approved
     address satisfies the invariant again, because a fault changes none
     of the registers the sandbox relies on. Go's nil-pointer panics work
     with this.

   - **A faulting instruction can run again.** At a fault the guest's
     registers are as they were before the instruction, for every form of
     load and store, and a jump to where no memory is counts as a fault
     of the instruction there. A handler that maps the page and returns
     makes the instruction run again. This is what a kernel in the sandbox
     needs to give memory on demand, and the first step of
     [PLATFORM.md](PLATFORM.md). Translations are dropped when their
     memory is unmapped or mapped anew.

   - **Memory at more than one place.** The gate has two more methods:
     `new_object` makes memory without an address, and `map_object` gives
     it addresses, in the tenant's region only (`map_object_spec`), to
     read or to read and write. With them the supervisor does Linux's
     `memfd_create` and a shared `mmap`. Second step of
     [PLATFORM.md](PLATFORM.md). On macOS a memory object is POSIX shared
     memory without a name.

   - **A kernel in the sandbox runs applications.** A tenant can have
     several sandboxes, each set up by the same proven `setup`, which
     asks the proven `apart` that they share no memory. A kernel in
     the first one gets the others with six calls: a sandbox, memory
     objects mapped into it, and a thread of its own that goes on there
     until the application makes a system call or faults. Sandboxed code
     gets from one sandbox to another only through the host. The theorem
     about a run holds for each run of such a tenant (`again`, `grow`,
     `handling_keep`). Third step of [PLATFORM.md](PLATFORM.md); what is
     left is gVisor's side.

   - **Containers start from images.** `keep run IMAGE [COMMAND]` starts
     a container from a Docker image as `docker save` writes it. The image
     is the one file of the host a tenant gets, to read, through a new
     method of the gate (`read_image`). The container's kernel is our own
     start-up program around gVisor's kernel, not gVisor's `runsc`: it
     unpacks the image into memory and starts its command. Unmodified
     images of Docker's registry run: `hello-world`, Alpine, busybox.

   - **A container can have a directory of the host.** No path crosses
     the gate: a file call takes a handle for an open directory and one
     name in it, and the host layer opens nothing through a symbolic
     link. So a tenant stays in the directory by how the calls are made,
     not by a check of paths. That the memory of a call is in the
     tenant's region is proven; the calls themselves are trusted code.
     For now the directory is copied in at the start and written back at
     the end.

   - **A container's network is sockets of the host, not packets.** The
     host makes connections for a container, one call each, and decides
     for each address whether it does. A container's packets never leave
     the sandbox: gVisor's network stack in the container's kernel talks
     to a second stack beside it, which ends every connection there and
     asks the host for one in its place. So `keep` stays an ordinary
     program (packets would need root or an entitlement of Apple's), and
     the trusted code for the network is a table of sockets and a rule
     about addresses, about 440 lines, not a network stack. The price is
     that every byte passes two stacks inside the sandbox, and that a
     container cannot do what needs packets: echo requests, raw sockets.
     Outgoing connections are allowed by default, to anything but this
     machine's own loopback, because images expect a network; incoming
     ones only on ports that were named, and those on the loopback
     unless an address is given.

   - **A container has a terminal, and signals reach it.** The terminal
     is a pseudo-terminal of gVisor's kernel, not the host's: what a
     terminal does with lines and keys is a lot of code, and this way it
     is the container's own, inside the sandbox. The host only stops its
     own handling of the terminal while the container runs, passes bytes
     on, and tells the terminal's size. A signal for `keep` becomes a
     signal for the program in the sandbox. The container's kernel, which
     is that program, passes it on to the container's first process. So
     that a container that does not answer can still be ended, the second
     such signal ends `keep` in the signal handler itself. The other way,
     which gVisor's own `runsc` goes, is to give the container the
     host's terminal and to translate every question about it; that
     would put the host's terminal code in reach of the container.

   - **A container has streams, time and random numbers.** Its standard
     input, output and error are those of `keep`, as it reads and writes.
     Its clock is the host's, and when every thread waits the host waits
     with them. Its random bytes are the host's. All through new methods
     of the gate. The guest's own time and fixed random bytes stay as a
     mode (`--repeatable`), for tests and for looking into a run that
     went wrong: the hang of gVisor's kernel was found that way.

   - **gVisor's kernel runs programs.** With a platform package in
     gVisor's source (`gvisor/`), gVisor's kernel runs static programs in
     further sandboxes: C and Go programs print under it what they print
     alone, and faults and signals reach them. A small boot program
     stands in for `runsc`'s, which needs a container's description, a
     control socket and file systems that are not there yet.

   - **The gVisor Sentry starts.** The Sentry of gVisor (its `go` branch,
     compiled with the Go of the Nix shell, 48 MB) loads into the 4 GiB
     region and gets through its start-up: the Go runtime and the
     initialisation of all its packages. `sentry --version` and
     `sentry help boot` run. What it needed on the way, each a small change
     in the untrusted parts:
     - It asks how large the host's address space is, and accepts 2^39,
       2^48 or 2^52 bytes. The guest is told 2^39; memory is to be had in
       the first 4 GiB only. This is an answer to the probe, not a
       solution: the platforms that use the number are the host-specific
       ones, which a platform for the nucleus replaces.
     - It accepts host pages of 4 KiB and 64 KiB, and macOS has 16 KiB.
       The guest is told 64 KiB, a multiple of the host's.
     - It reads registers that describe the CPU, which Linux answers for a
       program, and the timer's counter.
     - It reads `/proc/sys/vm/mmap_min_addr` and makes a pipe. The
       supervisor has a small built-in table of such files.
     - Arguments and an environment for the program.

   What starting a container needs beyond that, none of it there yet:
   - A platform: the part of the Sentry that runs application code. The
     ones gVisor has (systrap, KVM, ptrace) use host facilities that do
     not exist here. A platform for the nucleus runs the application in
     another region and comes back for its system calls and faults. This
     is new Go code inside gVisor and a second sandbox. The design is
     [PLATFORM.md](PLATFORM.md), agreed on 2026-11-20.
   - The container's description and file system. The Sentry gets its
     configuration, a control socket and its file systems as descriptors
     from the process that starts it, and files from a second process (the
     gofer). Here they have to come from the supervisor or through the
     gate.
   - Files of `/proc` it looked for and did without: `cpuinfo`,
     `self/auxv`, `self/cgroup`, `self/status`.

   Open:
   - Real time and real randomness, through the gate.
   - Files and the network.
   - Speed: every block ends in the nucleus, and every floating-point
     instruction goes there.
5. **The entry code at machine-code level.** Done for the first entry and
   for an entry and back.
   `sfi-arm64/SfiArm64/Entry.lean` runs the entry slot and the 10
   instructions of entry code on the engine's semantics, and
   `gate_entry_inv` joins that with the gate's proof: from a state that
   satisfies the invariant at the entry slot, the machine reaches the
   handler, and when the handler returns the address the gate gave, the
   machine reaches that address in a state that satisfies the invariant
   again. Tests check that the binary has the words the proof is about.
   Assumed of the handler: it calls the gate and nothing else, and it keeps
   to the host's calling convention (`sp` and `x25` to `x28` kept, return
   to the caller). `gate_start_inv` does the same for the first entry: the
   8 instructions of start code, run with the values of the gate's
   `start`, reach a state that satisfies the invariant. Two choices keep
   these proofs small:
   - The handler's address is a word on the entry code's page, not on the
     stack. That page cannot be written, so nothing has to be proven about
     who may have changed the address.
   - The start code gets its values in registers and touches no memory.
   The rest followed, and the hand-written assembly is gone:
   - **The memory setup is proven Rust.** `Gate::setup` reserves the region
     and the code cache through the host layer, checks where the host put
     them, and writes the nucleus's page from a constant of the crate: the
     entry code, the way out, the prologue and the start code, 45 words.
     `setup_spec` proves that memory is then as the run theorems assume,
     and `page_words` that the Rust constant holds the words the
     machine-code proofs are about. Before, the words came from an
     assembler through a linker, and a test compared them with the proofs;
     an optimised build showed how that can go wrong.
   - **The way out and the prologue are proven** on the engine
     (`exit_run`, `enter_run`, `leave_run`): the host's registers are saved
     at the call and are back at the return.
   - **The fault path** is a move of the run theorem: a thread that
     stopped in sandboxed code continues at the way out. The decision
     whether a pc is one of the code cache is the proven `in_code`. The
     signal handler around it stays trusted.
   - **One theorem about a whole run** (`keep_run`). A run is any sequence
     of machine steps on the nucleus's page and in the code cache, calls of
     the handler through the gate, faults, and the host overwriting `x18`
     while sandboxed code runs. Every state of every run is in sandboxed
     code with the invariant, stopped there, at the handler, back in the
     host with its registers, or on the nucleus's page on the way to one of
     these. The proof uses that the engine's step is deterministic where no
     entry point is hooked: a state inside a stretch of the nucleus's code
     is described by the milestone it runs to, not by an invariant of its
     own.
   Open:
   - `x18` overwritten while the nucleus's own 45 instructions run. They
     do not name `x18`; the theorem does not have that move there.
   - The handler's and the fault handler's own memory is not in the model.
   - A theorem about reads.
6. **Revise the model and the core** for user space, as listed above, and
   route the call contract (`contract/`) into the core.
7. **The other hosts:** Linux on arm64 next, then Windows on Arm, which
   needs a machine to test on.

Where this stands: the prototype runs, and one theorem covers a whole run of
it. Every instruction it executes in the sandbox has passed a proven
checker, through a proven gate, and the nucleus's own instructions are
proven on the engine. What is still trusted is the Arm64 engine's model of
the CPU, the host layer with the host's system calls behind it, three short
pieces of Rust in `keep/` (the handler, the call of the prologue, the fault
handler), and the Rust compiler with Aeneas.
