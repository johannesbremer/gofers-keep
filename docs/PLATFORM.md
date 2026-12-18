# A platform for the nucleus

Design of 2026-11-20. The five decisions below were agreed that day, as
recommended. The [order of work](#order-of-work) is done as far as it was
planned: containers start from unmodified images. What a container still
lacks is listed there. Where it says how gVisor
works, that is from reading the source of its `go` branch (commit
`6010e08`), not from running it.

On words: the aim is to start a container from an image. gVisor's own
names for the pieces (`runsc`, its `boot` command, the Sentry) appear here
only where the text is about gVisor's code.

## What a platform is

The Sentry is a Linux kernel written in Go. It does not run application code
itself; a *platform* does that for it. The interface
(`pkg/sentry/platform/platform.go`) comes down to three things:

- **An address space** for each application process. The Sentry fills it
  page by page: `MapFile(addr, file, range, access)` and `Unmap(addr, len)`.
- **Switch.** `Switch(address space, registers)` runs application code with
  these registers until it makes a system call, faults, or is interrupted,
  and gives the registers back with the reason.
- **Interrupt.** Another thread of the Sentry can make a running `Switch`
  come back early.

gVisor's own platforms (systrap, KVM, ptrace) do this with Linux processes
or a virtual machine. Here an address space is a second sandbox, and
`Switch` is a trip through the nucleus.

## The proposal in short

```
 one host process, one host thread
 ┌──────────────────────┐  ┌──────────────────────┐  ┌───────────────
 │ sandbox 0: Sentry    │  │ sandbox 1: process A │  │ sandbox 2: ...
 │  region (4 GiB)      │  │  region (4 GiB)      │  │
 │   memory file ───────┼──┼─▶ the same pages     │  │
 │  code cache          │  │  code cache          │  │
 │  nucleus's page      │  │  nucleus's page      │  │
 └──────────────────────┘  └──────────────────────┘  └───────────────
   supervisor (untrusted): threads, switching, who gets which call
   gate (proven): one per sandbox; install, map, start, resume
```

- Each address space of the Sentry is a sandbox of its own: a region, a
  code cache and a nucleus's page, set up by the proven `Gate::setup` as
  the first one is today.
- Application code is translated, checked and installed exactly like the
  Sentry's code. No instruction of an application runs unchecked.
- An application's system call enters the nucleus as any system call does.
  The supervisor does not serve it. It leaves the application's sandbox and
  goes on in the Sentry's, where `Switch` returns.
- The Sentry keeps all application memory in one *memory file* and maps its
  pages into the application. So the same host memory is mapped in two
  regions. This is the one thing that is new for the proofs.

## Decisions for you

1. **Memory shared between sandboxes.** gVisor cannot do without it: the
   Sentry reads and writes application memory through its own mapping of
   the memory file, and copy-on-write after `fork` maps one page into two
   applications. I propose to allow it under one rule: shared memory is
   mapped only by the gate, and only into regions, never into a code cache,
   the nucleus's page or anything of the host. The proofs' machine has no
   shared memory; what that costs is under [Proofs](#proofs).
2. **One host thread for the whole container,** Sentry and applications
   together. This is the thread model we have, carried over. It keeps runs
   repeatable, and it is what makes shared memory fit the proofs' machine:
   only one sandbox runs at a time. The cost stays: no parallelism.
3. **Regions stay at 4 GiB for the first container.** Then each application
   has 4 GiB of address space, and all applications of a container together
   have roughly 2 GiB of memory, because the Sentry maps the whole memory
   file into its own 4 GiB, in pieces of 1 GiB. gVisor's layout of an
   application's address space needs a patch for so small a space (see
   [The patch to gVisor](#the-patch-to-gvisor)). The other way is larger
   regions first: a new guard, and the checker and its proofs again. I
   recommend 4 GiB now and larger regions as a step of its own.
4. **Applications see pages of 64 KiB on macOS.** gVisor takes the page
   size from its host and accepts 4 KiB and 64 KiB. macOS has 16 KiB, so we
   say 64 KiB, and the applications inherit it. Most arm64 Linux software
   runs with 64 KiB pages; some does not. The other way is to teach gVisor
   16 KiB pages, a larger patch. I recommend 64 KiB now.
5. **A pinned, patched gVisor in the repository's build.** So far I compile
   gVisor by hand in a scratch directory, and no test in the repository
   covers it. For the platform I propose: a pinned commit of the `go`
   branch, fetched by Nix; our changes as patch files in this repository;
   built with the Go of the Nix shell; the binary run only inside the
   sandbox. This replaces the earlier rule for gVisor ("read it, don't
   build or run anything from it"). The clone in `~/src/gvisor` stays
   untouched.

## How it works

### Sandboxes

`NewAddressSpace` makes a sandbox, `Release` gives it back. The supervisor
cannot set one up, and none is set up while sandboxed code is under way:
the supervisor asks, the handler leaves the sandbox, the host sets up the
new one, and the kernel's call is made again. So the set of sandboxes is
fixed during every run, which the proofs use. A sandbox that
was given back is kept and used again: its region is unmapped, its table of
translated blocks is dropped, and new code overwrites the old in the code
cache. That is safe without a new rule, because every instruction in a code
cache is safe on its own, and the one host thread is not in that cache at
the time.

Each sandbox takes about 20 GiB of address space (4 GiB region, 16 GiB code
cache), none of it memory until used.

The context block and the signal trampoline stay where they are, at guest
address `0x4000` of each region. The Sentry is told that application
addresses start at 64 KiB, as on Linux, so it never maps over them.

### Memory

A *memory object* is host memory without an address: on Linux a memfd, on
macOS POSIX shared memory whose name is taken away at once. The gate has
(since step 2) an operation to make one, `new_object`, and this one:

```
map_object(addr, len, object, offset, writable)
```

It maps a range of an object at a range of the gate's own region, readable
or readable and writable, never executable. It is the only way an object
gets an address.

Two users:

- **The Sentry's memory file.** The Sentry makes it with `memfd_create`,
  grows it, maps it shared into its own region, and gives pages back with
  `fallocate`. These are system calls of the Sentry that the supervisor
  serves with memory objects (done in step 2). Pages cannot be given back
  on macOS; `fallocate` refuses, and gVisor then writes zeros itself.
- **`MapFile`.** The platform passes the file's descriptor, the offset and
  the access on to the supervisor, which calls `map_object` on the
  application's gate. This is what gVisor's ptrace platform does with
  `mmap` in the application's process.

Access matters here for the first time. gVisor maps a page read-only to
find out about the first write to it (copy-on-write), so a read-only page
has to fault on a store.

### Running application code

The Sentry reaches the supervisor by system calls with numbers Linux does
not use. Proposed:

| Call | Does |
|---|---|
| `space_new()` | A sandbox for an address space. Returns its number |
| `space_free(space)` | Gives it back |
| `space_map(space, addr, len, fd, offset, access)` | `MapFile` |
| `space_unmap(space, addr, len)` | `Unmap` |
| `switch(space, context, state)` | Runs the registers in `state` in the sandbox. Writes them back with the reason: system call, fault (address, kind of access), interrupted, instruction not supported |
| `interrupt(context)` | The next or the running `switch` of this context comes back |

Their numbers are `0x4B00` to `0x4B05`, and `supervisor/src/platform.rs`
says what each takes and returns.

`state` is a block in the Sentry's memory: `x0` to `x30`, stack pointer,
program counter, flags, thread pointer, and the SIMD registers. The
supervisor copies it into the application's context block and back, through
the two gates. That is about 100 words each way; gVisor's interface has
hooks to copy less (`PullFullState`), for later.

A switch between sandboxes goes through the host: the handler of the one
sandbox returns "leave", the way out restores the host's registers, and the
host enters the other sandbox through its prologue. No sandbox ever jumps
into another. Each of these pieces is machine code that is already proven.

### Threads

The supervisor's guest threads are the Sentry's threads. A thread that
called `switch` goes on in the application's sandbox; for the scheduler it
is still the same thread. When its turn ends there, its application
registers are put aside like any thread's, and another thread runs,
wherever that one is.

`interrupt` needs no host signal. With one host thread, the context to be
interrupted is not running at that moment. The supervisor notes the
request, and the context's thread returns from `switch` when it next gets
its turn. Asking and switching cannot race, because the supervisor does one
thing at a time.

A signal for a Sentry thread that is in an application makes `switch`
return early, and the Sentry calls it again after its handler.

### Faults

A fault in application code arrives as it does today: the fault handler
sends the thread to the fault stub, and the supervisor finds the guest
instruction. Then, in place of building a signal frame, it returns from
`switch` with the address and the kind of access. The Sentry maps the page
and switches back.

Two things have to be better than they are:

- **Exact registers.** After the Sentry has mapped the page, the
  instruction runs again. So at a fault the guest's registers must be as
  they were before the instruction, in every case. (Done in step 1; they
  were not for a pair of loads whose second one faults, for example.) The
  rule for the translator: within the code for one guest instruction, every
  load that can fault comes before any change to a guest register. gVisor
  relies on the same thing for itself: its copy routines touch application
  memory and recover from a fault in a signal handler that rewrites the
  registers.
- **Kind of access.** Read, write or execute. The supervisor can tell from
  the translated instruction that faulted; no new trusted code.

The supervisor's own accesses to guest memory (emulated floating-point
loads and stores) must report a fault in the same way.

### Code

- **Execute permission.** The Sentry maps pages on demand, so a jump often
  goes to a page that is not there yet. The translator then cannot read the
  code; the supervisor reports an execute fault, the Sentry maps the page,
  and the jump is tried again. The supervisor also keeps the access each
  `MapFile` gave and translates only from pages that are executable. The
  host never executes region memory in any case; this is about the
  application seeing Linux's behaviour.
- **Code that changes.** When `MapFile` or `Unmap` touches pages that code
  was translated from, the translations are dropped. Before code is
  translated from a page that is mapped writable, the supervisor maps the
  page read-only; the first store faults, the supervisor drops the
  translations and makes the page writable again, without the Sentry
  noticing. Not caught: the Sentry writing into application code through
  its own mapping (a `read` into a code page, `ptrace`). Mistakes here make
  an application run stale code; they do not affect confinement.
- **`fork` translates again.** The child is a new sandbox with an empty
  code cache. Copying a cache through the gate is a later optimisation.

## What changes where

| Part | Change | Trust |
|---|---|---|
| gVisor | A platform package, a layout for a 4 GiB address space, registration | Untrusted, sandboxed |
| `supervisor/` | Memory objects and the memfd calls; the six calls above; a thread can be in an application; faults and system calls of an application go to the Sentry; execute permission, dropped translations | Untrusted, safe Rust, no standard library |
| `translator/` | Restartable code for every guest instruction | Untrusted |
| `checker/src/gate.rs` | `map_object`, and the host operations behind it (make, grow, give back, map) | Proven |
| `keep/` host layer | Memory objects on macOS | Trusted, assumed to do what the gate asked |
| `keep/` glue | Several sandboxes; a loop that enters the one the supervisor names; the fault handler checks the program counter against the sandbox that was entered | Trusted, grows by a few lines |
| The checker and the nucleus's 45 instructions | None | Proven |

## Proofs

What exists says, for one sandbox: from the setup to the return to the
host, the machine is in confined sandboxed code, in the nucleus's 45
instructions, or in the handler (`keep_run`); and whatever untrusted code
calls on the gate, nothing outside the region and the code cache changes
(`calls_keep`).

What has to be added, in this order, each before the feature that needs it:

1. **`map_object`.** Done (`map_object_spec`, `calls_keep`). As for
   `map`: it reaches the host layer only
   with a range of the gate's region, and the invariant holds afterwards.
   Assumed of the host layer: mapping an object changes the range and
   nothing else, and an object is mapped nowhere but through the gate.
2. **Entering again.** Done (`again`). A run ends at the return to the
   host. When it is there, every sandbox of the tenant is set up
   (`Good.done_setup`), and a run from the prologue of any of them is good
   again. Assumed: the host changes no byte in between that the set-up of
   a sandbox rests on.
3. **Sandboxes do not disturb each other.** Done. While a run is in one
   sandbox, the others stay set up: under its instructions (they change
   its own region only), under the nucleus's instructions (they change the
   nucleus's stack only), and when the handler calls the gates of any of
   them (`handling_keep`). This needs the sandboxes to lie apart. The
   proven `apart` decides that (`apart_spec`), and the gate's `setup`
   asks it for every sandbox that the tenant's account has noted, before
   it gives a gate (`grow_apart`, since 2026-12-01; before that the host
   asked, in three lines that were assumed). A new sandbox is set up by
   the same proven `setup`, which changes no byte outside the new sandbox
   (`grow`).
4. **One theorem about a container.** Done as the three theorems above
   with the theorem about one run: every run of a tenant with several
   sandboxes is good, one after another. And nothing outside the tenant
   changes (`Good.kept`): whenever the machine is in sandboxed code, at
   the handler or back in the host, every byte that is no byte of a
   sandbox of the tenant and not one of the 176 bytes of the nucleus's
   stack is as it was at the call of the prologue.

   One thing is still not said: the same for the states in the middle of
   a stretch of the nucleus's own 45 instructions. There is no reason in
   principle. The proofs of those stretches say what holds at the end of
   each, not after each instruction, and the instructions store to the
   nucleus's stack only. To say it, each of those proofs has to carry the
   statement through its steps.

**Shared memory and the model.** The Arm64 engine's memory is one array of
bytes; a store changes one place. With an object mapped twice, a store
changes two. The argument I intend to make formal:

- The invariant does not depend on what is in a region. The theorem about
  sandboxed code already lets the nucleus change a region in any way
  between two steps (`Move.region` in `sfi-arm64/SfiArm64/Run.lean`).
- So a step of the real machine can be taken as a step of the model,
  followed by a change inside regions. Every run of the real machine is
  then a run the theorem covers.
- The whole-run theorem (`keep_run`) has that move since step 2
  (`Move.share`): while sandboxed code runs, bytes of the region may
  change in any way. Before, a region changed only while the handler
  ran.
- This holds as long as shared memory appears only inside regions. That is
  proven for the gate (item 1) and assumed of the host layer.

The assumption about the machine gets wider by this: "the model's step, or
the model's step and a change inside regions". It stays an assumption, as
the model itself is.

**What the theorems will not say.** That an application cannot reach the
Sentry. An application's code is confined to its own region, proven. What
is in that region, and that its system calls go to the Sentry and nowhere
else, is the supervisor's work, untrusted and tested. A bug there lets an
application harm its own container. It does not let anything leave the
container.

## The patch to gVisor

- **The platform package,** `pkg/sentry/platform/keep`: the interface above
  on top of the six calls. Written: about 250 lines, in
  `gvisor/overlay/`. ptrace's, which manages Linux processes, is about
  2,000.
- **A layout for a small address space.** `NewMmapLayout` takes its
  constants from Linux for address spaces of 2^39 bytes and more. With
  64 KiB pages the random offsets for `mmap` and the stack are larger than
  4 GiB by themselves. Written: a set of constants for 4 GiB, as
  `gvisor/patches/arm64-small-address-space.patch`. Not tried with an
  application yet.
- **Registration,** one import, as a file of its own in `gvisor/overlay/`.

gVisor installs seccomp filters on itself when it boots. They mean nothing
here; the supervisor will accept and ignore them, or the patch leaves them
out.

## Order of work

Each step ends with a test in the repository, and none needs the next.

1. **Exact faults.** Done. Translator and supervisor only. Test: a C
   program whose `SIGSEGV` handler maps the missing page and returns, for
   every form of load and store and for a call into a missing page
   (`guest/musl/restart.c`). The store to a read-only page waits for
   step 2, which brings read-only memory. Found on the way: translations
   outlived their memory, so they are now dropped when it is unmapped or
   mapped anew.
2. **Memory objects.** Done. `new_object` and `map_object` with their
   proofs, the move for shared memory in the run theorem, the host layer
   on macOS, the memfd calls. Test: a program maps an object at three
   places, sees a store at all of them, and a store to a read-only place
   faults and runs again once the handler made the place writable
   (`guest/musl/shared.c`).
3. **A second sandbox.** Done. The six calls
   (`supervisor/src/platform.rs`), the loop in `keep`, the proofs 2 to 4
   above. Test: a small guest that plays the Sentry's part
   (`guest/musl/kernel.c`). It puts a tiny program into a memory object,
   maps it into a new space, switches, and sees its system calls and its
   faults come back, each fault with its kind of access. It also asks for
   its thread back, from the same thread and from another one, runs a
   second application with the first one's data to read only, and gets a
   sandbox back empty. This tests the whole platform without gVisor.
4. **gVisor.** Done as planned here.
   - Done: gVisor's source and its Go modules are pinned in `flake.nix`;
     `gvisor/` has the platform package, the layout patch and a build
     script; the Sentry built from them starts in the sandbox.
   - Done: gVisor's kernel runs programs on the platform. `keepboot`
     (`gvisor/overlay/runsc/cmd/keepboot`) is a small program inside
     gVisor's source that does what `runsc`'s boot does without the
     plumbing: it makes the platform, the memory file, the clocks and the
     kernel, puts a static program into a file system in memory, and runs
     it. Under it, assembly, C with and without musl, and Go programs
     print what they print alone; faults and signals reach the program;
     all 47 faulting instructions of `restart` run again. Tests:
     `keep/tests/sentry.rs`.
   - Done: containers start from images (`keep run IMAGE [COMMAND]`).
     The image is a Docker image as `docker save` writes it, and comes as
     one read-only file through the gate (`read_image`, proven to copy
     into the region only). The container's kernel
     (`gvisor/overlay/runsc/cmd/kernel`) is our own start-up program
     around gVisor's kernel, as decided on 2026-11-20: it unpacks the
     image into a file system in memory, mounts `/proc`, `/sys` and
     `/dev`, and starts the image's command or the one given. Three
     images of Docker's registry run unchanged: `hello-world`, Alpine
     (musl, linked at run time) and busybox (glibc). Tests:
     `keep/tests/containers.rs`.
   - Done: a container has `keep`'s standard input, output and error,
     as it reads and writes; the host's time, so that a sleep lasts as
     long as it says; and the host's random numbers. Four more methods of
     the gate, each proven: `input`, `clock`, `wait`, `random`. With
     `--repeatable` the clock and the random bytes are the container's
     own, and every run is the same.
   - Done: a container can be given one directory of the host
     (`--volume DIRECTORY:PLACE`). One more method of the gate, `file`,
     proven to keep the memory of a call in the region. The calls
     themselves are trusted code (`keep/src/files.rs`): a handle and one
     name, never a path, and nothing through a symbolic link.
   - Done: that directory is the host's files as they are (decided on
     2026-11-26; before, it was copied in and written back). It is a file
     system of the container's kernel, built on gVisor's `kernfs`
     (`gvisor/overlay/runsc/cmd/kernel/hostfs.go`, untrusted, in the
     sandbox), which keeps nothing: reads and writes go to the host, and
     every step of a path asks the host what the name is now. A file
     mapped into memory is the exception: its mapped pages are copies in
     the container's memory, written back when a program asks, closes the
     file or lets the last mapping go, and at the container's end. The
     gate did not change. The host got seven more file calls, each on a
     handle or on a handle and one name, none following a link: look at a
     name, rename, read a link, make a link, set permission bits, set the
     time of the last change, and sync. I had said one, rename; a file
     system that programs can use needed the others.
   - Done: a container that is started at a terminal has a terminal. It
     is a pseudo-terminal of gVisor's kernel, so lines, echo, the
     interrupt key and the foreground are handled inside the sandbox;
     the host passes on bytes, as they are typed and written, and takes
     its own handling of the terminal away for that time
     (`keep/src/outside.rs`, trusted). Signals for `keep` (hang-up,
     interrupt, quit, terminate, a change of the window's size) are
     signals for the program in the sandbox, as if a process had sent
     them; the container's kernel passes them on to the container's
     first process, or sets the terminal's new size. The second signal
     that asks `keep` to end ends it at once. Two more methods of the
     gate, each proven to touch no memory: `terminal`, `signals`. Tests:
     `keep/tests/terminal.rs`.
   - Done: a container is what its description says, and the image says
     what the description leaves open, put together as Docker does it:
     the entry point and the command, the environment, the directory the
     command starts in, the container's name, and the user, with the
     groups the image lists the user in. All of it in the start-up
     program, inside the sandbox; nothing in the gate or the host layer
     changed for it.
   - Done: a container has a network, as agreed on 2026-11-26. One more
     method of the gate, `net`, proven like `file` to keep the memory of
     a call in the region. The calls themselves are trusted code
     (`keep/src/net.rs`): connect to an address and a port (a stream or
     datagrams), send, receive, take a connection on a port that `keep`
     opened before the container started, say which sockets are ready.
     The host layer decides which addresses a container may reach. In
     the sandbox, the container's kernel has gVisor's own network stack,
     and a second stack in the start-up program is its gateway: it takes
     every connection the container makes, to any address, and carries
     its bytes to a socket of the host and back. No packet of the
     container reaches the host. `wait` now says what to come back for
     (input, sockets), so that a container that waits for the network
     costs no processor time.
   - Done: limits on memory and on processor time (`--memory`, `--cpus`),
     held by `keep` (decided on 2026-11-26). `keep` counts every page a
     tenant can touch, where it maps memory (`keep/src/host.rs`,
     trusted), and maps nothing beyond the limit; a tenant that asks for
     more is ended. The container's kernel is told the limit, takes
     192 MiB of it for itself, and holds the container's processes to the
     rest, so that one process is refused and not the container ended
     (`gvisor/patches/memory-file-in-small-pieces.patch`: gVisor's memory
     file grows in pieces of 16 MiB in place of 1 GiB, since what is
     mapped is what is counted, and does not grow past its part). The
     processor's share is a sleep in `keep` at the nucleus's entries.
   - Done: a second command in a running container (`keep exec`,
     decided on 2026-11-26). `keep run` makes a socket in a directory of
     the user's alone and gives it to the container as it gives a
     published port: the container's kernel takes the connections that
     come in there with the socket calls it has. `keep exec` connects,
     says what to run, and carries bytes. The container's kernel
     (`gvisor/overlay/runsc/cmd/kernel/exec.go`, in the sandbox) starts
     the process beside the others, with pipes of its own or a
     pseudo-terminal of its own, and sends back what the process writes
     and its status. The gate did not change and nothing new is proven
     or to be proven; the trusted part is who gets to the socket
     (`keep/src/os/unix_control.rs`, then `keep/src/control.rs`) and what `keep exec` makes of the answers
     (`keep/src/exec.rs`).

   - Done: a pass over what is trusted and not proven (2026-11-26):
     the host layer and `keep exec`, about 2,900 lines. Each function
     of the host layer was held against what the proofs assume of it
     (`HostOk`); two readers who had not written the code went through
     all of it with a hostile tenant in mind, one for memory and the
     limits, one for files, sockets and the way in for commands; and the
     file calls and the socket calls are now also made at random
     (`keep/tests/files_random.rs`, `net_random.rs`), and `keep exec` is
     tried against a container that sends what it likes. No way out of
     the directory, no forbidden connection and no access to memory
     outside a region was found. Found and changed:
     - The limit on memory had four ways around it. A page of translated
       code that did not fit was written and not counted. What `keep`
       keeps in its own memory for a tenant was not counted at all, and
       a tenant decides how much that is (a list of sockets to wait for
       could be as long as the tenant's memory). The limit was acted on
       at the nucleus's next entry, which a tenant's translator need not
       come to. Now all of it is counted, a list is as long as there are
       sockets, and `keep` ends at the call that would pass the limit.
     - The share of a processor was looked at every 64 entries into the
       nucleus and forgot what was used beyond a period, so entries that
       take long, or none at all, went unlimited. It is an account now,
       kept by a timer of the system.
     - The directory for the containers' sockets was checked by its path
       and then entered by its path; it is opened once and used as it is
       open. Whether a name is taken was asked by connecting to its
       socket, which the container answers or not; it is a lock now that
       `keep` holds while it lives.
     - A signal that came at the wrong moment left a byte in the pipe
       that ends waits, and every wait ended at once from then on.
     - `keep` held two references to the tenant at once while sandboxed
       code ran, which Rust does not allow, whatever the compiler makes
       of it today.
     - Smaller: the terminal was left as the container had it when
       `keep` ended on a fault or a panic of its own; removing a file
       that may not be removed said "not a directory"; opening a pipe of
       the host's was tried before it was refused; the container could
       change the permission bits of its directory itself; names of
       shared memory could be guessed.
     - `keep exec` against a container played by a test found a fault
       of the day before: when the command was over while `keep exec`
       was still sending it input, the send that failed was taken for
       the end of the container, and the status that was waiting to be
       read was not read. About one run in three in the unoptimised
       build.
     - The calls at random found one thing no reader had: macOS reads a
       path that ends in `..namedfork/rsrc` as another part of the file
       before it, so a file `rsrc` in a directory `..namedfork`, which
       the calls could make by handle and name, is reached by no path:
       no program of the host could even remove it. The name is refused
       now.
     Left as it is, and said in the README: a container reaches services
     of this machine that listen on all its addresses; what macOS keeps
     for the process is outside the limit on memory.
     Afterwards (the same day): what a container makes or writes in its
     directory gets macOS's quarantine mark; and what the readers had
     called more than is needed went: two copies of the table of error
     numbers, a second way of asking whether a socket is ready, the
     branch of the signal handler that reported a hung container's
     threads, and a socket option that was there for speed.
     The two decisions of the host layer went into the proven crate
     (`checker/src/policy.rs`): what one name of a file is, and where a
     tenant may connect. Each is proven to say yes for exactly what the
     README says (`refinement/CheckerProof/Policy.lean`, `one_name_spec`
     and `may_connect_spec`), tested at its edges on the compiled code,
     and 20 mutants of them fail both. That the host layer asks before
     it acts was the host layer's then. Since 2026-12-01 the gate asks:
     see "The gate asks" below.
     The count of a tenant's memory went into the gate
     (`checker/src/account.rs`, `checker/src/gate.rs`): the gate notes
     which pages of a region are the tenant's own, counts memory objects
     and code memory up to their highest page, and takes from one account
     of the tenant, which the host layer keeps and hands to it. Proven of
     the Rust code: what each of the five methods that count takes and
     gives back, that the others leave the count alone, and that no
     calls in any order pass the limit (`calls_account`). Assumed: that
     the host layer keeps the account (`AccountKept`). The host layer
     lost its counting, about 100 lines; it still ends the container when
     the gate says the limit would be passed, and counts what `keep`
     takes from the system for itself.
   - Done: ten of Docker's official images do what they are for
     (2026-11-27, [IMAGES.md](IMAGES.md)), and containers are several
     times faster. Asked for on 2026-11-26: speed and the popular images,
     with no guarantee of the proofs weakened. Nothing in the proven
     crate, the proofs or their assumptions changed for it.
     - The images found bugs that the three small test images had not:
       layers that replace or remove files, standard streams of no kind,
       files with the wrong times, many instructions that were not
       emulated, and code that a program rewrites.
     - A profile of a Python loop showed 3% of the time in translated
       code: every jump from one block to another entered the nucleus,
       and at every entry the host's clock was read with a slow call and
       a waiting thread of the container's kernel was woken to ask the
       host about its sockets. Now blocks jump to each other: where the
       target is known when a block is translated, the exit is replaced
       by a jump (and put back when the target is forgotten); for a jump
       through a register, translated code looks in a table that the
       supervisor fills. A block counts down before it runs, so that a
       thread still gives up its turn. `python:3.12-slim` prints a line in
       0.7 s where it took 9.6 s, and `keep`'s own container tests take
       8 s where they took 40 s.
     - What is slow still: every floating-point and SIMD instruction
       enters the nucleus, and an image is unpacked into memory at every
       start. The first needs these instructions on the checker's
       whitelist, with proofs against the engine, which models them; the
       second a file system that reads the image where it lies.
   - Done: floating point and SIMD on the checker's whitelist, with
     proofs, and seven more images (2026-11-27). 28 encodings more: scalar
     floating point, moves and conversions between general and SIMD
     registers, the integer instructions on vectors, AES, SHA-1, SHA-256,
     SHA-512, SHA-3, polynomial multiplication, table lookup.
     - Proven (`sfi-arm64/SfiArm64/Vector.lean`): for each, every step of
       the engine on an accepted word leaves memory, `sp` and every
       general-purpose register but the one the rules are told of as they
       were, and moves on; so the engine executes every accepted word.
       The checker's conditions are those under which the engine
       executes the word: an instruction the engine does not model
       (floating point on vectors, multiplications by a lane, the scalar
       forms of vector instructions, half precision) is refused even
       where a CPU runs it. The proofs go down the engine's semantics to a
       condition on the fields of the word, and decide that over all their
       values. Rust against Lean in `refinement/CheckerProof/VectorDecode.lean`.
       Mutants: 21 for the rules, 5 for the Rust checker, all fail.
     - The guest's SIMD registers are the machine's while translated code
       runs. `handler_entry` moves them to the context block before the
       handler runs and back after it. That is a write of the host into
       the tenant's region that is no call of a gate, so the whole-run
       theorem's assumption about the handler got a case for it
       (`Handling.region`): a wider assumption, and the theorem still holds.
     - Then a profile showed a quarter of a start in writing translated
       code: each word was flushed from the instruction cache by itself.
       It is flushed once now, before sandboxed code runs again. What was
       emulated most went into the translator: structure loads and stores
       (`ld1`, `st1`, `ld2r` to `ld4r`), the timer (a slot of the context
       block the supervisor writes), the scalar forms of vector
       instructions (through general-purpose registers), multiplications
       by a lane (with a borrowed SIMD register), `dc zva` (eight stores).
       Start-up of the ten images is two to three times faster than in the
       morning.
     - Seven more images: `perl`, `ruby`, `php`, `eclipse-temurin` (Java,
       with `-XX:-UseCompressedClassPointers`; it needed `dc zva` and
       multiplications by a lane), `golang` (compiling, slow), `caddy`,
       `registry`.
     - CRC32 on the whitelist too, with its proof. The table of jumps has
       2048 places (it had 512), which took `go build` from 37 s to 28 s;
       the context block ends at 64 KiB, where programs start. The
       translator does exclusive pairs (`ldxp`, `stxp`) and the atomic
       instructions of ARMv8.1 (`cas`, `ldadd`, `ldclr`, `ldeor`, `ldset`,
       `swp`) with loads and stores, atomic because a container's threads
       change turns only in the nucleus. The container's kernel ran out of
       address space for its `mmap` with MongoDB's two processes; the
       arena takes the space `brk` has not used when it is full.
     - Seven more images: `mongo`, `haproxy`, `eclipse-mosquitto`, `nats`,
       `traefik`, `tomcat`, `rabbitmq`. Then thirteen more, of which
       eleven work (`influxdb`, `couchdb`, `zookeeper`, `solr`, `neo4j`,
       `varnish`, `wordpress`, `cassandra`, `elasticsearch`, `adminer`,
       `rust`); `gcc` and `ghost` do not fit into memory while they are
       unpacked. Elasticsearch found that the code cache outgrew the
       reach of `b`; it now starts again from its front before that.
       `KERNEL_STRACE=1` shows the applications' system calls.
     - The image is read where it lies (`overlay/pkg/sentry/fsimpl/imagefs`):
       the container's kernel makes the tree of the layers' files from
       their tar headers, reads a file's bytes from the image when they
       are asked for, and copies a file into memory only when it is
       mapped; gVisor's overlay has what the container writes in memory
       above it. `gcc` and `ghost` run now; all thirty-seven images do.
   - Done: the Java servers start in half the time or less (2026-11-30,
     [IMAGES.md](IMAGES.md)). A profile counted the entries into the
     nucleus: most were jumps through a register that the table of 2048
     places did not hold, and turns of 256 blocks that had run out.
     - The table of jumps is the last megabyte of a sandbox's region,
       65536 places, so a kernel in the sandbox can map up to
       0xFFF00000 for its applications (`MaxUserAddress`). Only jumps
       through a register fill it; they have a stub of their own.
     - A turn is 4096 counted jumps. A block has no code before its
       first instruction; a jump that does not go forward and a jump
       through a register take one off the count. The scheduler counts
       an entry and every 64 counted jumps before it as a step, and its
       slices and the clock of a program by itself go by steps.
     - A block remembers the instruction words it was made from. Where
       code may have changed (`ic ivau`, a page mapped anew), a block
       whose words are as they were stays.
     - imagefs fills a mapped file a megabyte at a time (gVisor's
       `fsutil.FileRangeSet`), and the index of an image is read through
       a buffer of 16 KiB.
     - `KEEP_COUNTS=1` says how often the nucleus was entered and what
       for, how many blocks were translated, and how many words the
       guest's instructions became (3.9 for one, on average, most of
       them the ways out of a block that are not taken).
     - Not done: translated code itself. It takes 1.4 to 1.9 times
       native in C, more where the guest uses the registers that are the
       sandbox's own.
   - Done: the gate asks (2026-12-01). Three checks were proven
     functions that trusted code in `keep/` had to call, and that it
     called them was read and not proven. Now the gate calls them, and
     that it does is a theorem.
     - Names of files. A call on the tenant's files that goes by a name
       goes through `Gate::named`, with the name as a value and not as
       memory. The gate hands the host layer no name that `one_name`
       does not accept (`named_asks`, with nothing assumed of the host
       layer). `keep/src/files.rs` decides nothing about names any more;
       its calls without a name take none.
     - Addresses. To connect goes through `Gate::connect`, with the
       address as a value. The gate has the host layer connect only
       where `may_connect` allows, by what the host layer says of the
       network and the loopback (`connect_asks`).
     - Sandboxes that lie apart. The tenant's account notes where its
       sandboxes lie. `Gate::setup` asks `apart` for the new one and
       each that is noted, and gives no gate otherwise (`setup_spec`,
       `grow_apart`). No call of a gate changes what is noted
       (`calls_account`). The three lines in `keep/` that asked are
       gone, and so is the assumption about them.
     - The supervisor takes a kernel's call apart for this
       (`supervisor/src/calls.rs`, untrusted): the kernel in the sandbox
       still makes file(op, handle, addr, len, arg) and net(...) with
       names and addresses in its memory.
     - The assumptions about the host layer are narrower for it:
       `HostOk.named` is assumed for names that are one name only, and
       `HostOk.connect` for addresses a tenant may connect to only. A
       gate that did not ask would not pass `named_spec` and
       `connect_spec`.
     - Still assumed of the host layer: that it uses as a name only
       what the gate handed it as one, connects only where the gate
       said, and hands every gate of a tenant the same account.
     - The tests of the host layer's file and socket calls go through
       the gate now (`keep/tests/tenant/mod.rs`): what they try is what
       a tenant can reach.
     - Found on the way: a `setup` that was refused for the limit of
       memory would have left its place noted. A place is noted only for
       a sandbox that is given.
   - Done: what sandboxed code reads is a theorem (2026-12-01,
     `sfi-arm64/SfiArm64/Reads.lean`). Until now the proofs said what a
     run writes and where it executes; that a load reads the region only
     was a lemma about one load.
     - Two states are alike if they are the same but for memory, and
       memory holds the same in the tenant's region and in the code
       cache. From two such states the same steps of accepted code lead
       to two such states again (`steps_alike`), also when the nucleus
       puts the same code into the code cache and the same bytes into the
       region of both in between (`run_alike`, and `rust_run_alike` with
       the Rust checker).
     - For this, every instruction on the whitelist but the loads and the
       stores is proven not to touch memory (`Quiet`): 29 theorems for the
       kinds of floating-point, vector and checksum instruction, which
       until now were known only by what they change, and one for the
       rest.
     - Not in it: the nucleus's own 45 instructions and the handler, so it
       is not joined with `keep_run`; and time.
   - Done: the model of the CPU is tried on CPUs (2026-12-01, `cpu/`,
     [README](../README.md#the-model-against-a-cpu)), as the first step
     towards Linux and Windows on arm64: CI runs it on all three.
     - It found a difference the first time it ran. A logical instruction
       with an immediate whose rotation is beyond its element is executed
       by a CPU and refused by the model; the checker accepted it. Such
       words are off the whitelist (`maskOk` in the rules, `mask_ok` in
       the checker), and `decode_agree` has no exception any more: every
       word the checker's decoder reads, the model decodes.
     - The translator takes the surplus bits of such a rotation off, which
       is the same instruction.
   - Done: the line between `keep` and the system it runs on
     (2026-12-01), for Linux and Windows on arm64 to come.
     - `keep/src/os/` is all of `keep` that names the system: its C
       library, its descriptors, its signals. One file for each system,
       with the same functions; `os/macos.rs` is the one so far, and
       `os/macos_control.rs` the way in for a second command, which is
       the system's as a whole.
     - Outside it is what is the same everywhere: which pages of a region
       a tenant has, the memory objects by number, the account
       (`host.rs`); the table of handles and what a file call writes
       (`files.rs`); the table of sockets (`net.rs`); the signals and the
       terminal as a tenant is told of them (`outside.rs`); the account of
       processor time (`limits.rs`); the messages of `keep exec`.
     - The functions of `os/` are small and say what they have to do: an
       open directory and one name in it, never a path; memory that is
       reserved, mapped fresh or taken away; a fault with the address it
       goes on at. They are what a second system has to supply, and what
       the proofs' assumptions about the host layer are about.
     - Nothing was to change in what `keep` does, and the tests are as
       they were and pass. `tools/ci.sh` fails if a file outside `os/`
       names the system.
     - CI builds and tests what knows no system on arm64 Linux and
       Windows as well: the checker, the translator, the supervisor and
       the contract (`tools/ci.sh portable`). `keep` itself built on
       macOS only then.
   - Done: `keep` runs on arm64 Linux (2026-12-02). All 76 tests of
     `keep` pass there in CI (`ubuntu-24.04-arm`, the debug build): the
     programs, the containers, the limits, the network, the terminal. It
     has run on no other Linux machine: the user's machine is a Mac.
     - `os/` is three files now. `unix.rs` is what macOS and Linux do in
       the same way, as POSIX says it, and most of what was `macos.rs`;
       `macos.rs` and `linux.rs` are what each does in its own way;
       `unix_control.rs` is the way in for a second command. Nothing
       changed on macOS, and its tests pass.
     - What Linux does in its own way, and what `linux.rs` does about it:
       - Left to choose, Linux puts memory just below 2^48, and the gate
         takes a layout only below 2^47 (`ADDR_LIMIT`): the first run in
         CI refused every sandbox. The host layer asks for addresses
         below the limit, one after the other from a random start, so
         that the system gives the address or nothing
         (`MAP_FIXED_NOREPLACE`). The gate and its proofs are as they
         were.
       - Linux has no memory that one thread switches between writing
         and running (`MAP_JIT` on macOS). Code memory is a memory file
         at two ranges of addresses: where it runs it cannot be written,
         and where it is written, an address only `linux.rs` knows, it
         cannot run. A write to an address that is no code memory ends
         `keep`.
       - A memory object is a memory file (`memfd_create`): it never has
         a name. The instruction cache is told by the program itself.
       - No mark for files from elsewhere, and a symbolic link has no
         permission bits of its own. Removing a directory as a file gives
         another error, which `os/` now names.
     - The entry assembly names a static in the words of the system's
       object files; that is the one piece of it that `os/` supplies.
     - The pinned environment has arm64 Linux, without Lean and Aeneas:
       the proofs are checked on a Mac, and they are not about the
       system. Not done on Linux: the tests of the nucleus and the
       checker's model, which ask Lean; speed. The popular images run
       there in CI since 2026-12-16, in the optimised build, with the
       runner's own Rust (docs/IMAGES.md).
     - Limits on Linux: an address space of 48 bits (below 2^40 nothing
       is asked for) and pages of 4 KiB or 16 KiB. Not tried: a kernel
       that forbids memory that runs from a memory file.
   - Done: `keep` on arm64 Windows (2026-12-02, and what was left on
     2026-12-16). Programs run there and containers start: 89 tests pass
     in CI (`windows-11-arm`, the debug build), among them Docker's
     hello-world, Alpine and BusyBox, a container that reaches a server
     and one whose port is published, the limits on memory and on
     processor time, second commands, containers in the background,
     volumes, images fetched by their names, two containers of one
     network, and a container at a console; and
     the 87 images that many people run, in the optimised build. It has
     run on no other Windows machine.
     - `os/windows.rs` shares nothing with `unix.rs`. The few types that
       the calls of every system take and give are in `os/mod.rs` now.
     - Memory. Address space is reserved as a placeholder, and a
       placeholder is replaced, as a whole only, by private memory or by
       a view of a section. So every 16 KiB of a region is by itself one
       of the three, and a call about a range goes through its pieces:
       three or four calls of the system for each 16 KiB. The container
       tests take about as long as on the other runners; nothing else
       is measured.
     - Windows counts memory when it is committed, not when it is
       touched: private memory when it is given, the bytes of a memory
       object when they first get an address. A tenant is counted by the
       gate in the same way, so the two agree.
     - Code memory is reserved, and can be run or written, never both:
       the pages of a write are writable until `code_written`. A page
       that was never written is committed, as zeros, by the fault
       handler when it is first touched, so that code memory reads as
       zeros as the proofs assume of it.
     - Faults come to a vectored exception handler, which sets the
       address the thread goes on at. `x18` is Windows's own, which is
       why tenant code never writes it.
     - Sockets are Winsock's, behind the same calls. Windows waits for
       sockets in one call and for nothing else with them: the pipe that
       wakes a wait is two sockets of this machine, and standard input
       is asked every hundredth of a second while it is waited for.
     - A share of a processor: Windows has no timer that interrupts a
       thread. A second thread looks at the processor time, and stops
       the thread that runs the tenant while the account says it has to
       wait.
     - A directory of the host for a container (`--volume`). Linux asks
       things of files that NTFS answers in another way or not at all.
       Decided with the user (2026-12-02): `keep` does what the Windows
       Subsystem for Linux does, so that the two agree about a
       directory.
       - Permission bits are kept with the file, in its extended
         attribute `$LXMOD`. A file without them is one that everyone
         may read and run.
       - A symbolic link is a reparse point of the kind `LX_SYMLINK`,
         which takes no right to make. Windows does not follow it, and
         neither does `keep`: whatever is a reparse point is never
         opened.
       - The directory has to tell names apart that differ in case
         only, and is refused until it does; a directory made in it
         does too. Characters that Windows gives a meaning of its own in
         a name are refused, and a dot or a space at the end.
       - Everything is opened from an open directory by one name, by
         the system's inner call (`NtCreateFile` with a root
         directory): Windows's ordinary calls take paths only.
       - What a tenant makes or writes gets Windows's mark for what
         came from elsewhere (`Zone.Identifier`).
       - Found by the runs: the call for a new name refuses a
         structure that is shorter than its fixed part, which a name of
         one letter made it.
     - The way in for a second command (`keep exec`, `keep ps`;
       2026-12-16). Windows has sockets with a file's name too
       (`AF_UNIX`, of Winsock). They lie in `%LOCALAPPDATA%\keep`, or
       where `KEEP_DIR` says: a directory that `keep` makes for the user
       alone, and refuses if anyone else may write to it. Where Unix
       asks for the directory's mode and owner, Windows is asked for its
       owner and its list of rights, in which only the user, the system
       and the administrators may stand. A name's lock is a file that
       nobody else may open while it is open, and that goes with its
       last handle. A socket's file does not go by itself; `keep` takes
       it away when it ends, and the next `keep` takes away those whose
       lock nobody holds (`os/windows_control.rs`).
     - Signals (2026-12-16). Windows has none. What the console tells
       every program at it counts as one: the interrupt key as SIGINT,
       the break key as SIGTERM, a window that is closed, a user who
       logs off and a machine that shuts down as SIGHUP, after which
       Windows gives a program five seconds. A window that changes its
       size comes with the keys, and is SIGWINCH.
     - A terminal of the container's own (2026-12-16). The console is
       asked to pass on every key as it is and to take the container's
       sequences as a terminal does, in UTF-8, and gets its settings
       back when `keep` ends. The keys are read as the console's own
       records of what happened and not as bytes: a read of bytes waits
       for a key after the window has changed its size.
     - The name servers of this machine, as Windows's own list says
       them.
     - Containers in the background and their end from outside
       (2026-12-18). A container in the background is a `keep` with no
       console (`DETACHED_PROCESS`); this `keep`'s own standard streams
       are marked as not to be passed on before it is started, or
       whoever reads them would wait for the container. Windows has no
       signal to end another process with, and no call that says who
       listens on a socket. So a `keep` that runs a container writes its
       process's number into a file that it holds open and that goes
       with its last handle, as its lock does, and `keep stop` ends that
       process with the system's call when the container has not ended
       by itself (`TerminateProcess`). Such a `keep` takes nothing away:
       whoever ended it takes its socket's file away.
     - Volumes (2026-12-18) are in `%LOCALAPPDATA%\keep\volumes`. A
       volume is made to tell names apart that differ in case only, by
       the call that `fsutil.exe` makes.
     - The optimised build and the popular images run there in CI
       (docs/IMAGES.md).
     - Found by the runs on Windows, since nothing of this could be
       tried on the Mac:
       - What the system says about who the user is has addresses in
         it that point into itself. It was moved, and then pointed
         nowhere: every `keep run` ended with "the system does not say
         who you are". It stays where the system wrote it.
       - Rust's `std::process::exit` is the system's end of a process
         there and makes none of the calls registered for the end, where
         on Unix it is the C library's and makes them. `keep` left its
         socket's file behind and the console's settings as the
         container had them. It ends through the C library's now
         (`os::exit`).
       - A console answers a program that asks where the cursor is, as
         a terminal does, and the pseudo-terminal of the Unix tests
         does not. BusyBox's shell asks after every prompt, and its
         reader of keys takes the answer for row 1 and column 5, where
         the first prompt of a cleared screen ends, for the start of
         another key: it drops the answer with whatever is typed in the
         next 50 ms. The tests typed that fast. A test has a container
         read its terminal raw and say what came
         (`a_console_gives_a_container_what_was_typed`): the keys, and
         after a question the answer and the keys.
       - A console does not send the spaces that end a line: a prompt
         is `/ #` there.
       - The interrupt key did nothing while a line that was typed
         waited to be read, on every system: gVisor looks at a key when
         the process comes to read it, and a program that is to be
         interrupted does not read. The console's answer about the
         cursor was such a line once, when it came after the shell had
         started a command. Keys that send a signal send it when they
         come now, and what was typed before them and is not read is
         dropped, as on Linux: a patch of ours for gVisor
         (`terminal-signal-keys-at-once.patch`) calls `signalsNow` in
         `overlay/pkg/sentry/fsimpl/devpts/keep.go`, and the test is
         `the_interrupt_key_does_not_wait_for_what_was_typed_before`.
       - A connection that is closed while something that came over
         it is unread is broken off, and what was on its way to the
         other end is dropped. The container's kernel closed a second
         command's connection right behind the command's status, and
         `keep exec` said once in a while that the container had ended.
         The kernel's end says now that it sends no more, and closes
         when `keep exec` has closed, or after ten seconds.
     - The tests at a console (`tests/common/console.rs`) start `keep`
       at a pseudo-console (`CreatePseudoConsole`), type into its one
       pipe and read its other, without the sequences, and look for
       words where the Unix tests look for lines. To ask `keep` to end,
       a test sends its process group the break event.
     - Not on Windows yet:
       - Not tried there: the file calls at random
         (`tests/files_random.rs`), a directory with symbolic links
         that were made outside the container, and the two tests that
         play a hostile container to `keep exec` over a socket of
         Unix.
       - Speed is not measured there.
     - CI: there is no Nix on Windows. Rust is the runner's, with the
       toolchain of `rust-toolchain.toml`; what is the same on every
       system, the guest programs, the container's kernel and the images
       of the tests, is built or fetched by a Linux job and handed over.
       The runs found one thing in `windows.rs`: giving private memory
       back to a placeholder wants the size, where every other release
       wants 0.

   What it took beyond the platform package, all of it small:
   - Programs have to be linked for pages of 64 KiB (decision 4). gVisor
     refuses an ELF file whose segments do not fit its page size.
   - A null pointer has to fault in an application: only the one page of
     the context block is mapped below 64 KiB, not all of it.
   - The timer's virtual counter (`cntvct_el0`), which I had matched
     wrongly before.
   - One test was wrong about Linux and gVisor was right: it called code
     on a page it had mapped without permission to execute.
   - glibc's string routines are vector instructions. The emulator got
     the integer vector instructions they use, about 600 forms, each
     tested against the CPU.
   - The scheduler let a thread that asks again and again to give up its
     turn keep it for ever, if an exclusive load was open. gVisor's kernel
     hung on that in the middle of a shell script.
   - `madvise` with `MADV_DONTNEED` was answered with "done" and nothing
     was done. Linux promises that such memory reads as zeros afterwards,
     and the Go runtime counts on it: it gives unused memory of its heap
     back that way and takes it again without clearing it. So gVisor's
     kernel found old contents in new objects, and failed in one way or
     another (a pointer to a free object, a lock in a state it cannot
     have, a map written while it is read) as soon as a container started
     and ended enough processes: about four runs in ten of a shell loop
     with 200 of them, and one hung. Found on 2026-11-26, with a run that
     is the same every time (`--repeatable`). The memory is now replaced
     by fresh memory (`Memory::discard`, `guest/musl/fresh.c`,
     `a_container_starts_many_processes`).
   - A connection whose other end was gone before the container took it
     made the host's call fail with an error of the socket's options
     (macOS refuses to set options on such a socket), and the container's
     kernel took that for the end of the socket and stopped taking
     connections. `keep ps`, which connects and goes, showed it. Such a
     connection is now dropped and the next one taken. The same code
     takes the connections of a published port; there it was not seen to
     fail.
   - A sandbox that was given back and handed out again kept the
     translated code of the process before in its code cache, out of
     reach, and put the next process's code behind it: about 80 KiB for
     each process that ran, never used again. The cache is now used again
     from its start (`Space::forget_all`,
     `processes_that_are_over_leave_no_code_behind`). Found when the
     memory was counted.
   - An exclusive store went through whether or not another thread had
     its turn since the load. The supervisor tried not to switch in
     between, but only for a while, and it took every atomic load
     (`ldar`) for the start of a pair, so it often ran out of that while.
     Now the store goes through only if no other thread and no signal
     handler ran since the load, and says whether it did, as on the
     machine. Found while looking for the fault above; not seen to fail
     by itself.

## Limits this design accepts

- 4 GiB of address space for each application; about 2 GiB of memory for
  all applications of a container.
- 64 KiB pages for applications on macOS.
- One host thread: no parallelism.
- Slow. Every system call of an application is two trips through the
  nucleus and two copies of the registers, on top of translated Sentry code
  and emulated floating point. Nothing is measured.
- Memory of a sandbox that was given back is not returned to the host
  until it is used again.

## Not checked

- **Memory objects on macOS.** Tried in step 2. POSIX shared memory does
  what is needed: an object of 4 GiB costs nothing until it is touched,
  and maps at fixed addresses, at several places, in steps of 16 KiB. Its
  size can be set only once, so every object is 4 GiB from the start.
  Pages cannot be given back by any call I tried (`F_PUNCHHOLE`, `msync`
  with `MS_KILLPAGES`, `madvise`), so memory the Sentry frees stays with
  the container until it ends.
- **The layout patch.** Runs: programs load and run with it. Not looked
  for: other places in gVisor that expect a large address space.
- **What gVisor does to start a container** before it reaches the
  platform, in its own command for that (`runsc boot`).
- **Whether the memory file's 1 GiB pieces fit** beside the Go heap in the
  Sentry's region in practice. The first one does, for `keepboot` and
  programs that use up to about 130 MiB. More is not tried.
