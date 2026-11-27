# Images that many people run

What `keep` does with ten of Docker's own official images, unchanged, each
pinned by its digest in `flake.nix` (`image-NAME`). `tools/images.py`
starts each one, has it do what it is for, and prints the table below.
Nothing in it reaches out: a container has no network, or one port of
this machine's loopback.

The times are from one run on an Apple M-series MacBook, release build,
on 2026-11-27, after floating point and SIMD went onto the whitelist. A time for a command includes starting `keep`, unpacking
the image into memory and starting the container's kernel. A time for a
server that is asked something while it runs does not.

| Image | What it did | Seconds |
|---|---|---|
| `ubuntu:24.04` | a shell script | 0.25 |
| `debian:bookworm-slim` | a shell script that lists the packages | 0.29 |
| `nginx:stable` | start, until it answers on its port | 0.65 |
| `nginx:stable` | 100 requests for its page, one after another | 0.31 |
| `httpd:2.4` | start, until it answers on its port | 0.47 |
| `httpd:2.4` | 100 requests for its page, one after another | 0.31 |
| `redis:7` | start, until it answers `redis-cli ping` | 0.40 |
| `redis:7` | 100000 increments in one script | 0.52 |
| `memcached:1.6` | start, until it answers on its port | 0.26 |
| `memcached:1.6` | 100 values stored and read back | 0.27 |
| `postgres:16` | start, with a new database set up | 2.71 |
| `postgres:16` | a table of 100000 rows made and summed | 0.48 |
| `mariadb:11` | start, with a new database set up | 8.02 |
| `mariadb:11` | a table of 100000 rows made and summed | 0.65 |
| `python:3.12-slim` | `print('hello')` | 0.38 |
| `python:3.12-slim` | sqlite, threads, json, sha256 and crc32 in one script | 0.67 |
| `python:3.12-slim` | a loop of a million steps | 0.49 |
| `node:22-slim` | `console.log('hello')` | 0.55 |
| `node:22-slim` | a loop of three million steps, JSON and sha256 | 0.64 |

The same checks earlier the same day, when every floating-point and SIMD
instruction was emulated and code was written to the code cache a word at
a time: 0.48 s for the shell script, 0.72 s for Python's line, 1.05 s for
Node's, 5.23 s and 14.18 s for setting up Postgres and MariaDB.

## What does not work, or only in a way

- **`mariadb` needs one option.** It reserves 128 GiB of address space
  for its buffer pool if it is not told otherwise
  (`--innodb-buffer-pool-size-max=128m`, as the tool passes it). A process
  of a container has 4 GiB of address space: that is the size of a
  sandbox's region, and the proofs are about that size. Any program that
  wants more address space than that fails the same way.
- **Vector instructions beyond the model.** Floating point and SIMD run
  in the sandbox as far as the Arm64 model of the proofs knows them,
  AES, SHA and polynomial multiplication among them. The rest (floating
  point on vectors, multiplications by a lane, scalar forms of vector
  instructions, half precision, interleaved structures) the supervisor
  emulates, as far as the programs tried so far came to them; a program
  that comes to another ends with "an application came to instruction
  ..., which is not translated yet". `tools/image_code.py` and
  `tools/coverage` list them for an image without running it. The guest
  is still told that the CPU has no AES and no SHA, so libraries take
  their own code for them.
- **The whole image is unpacked into memory at every start.** That is
  most of a start: `ubuntu:24.04`, 100 MB, takes half a second to run a
  shell script, and `alpine` a third of that. It also counts against a
  limit on memory.
- **One thread of the host** runs all of a container. What is slow for
  that reason is still slow.

## What these images found

Before any of them ran: an image of several layers ended the container's
kernel while it was unpacked, if a layer replaced or removed a file of one
below; the standard streams of a container were files of no kind, so `node`
wrote nothing and `nginx` could not open `/dev/stdout`; files had the time
of unpacking in place of their own; vector floating point, interleaved
loads and stores, the checksum instructions and some others were not
emulated; and a program that wrote code it had already run went on running
the old code. Each is fixed and has a test.

And they were slow: `python:3.12-slim` took 9.6 s to print one line. A
profile showed 3% of the time in translated code and the rest in entering
the nucleus for every jump from one block of code to the next. Blocks jump
to each other now, directly or through a table, and the same line takes
0.7 s.

No change for these images is in the proven part or in what the proofs
assume: the fixes are in the container's kernel, the translator and the
supervisor, none of which is trusted, and in two places of the host layer
(which clock is asked for the time, and nothing else).

Then floating point and SIMD went onto the whitelist, with proofs
(`sfi-arm64/SfiArm64/Vector.lean`): the guest's SIMD registers became the
machine's while translated code runs, and the host moves them to the
context block and back around the handler. A profile showed a quarter of
a start in writing translated code a word at a time, each word flushed
from the instruction cache on its own; the host layer now flushes once
before sandboxed code runs again. Structure loads and stores (`ld1`,
`st1`) and the timer were the instructions emulated most often; they go
through general-purpose registers and a slot of the context block now.
What the whole-run theorem assumes of the handler grew by one case: it
may change bytes of a sandbox's region by itself (`Handling.region`), as
the move of the SIMD registers does.
