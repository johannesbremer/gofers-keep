# Images that many people run

What `keep` does with ten of Docker's own official images, unchanged, each
pinned by its digest in `flake.nix` (`image-NAME`). `tools/images.py`
starts each one, has it do what it is for, and prints the table below.
Nothing in it reaches out: a container has no network, or one port of
this machine's loopback.

The times are from one run on an Apple M-series MacBook, release build,
at the commit that added this file. A time includes starting `keep`,
unpacking the image into memory and starting the container's kernel.

| Image | What it did | Seconds |
|---|---|---|
| `ubuntu:24.04` | a shell script | 1.17 |
| `debian:bookworm-slim` | a shell script that lists the packages | 1.22 |
| `nginx:stable` | start, until it answers on its port | 1.74 |
| `nginx:stable` | 100 requests for its page, one after another | 0.28 |
| `httpd:2.4` | start, until it answers on its port | 1.42 |
| `httpd:2.4` | 100 requests for its page, one after another | 0.35 |
| `redis:7` | start, until it answers `redis-cli ping` | 1.42 |
| `redis:7` | 100000 increments in one script | 0.64 |
| `memcached:1.6` | start, until it answers on its port | 1.24 |
| `memcached:1.6` | 100 values stored and read back | 0.32 |
| `postgres:16` | start, with a new database set up | 6.00 |
| `postgres:16` | a table of 100000 rows made and summed | 0.63 |
| `mariadb:11` | start, with a new database set up | 13.66 |
| `mariadb:11` | a table of 100000 rows made and summed | 0.90 |
| `python:3.12-slim` | `print('hello')` | 1.38 |
| `python:3.12-slim` | sqlite, threads, json, sha256 and crc32 in one script | 1.42 |
| `python:3.12-slim` | a loop of a million steps | 0.93 |
| `node:22-slim` | `console.log('hello')` | 1.69 |
| `node:22-slim` | a loop of three million steps, JSON and sha256 | 1.43 |

## What does not work, or only in a way

- **`mariadb` needs one option.** It reserves 128 GiB of address space
  for its buffer pool if it is not told otherwise
  (`--innodb-buffer-pool-size-max=128m`, as the tool passes it). A process
  of a container has 4 GiB of address space: that is the size of a
  sandbox's region, and the proofs are about that size. Any program that
  wants more address space than that fails the same way.
- **Vector instructions that are not emulated.** Floating point and SIMD
  do not run in the sandbox: the supervisor emulates each instruction, and
  it knows the ones that the programs tried so far came to. A program that
  comes to another ends with "an application came to instruction ...,
  which is not translated yet". `tools/image_code.py` and `tools/coverage`
  list them for an image without running it: for `nginx:stable`, 2.6% of
  all instruction words in its programs and libraries are left to the
  emulator, and a third of those, of 581 kinds, it does not know. Most are
  in libraries for cryptography and media (AES, SHA, multiplications by
  lanes). None of the checks above came to one. TLS will.
- **The whole image is unpacked into memory at every start.** That is
  most of a start: about 0.3 s for `alpine`, 1 s for an image of 100 MB.
  It also counts against a limit on memory.
- **One thread of the host** runs all of a container, and every
  instruction of floating point or SIMD enters the nucleus. What is slow
  for that reason is still slow.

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
1.4 s with a network set up and 0.8 s without.

No change for these images is in the proven part or in what the proofs
assume: the fixes are in the container's kernel, the translator and the
supervisor, none of which is trusted, and in two places of the host layer
(which clock is asked for the time, and nothing else).
