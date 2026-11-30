# Images that many people run

What `keep` does with thirty-seven of Docker's own official images, unchanged, each
pinned by its digest in `flake.nix` (`image-NAME`). `tools/images.py`
starts each one, has it do what it is for, and prints the table below.
Nothing in it reaches out: a container has no network, or one port of
this machine's loopback.

The times are from one run on an Apple M-series MacBook, release build,
on 2026-11-30, with nothing else running. A time for a command includes
starting `keep`, reading the index of the image and starting the
container's kernel. A time for a server that is asked something while
it runs does not.

| Image | What it did | Seconds |
|---|---|---|
| `ubuntu:24.04` | a shell script | 0.23 |
| `debian:bookworm-slim` | a shell script that lists the packages | 0.24 |
| `nginx:stable` | start, until it answers on its port | 0.48 |
| `nginx:stable` | 100 requests for its page, one after another | 0.21 |
| `httpd:2.4` | start, until it answers on its port | 0.38 |
| `httpd:2.4` | 100 requests for its page, one after another | 0.30 |
| `redis:7` | start, until it answers `redis-cli ping` | 0.34 |
| `redis:7` | 100000 increments in one script | 0.33 |
| `memcached:1.6` | start, until it answers on its port | 0.25 |
| `memcached:1.6` | 100 values stored and read back | 0.19 |
| `postgres:16` | start, with a new database set up | 2.20 |
| `postgres:16` | a table of 100000 rows made and summed | 0.21 |
| `mariadb:11` | start, with a new database set up | 9.22 |
| `mariadb:11` | a table of 100000 rows made and summed | 0.32 |
| `python:3.12-slim` | `print('hello')` | 0.30 |
| `python:3.12-slim` | sqlite, threads, json, sha256 and crc32 in one script | 0.36 |
| `python:3.12-slim` | a loop of a million steps | 0.26 |
| `node:22-slim` | `console.log('hello')` | 0.40 |
| `node:22-slim` | a loop of three million steps, JSON and sha256 | 0.32 |
| `perl:5.40-slim` | a hash of 200000 sums, sqrt and sort | 0.34 |
| `ruby:3.3-slim` | a hash of 200000 sums, sqrt and sort | 0.51 |
| `php:8.3-cli` | an array of 200000 sums, json and sha256 | 0.44 |
| `eclipse-temurin:21-jre` | `java -version` | 0.57 |
| `eclipse-temurin:21-jre` | a key pair of elliptic curves and its certificate, made and listed | 2.72 |
| `golang:1.23-alpine` | a program compiled with its libraries, from nothing, and run | 17.13 |
| `caddy:2` | start, until it answers on its port | 0.37 |
| `caddy:2` | 100 requests for its page, one after another | 0.25 |
| `registry:2` | start, until it answers on its port | 0.24 |
| `registry:2` | a blob of 16 KiB stored and read back | 0.03 |
| `mongo:7` | start, until it answers `mongosh` | 2.55 |
| `mongo:7` | 100000 documents stored and summed | 1.93 |
| `haproxy:3.0` | start, until it answers on its port | 0.36 |
| `haproxy:3.0` | 100 requests, one after another | 0.23 |
| `eclipse-mosquitto:2` | start, until it answers on its port | 0.21 |
| `eclipse-mosquitto:2` | a message published and received | 1.07 |
| `nats:2` | start, until it answers on its port | 0.23 |
| `nats:2` | 100 connections, each with a message to itself | 0.24 |
| `traefik:3` | start, until it answers on its port | 0.94 |
| `tomcat:10-jre21` | start, until it answers on its port | 3.05 |
| `tomcat:10-jre21` | 100 requests for its page, one after another | 0.38 |
| `rabbitmq:3` | start, until it answers `rabbitmq-diagnostics ping` | 4.93 |
| `influxdb:2` | start, until it answers on its port | 1.13 |
| `couchdb:3` | start, until the admin can log in | 1.85 |
| `couchdb:3` | 100 documents stored, one read back | 0.49 |
| `zookeeper:3.9` | start, until it answers `ruok` | 2.04 |
| `zookeeper:3.9` | a node made and read with `zkCli.sh`, twice started | 2.97 |
| `solr:9` | start, until it answers on its port | 9.20 |
| `neo4j:5` | start, until it answers on its port | 15.18 |
| `neo4j:5` | 1000 nodes made and summed in Cypher | 3.03 |
| `varnish:stable` | start, until it answers on its port | 1.38 |
| `varnish:stable` | 100 requests, one after another | 0.22 |
| `wordpress:6` | start, until it answers on its port | 2.54 |
| `cassandra:5` | start, until it listens for CQL | 66.38 |
| `cassandra:5` | a query with `cqlsh` | 1.60 |
| `elasticsearch:8.15.3` | start, until it answers on its port | 32.91 |
| `elasticsearch:8.15.3` | 100 documents indexed and summed | 4.98 |
| `ghost:5` | start, until it answers on its port | 11.33 |
| `adminer:4` | start, until it answers on its port | 0.32 |
| `rust:1-slim` | a program compiled with optimisations and run | 1.51 |
| `gcc:14` | a program compiled with optimisations and run | 1.07 |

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
  `tools/coverage` list them for an image without running it. A
  container is told that the CPU has AES, SHA and polynomial
  multiplication, and libraries for cryptography take them: SHA-256 over
  10 MB takes 5 ms in Python, where its own code took 169 ms, and Node's
  AES-GCM over 1 MiB 91 ms where it took 201 ms. Both agree with
  published test vectors.
- **Java needs one option, sometimes two.** The JVM puts the data of its
  classes where 32-bit offsets reach it, and finds no room for that
  within the 4 GiB of a process;
  `JAVA_TOOL_OPTIONS=-XX:-UseCompressedClassPointers` turns that off, as
  the tool does. The container's kernel has pages of 64 KiB, and the JVM
  wants five of them on a thread's stack: Solr and Cassandra ask for
  256 KiB, and the tool gives them 1 MiB (`SOLR_JAVA_STACK_SIZE`,
  `JVM_EXTRA_OPTS`). The large Java servers take their time to start:
  Elasticsearch 33 s, Neo4j 15 s. Cassandra takes 66 s, of which it
  waits 54 s by its own clock, as it does anywhere: 30 s for news of a
  ring it is alone in, and three times 8 s for gossip to settle.
- **Without a network a container's name has no address,** as in Docker.
  Elasticsearch and Cassandra ask for one, so the tool starts them with
  a port.
- **Translated code takes about twice the time.** Calls, returns and
  loops over memory in C take 1.4 to 1.9 times what they take on this
  machine itself, measured in a container. A loop that keeps its numbers
  in `x16`, `x17` or `x18` takes four times as long: those three, `x24`
  to `x28` and `x30` are the sandbox's own registers, and the guest's
  are in memory. `go run` of a small program, which compiles the runtime
  and the libraries it uses with an empty cache, takes 17 s.
- **A large image is read anew at every start.** The container's kernel
  reads the index of the image's layers when it starts (`gcc:14`,
  1.5 GB, takes a second to compile and run a program), and each file's
  bytes when they are asked for. What the container writes is in memory,
  and counts against a limit on memory; what it only reads does not,
  except for the parts of files that are mapped into memory and touched,
  which are copied there a megabyte at a time. Images with compressed layers are
  unpacked into memory as before (`KERNEL_UNPACK=1` has any image
  unpacked).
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

Seven more images came after that: `mongo` stopped at `cas`, the
compare-and-swap of ARMv8.1, which MongoDB is compiled to use; the
translator now does it and the rest of those atomic instructions
(`ldadd`, `ldclr`, `ldeor`, `ldset`, `swp`) with a load and a store, which
is atomic because a container's threads take turns only in the nucleus
(`guest/musl/atomics.c` checks them from four threads). Then `mongod`
and `mongosh` ended with a segmentation fault as soon as one talked to
the other: the container's kernel maps all of its applications' memory
into its own region, and its `mmap` had run out of room while a quarter
of the region, kept for `brk`, lay unused. The arena for `mmap` now takes
what `brk` has not used when it is full, as on Linux, where the two share
one space. `haproxy`, `eclipse-mosquitto`, `nats`, `traefik`, `tomcat`
(with the same option as Java) and `rabbitmq` worked without a change.

Thirteen more came after that. Elasticsearch ended with an undefined
instruction in the code cache: its JIT compiler's code is translated anew
whenever it changes, and the code cache grew past 128 MiB, the reach of
the `b` that blocks jump to the stubs and to each other with; such a jump
wrapped around to memory with nothing in it. The code cache is now used
again from its start before it grows that far. The checker accepts any
jump within the code region, so the wrong jump stayed in the sandbox and
stopped there. The others needed no change, only the options above.

Two of those did not fit into memory while they were unpacked: `gcc:14`
(1.5 GB) and `ghost:5` (800 MB, whose tens of thousands of small files
each took a page of 64 KiB at least). The container's kernel maps all of
a container's memory into its own region of 4 GiB, and had room for
about 2.6 GB of it. Since then the image is read where it lies: a file
system of the kernel's (`gvisor/overlay/pkg/sentry/fsimpl/imagefs`) has
the tree of the layers, with each file's bytes where they lie in the
image, and gVisor's overlay puts what the container writes into memory
above it. Python's line takes 167 MB of memory in all, where it took
557 MB, and starts as fast or faster. `cat` found that a file has to say
that it has ended as gVisor's own files do (`sendfile` waited forever),
and the test of an image of several layers now has a file with two
names too.

On 2026-11-30 the Java servers were looked at with a profile, since they
were the slowest. A small Java program entered the nucleus 4.7 million
times in 1.5 s (`KEEP_COUNTS=1` counts the entries by what they are for).
Three million of those were jumps through a register that found another
address at their place in the table of jumps: it had 2048 places, and a
Java machine comes back to tens of thousands of addresses. The table is
now the last megabyte of each sandbox's region, with 65536 places, and
only addresses that a jump through a register asked for are put in it.
1.3 million were turns that had run out: a thread came back to the
nucleus after 256 blocks, so that another could have its turn. A turn is
4096 jumps now, and translated code counts only the jumps that do not go
forward and those through a register, where it counted every block; the
scheduler counts what a thread ran between two entries, so a slice is as
long as it was. And a third of all blocks were translated more than once:
a Java machine says that it has written code for a whole line of the
instruction cache, which is a page of 16 KiB here, and every block of the
page was dropped. A block now stays if the instructions it was made from
are still there.

Tomcat starts in 3.1 s where it took 7.3 s, Solr in 9.2 s (21.9),
Neo4j in 15.2 s (35.4), Elasticsearch in 32.9 s (76.4), RabbitMQ in
4.9 s (12.2), and `go run` takes 17.1 s (27.4). The translator, the
supervisor and the container's kernel changed for it, and nothing that
is proven or that the proofs assume. One guest test had stored to the
address 0xfffff000 to see a fault; that is in the table of jumps now, a
sandbox's own memory like its context block, and the test stores below
it.

The profile also showed a quarter of a second of each Tomcat start in
reading the image: this machine had 80 MB of its 16 GiB free, and what
`keep` had read of the image was gone from the system's cache by the
next start. The index of an image is read through a buffer now (5000
reads where there were 48000). And a program by itself, not in a
container, measures nothing with its clock: that clock goes on by a fixed
amount for each turn, so that a run can be repeated.
