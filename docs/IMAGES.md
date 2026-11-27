# Images that many people run

What `keep` does with thirty-seven of Docker's own official images, unchanged, each
pinned by its digest in `flake.nix` (`image-NAME`). `tools/images.py`
starts each one, has it do what it is for, and prints the table below.
Nothing in it reaches out: a container has no network, or one port of
this machine's loopback.

The times are from one run on an Apple M-series MacBook, release build,
on 2026-11-27, after floating point and SIMD went onto the whitelist,
with a suite of mutants running beside it; the rows from `influxdb:2` on
are from single runs of their checks the same evening. A time for a command includes starting `keep`, unpacking
the image into memory and starting the container's kernel. A time for a
server that is asked something while it runs does not.

| Image | What it did | Seconds |
|---|---|---|
| `ubuntu:24.04` | a shell script | 0.25 |
| `debian:bookworm-slim` | a shell script that lists the packages | 0.27 |
| `nginx:stable` | start, until it answers on its port | 0.57 |
| `nginx:stable` | 100 requests for its page, one after another | 0.23 |
| `httpd:2.4` | start, until it answers on its port | 0.42 |
| `httpd:2.4` | 100 requests for its page, one after another | 0.27 |
| `redis:7` | start, until it answers `redis-cli ping` | 0.39 |
| `redis:7` | 100000 increments in one script | 0.42 |
| `memcached:1.6` | start, until it answers on its port | 0.26 |
| `memcached:1.6` | 100 values stored and read back | 0.23 |
| `postgres:16` | start, with a new database set up | 2.77 |
| `postgres:16` | a table of 100000 rows made and summed | 0.33 |
| `mariadb:11` | start, with a new database set up | 10.50 |
| `mariadb:11` | a table of 100000 rows made and summed | 0.66 |
| `python:3.12-slim` | `print('hello')` | 0.36 |
| `python:3.12-slim` | sqlite, threads, json, sha256 and crc32 in one script | 0.62 |
| `python:3.12-slim` | a loop of a million steps | 0.48 |
| `node:22-slim` | `console.log('hello')` | 0.52 |
| `node:22-slim` | a loop of three million steps, JSON and sha256 | 0.62 |
| `perl:5.40-slim` | a hash of 200000 sums, sqrt and sort | 0.43 |
| `ruby:3.3-slim` | a hash of 200000 sums, sqrt and sort | 0.67 |
| `php:8.3-cli` | an array of 200000 sums, json and sha256 | 0.62 |
| `eclipse-temurin:21-jre` | `java -version` | 0.78 |
| `eclipse-temurin:21-jre` | a key pair of elliptic curves and its certificate, made and listed | 4.75 |
| `golang:1.23-alpine` | a program compiled with its libraries, from nothing, and run | 29.80 |
| `caddy:2` | start, until it answers on its port | 0.40 |
| `caddy:2` | 100 requests for its page, one after another | 0.27 |
| `registry:2` | start, until it answers on its port | 0.25 |
| `registry:2` | a blob of 16 KiB stored and read back | 0.03 |
| `mongo:7` | start, until it answers `mongosh` | 3.23 |
| `mongo:7` | 100000 documents stored and summed | 3.46 |
| `haproxy:3.0` | start, until it answers on its port | 0.38 |
| `haproxy:3.0` | 100 requests, one after another | 0.22 |
| `eclipse-mosquitto:2` | start, until it answers on its port | 0.22 |
| `eclipse-mosquitto:2` | a message published and received | 1.05 |
| `nats:2` | start, until it answers on its port | 0.25 |
| `nats:2` | 100 connections, each with a message to itself | 0.27 |
| `traefik:3` | start, until it answers on its port | 1.40 |
| `tomcat:10-jre21` | start, until it answers on its port | 6.33 |
| `tomcat:10-jre21` | 100 requests for its page, one after another | 0.58 |
| `rabbitmq:3` | start, until it answers `rabbitmq-diagnostics ping` | 8.17 |
| `influxdb:2` | start, until it answers on its port | 1.42 |
| `couchdb:3` | start, until the admin can log in | 3.20 |
| `couchdb:3` | 100 documents stored, one read back | 0.91 |
| `zookeeper:3.9` | start, until it answers `ruok` | 3.87 |
| `zookeeper:3.9` | a node made and read with `zkCli.sh`, twice started | 4.55 |
| `solr:9` | start, until it answers on its port | 19.86 |
| `neo4j:5` | start, until it answers on its port | 37.19 |
| `neo4j:5` | 1000 nodes made and summed in Cypher | 9.92 |
| `varnish:stable` | start, until it answers on its port | 3.43 |
| `varnish:stable` | 100 requests, one after another | 0.34 |
| `wordpress:6` | start, until it answers on its port | 2.80 |
| `cassandra:5` | start, until it listens for CQL | 81.01 |
| `cassandra:5` | a query with `cqlsh` | 2.63 |
| `elasticsearch:8.15.3` | start, until it answers on its port | 79.43 |
| `elasticsearch:8.15.3` | 100 documents indexed and summed | 15.08 |
| `ghost:5` | **failed**: the image did not fit into memory while it was unpacked | |
| `adminer:4` | start, until it answers on its port | 0.35 |
| `rust:1-slim` | a program compiled with optimisations and run | 1.88 |
| `gcc:14` | **failed**: the image did not fit into memory while it was unpacked | |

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
  `JVM_EXTRA_OPTS`). The large Java servers are slow to start:
  Elasticsearch and Cassandra take 80 s, Neo4j 37 s.
- **Without a network a container's name has no address,** as in Docker.
  Elasticsearch and Cassandra ask for one, so the tool starts them with
  a port.
- **Compiling is slow.** `go run` of a small program, which compiles the
  runtime and the libraries it uses with an empty cache, takes 30 s, about
  eight times what it takes natively: two thirds of it in translated code, a
  third in entering the nucleus. The Java check spends its time in the
  JIT's code, which is translated anew whenever the JIT writes it.
- **The whole image is unpacked into memory at every start.** That is
  most of a start: `ubuntu:24.04`, 100 MB, takes half a second to run a
  shell script, and `alpine` a third of that. It also counts against a
  limit on memory: `mongo` needs more than `--memory 2g`. And it is where
  the largest images end: the container's kernel maps all of a
  container's memory into its own region of 4 GiB, and has room for about
  2.6 GB of it. `gcc:14` (1.5 GB) does not fit, nor `ghost:5` (800 MB),
  whose tens of thousands of small files each take a page of 64 KiB at
  least. A file system that reads the image where it lies would take
  memory only for what is written or mapped.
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
