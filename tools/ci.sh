#!/usr/bin/env bash
# What CI runs on every push (.github/workflows/ci.yml). Run inside
# `nix develop`; it does the same on a developer's machine.
#
#   tools/ci.sh proofs   check every proof in Lean, and that the Lean
#                        translation of the Rust code is the current one
#   tools/ci.sh tests    the tests of every crate, the programs and the
#                        containers
#
# One is for arm64 Linux, where `keep` runs and the environment has no
# Lean:
#
#   tools/ci.sh keep     the tests of `keep` alone: the programs and the
#                        containers
#
# Three more run where there is no such environment at all, on arm64
# Windows too:
#
#   tools/ci.sh portable       the tests that need neither Lean nor a Mac
#   tools/ci.sh machine FILE   run words of every kind on the whitelist
#                              on this machine's CPU, and write what it
#                              did to FILE (cpu/)
#   tools/ci.sh model FILE...  compare such files with the model of the
#                              CPU that the proofs are about. Needs Lean
#   tools/ci.sh images KERNEL [NAME ...]
#                              start a container from each image that
#                              many people run, or from those named, and
#                              have it do what it is for (tools/images.py):
#                              with the optimised `keep`, the container's
#                              kernel in the file KERNEL, and the images
#                              fetched by Python, by their digests
#
# `proofs` builds the four Lean packages. A proof that does not check, a
# main theorem that comes to rest on another axiom (the `#guard_msgs` in
# the sources) and a `sorry` anywhere each fail it. Then it translates the
# Rust code again and compares: a proof is about the code that runs only
# if the checked-in translation is that code's.
#
# Mathlib is not checked again here. It comes built from its own cache
# (`lake exe cache get`), as its users take it. Everything else is built
# from source: these proofs, Aeneas's Lean library, and the Arm64
# verification engine's model.
set -euo pipefail
root=$(cd "$(dirname "$0")/.." && pwd)

# Build the Lean package in directory $1 and refuse a `sorry`. Lake only
# warns about one, and the build would pass.
prove() {
    local log
    log=$(mktemp)
    echo "== $1: lake build"
    (cd "$root/$1" && lake build 2>&1) | tee "$log"
    if grep -q "declaration uses 'sorry'\|sorryAx" "$log"; then
        echo "$1: a proof uses sorry"
        exit 1
    fi
}

# The line between `keep` and the system it runs on: nothing outside
# keep/src/os/ names the system's C library or its descriptors.
line() {
    echo "== keep: nothing outside keep/src/os/ names the system"
    if grep -rn 'libc::\|std::os::\|windows_sys::' "$root/keep/src" --include='*.rs' |
        grep -v "^$root/keep/src/os/"; then
        echo "keep: the lines above name the system outside keep/src/os/"
        exit 1
    fi
}

# The tests of `keep`: the host layer on real files and sockets, the
# programs, and the containers.
keep() {
    line
    echo "== no standard library in the checker and the untrusted crates"
    "$root/tools/no_std_check.sh"
    # All of them, also after one has failed: on a system that is tried
    # in CI only, each run should say as much as it can.
    echo "== keep: cargo test"
    (cd "$root/keep" && cargo test --no-fail-fast)
}

case "${1:-}" in
proofs)
    prove sfi
    prove lean
    prove sfi-arm64
    echo "== refinement: Mathlib from its cache"
    (cd "$root/refinement" && lake exe cache get)
    prove refinement
    echo "== the translation of the Rust code"
    "$root/tools/translate_core.sh" --check
    ;;
tests)
    for crate in checker translator supervisor nucleus contract cpu; do
        echo "== $crate: cargo test"
        (cd "$root/$crate" && cargo test)
    done
    keep
    ;;
keep)
    keep
    ;;
portable)
    line
    # Not checker/tests/model.rs and not nucleus/: they ask Lean.
    echo "== checker: cargo test"
    (cd "$root/checker" && cargo test --test account --test gate --test layout --test policy)
    for crate in translator supervisor contract; do
        echo "== $crate: cargo test"
        (cd "$root/$crate" && cargo test)
    done
    echo "== no standard library in the checker and the untrusted crates"
    "$root/tools/no_std_check.sh"
    ;;
machine)
    [ $# -eq 2 ] || { echo "usage: tools/ci.sh machine FILE" >&2; exit 2; }
    (cd "$root/cpu" && cargo run --release --quiet -- --each 300) >"$2"
    echo "$(wc -l <"$2") lines in $2"
    ;;
model)
    [ $# -ge 2 ] || { echo "usage: tools/ci.sh model FILE..." >&2; exit 2; }
    shift
    (cd "$root/sfi-arm64" && lake build cpu_oracle)
    status=0
    for file in "$@"; do
        echo "== $file: $(head -1 "$file")"
        "$root/sfi-arm64/.lake/build/bin/cpu_oracle" "$file" || status=1
    done
    exit $status
    ;;
images)
    [ $# -ge 2 ] || { echo "usage: tools/ci.sh images KERNEL [NAME ...]" >&2; exit 2; }
    kernel=$(cd "$(dirname "$2")" && pwd)/$(basename "$2")
    shift 2
    echo "== keep: cargo build --release"
    (cd "$root/keep" && cargo build --release)
    # On Windows `python3` may be a file that only offers to install it.
    python=python3
    [ "${OS:-}" = Windows_NT ] && python=python
    # The table is the job's summary too. A machine of CI is slower than
    # the one the times in docs/IMAGES.md are from, and does other things.
    KEEP_KERNEL=$kernel KEEP_SLOW=${KEEP_SLOW:-5} "$python" "$root/tools/images.py" \
        --fetch "$root/keep/target/tmp/images" "$@" | tee -a "${GITHUB_STEP_SUMMARY:-/dev/null}"
    ;;
*)
    echo "usage: tools/ci.sh proofs | tests | keep | portable | machine FILE | model FILE... | images KERNEL" >&2
    exit 2
    ;;
esac
