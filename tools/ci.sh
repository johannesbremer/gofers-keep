#!/usr/bin/env bash
# What CI runs on every push (.github/workflows/ci.yml). Run inside
# `nix develop`; it does the same on a developer's machine.
#
#   tools/ci.sh proofs   check every proof in Lean, and that the Lean
#                        translation of the Rust code is the current one
#   tools/ci.sh tests    the tests of every crate, the programs and the
#                        containers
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
    for crate in checker translator supervisor nucleus contract; do
        echo "== $crate: cargo test"
        (cd "$root/$crate" && cargo test)
    done
    echo "== no standard library in the checker and the untrusted crates"
    "$root/tools/no_std_check.sh"
    echo "== keep: cargo test"
    (cd "$root/keep" && cargo test)
    ;;
*)
    echo "usage: tools/ci.sh proofs | tests" >&2
    exit 2
    ;;
esac
