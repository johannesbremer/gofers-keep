#!/bin/sh
# Build the checker and the untrusted crates for a target that has no
# standard library. That fails if one of them, or anything it depends on,
# uses `std`: files, the network, the clock, threads. Run inside
# `nix develop`.
set -eu
root=$(cd "$(dirname "$0")/.." && pwd)
for crate in checker translator supervisor; do
    (cd "$root/$crate" && cargo build --quiet --target riscv64gc-unknown-none-elf)
    echo "$crate: builds without std"
done
