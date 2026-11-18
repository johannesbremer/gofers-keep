#!/bin/sh
# Build the guest programs: static arm64 Linux executables.
# Run inside `nix develop`, which sets GUEST_CC and GUEST_LD.
#
#   guest/build.sh [OUTPUT-DIRECTORY]     default: guest/out
set -eu
here=$(cd "$(dirname "$0")" && pwd)
out=${1:-$here/out}
mkdir -p "$out"
for src in "$here"/*.S "$here"/*.c; do
    name=$(basename "${src%.*}")
    case "$src" in
    # C without a C library and without floating point, as a compiler emits it.
    *.c) flags="-O1 -ffreestanding -fno-stack-protector -mgeneral-regs-only" ;;
    *) flags="" ;;
    esac
    "$GUEST_CC" --target=aarch64-unknown-linux-gnu $flags -c "$src" -o "$out/$name.o"
    "$GUEST_LD" -static --image-base=0x400000 -z max-page-size=16384 -o "$out/$name" "$out/$name.o"
    rm "$out/$name.o"
done
