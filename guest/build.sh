#!/bin/sh
# Build the guest programs: static arm64 Linux executables.
# Run inside `nix develop`, which sets GUEST_CC and GUEST_LD.
#
#   guest/build.sh [OUTPUT-DIRECTORY]     default: guest/out
set -eu
here=$(cd "$(dirname "$0")" && pwd)
out=${1:-$here/out}
mkdir -p "$out"
for src in "$here"/*.S; do
    name=$(basename "$src" .S)
    "$GUEST_CC" --target=aarch64-unknown-linux-gnu -c "$src" -o "$out/$name.o"
    "$GUEST_LD" -static --image-base=0x400000 -z max-page-size=16384 -o "$out/$name" "$out/$name.o"
    rm "$out/$name.o"
done
