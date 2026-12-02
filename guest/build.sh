#!/bin/sh
# Build the guest programs: static arm64 Linux executables.
# Run inside `nix develop`, which sets GUEST_CC, GUEST_LD and the paths of
# the C library.
#
#   guest/build.sh [OUTPUT-DIRECTORY]     default: guest/out
set -eu
here=$(cd "$(dirname "$0")" && pwd)
out=${1:-$here/out}
mkdir -p "$out/pages64"
# Go wants its caches at absolute paths.
out=$(cd "$out" && pwd)
for src in "$here"/*.S "$here"/*.c; do
    name=$(basename "${src%.*}")
    case "$src" in
    # C without a C library and without floating point, as a compiler emits it.
    *.c) flags="-O1 -ffreestanding -fno-stack-protector -mgeneral-regs-only" ;;
    *) flags="" ;;
    esac
    "$GUEST_CC" --target=aarch64-unknown-linux-gnu $flags -c "$src" -o "$out/$name.o"
    "$GUEST_LD" -static --image-base=0x400000 -z max-page-size=16384 -o "$out/$name" "$out/$name.o"
    # The same for pages of 64 KiB, as arm64 Linux toolchains link by
    # default: for a kernel in the sandbox that has such pages.
    "$GUEST_LD" -static --image-base=0x400000 -z max-page-size=65536 -o "$out/pages64/$name" "$out/$name.o"
    rm "$out/$name.o"
done

# C with a C library: musl, linked statically.
resource=$("$GUEST_CC" -print-resource-dir)
for src in "$here"/musl/*.c; do
    name=$(basename "$src" .c)
    "$GUEST_CC" --target=aarch64-unknown-linux-musl -O1 -nostdinc \
        -isystem "$GUEST_MUSL_DEV/include" -isystem "$resource/include" \
        -c "$src" -o "$out/$name.o"
    "$GUEST_LD" -static --image-base=0x400000 -z max-page-size=16384 -o "$out/$name" \
        "$GUEST_MUSL/lib/crt1.o" "$GUEST_MUSL/lib/crti.o" "$out/$name.o" \
        "$GUEST_MUSL/lib/libc.a" "$GUEST_RT" "$GUEST_MUSL/lib/crtn.o"
    "$GUEST_LD" -static --image-base=0x400000 -z max-page-size=65536 -o "$out/pages64/$name" \
        "$GUEST_MUSL/lib/crt1.o" "$GUEST_MUSL/lib/crti.o" "$out/$name.o" \
        "$GUEST_MUSL/lib/libc.a" "$GUEST_RT" "$GUEST_MUSL/lib/crtn.o"
    rm "$out/$name.o"
done

# Go: static by itself. Nothing is fetched, and Go's caches stay in the
# output directory.
for src in "$here"/go/*.go; do
    name=$(basename "$src" .go)
    GOOS=linux GOARCH=arm64 CGO_ENABLED=0 GOTOOLCHAIN=local GOPROXY=off GOFLAGS=-trimpath \
        GOCACHE="$out/.gocache" GOPATH="$out/.gopath" \
        "$GUEST_GO" build -o "$out/$name" "$src"
    # Go links for pages of 64 KiB by itself.
    cp "$out/$name" "$out/pages64/$name"
done
