#!/bin/sh
# Build the kernel of a container: gVisor with the platform for the nucleus.
# Run inside `nix develop`, which sets GVISOR_SRC (gVisor's source at the
# pinned commit), GVISOR_VENDOR (its Go modules), GVISOR_PATCH and GUEST_GO.
#
#   gvisor/build.sh [OUTPUT-DIRECTORY]     default: gvisor/out
#
# Two programs are built: `kernel`, the kernel of a container (gVisor's
# kernel with what it takes to start a container from an image), and
# `sentry`, gVisor's own program, which is only started so far.
#
# gVisor's source is copied, the files of gvisor/overlay are put into the
# copy, and the patches of gvisor/patches are applied. Only the Go compiler
# runs: none of gVisor's own scripts or generators, and nothing is fetched.
# What comes out is for the sandbox; it does not run on this machine.
set -eu
here=$(cd "$(dirname "$0")" && pwd)
out=${1:-$here/out}
mkdir -p "$out"
out=$(cd "$out" && pwd)
src=$out/src
rm -rf "$src"
cp -R "$GVISOR_SRC" "$src"
chmod -R u+w "$src"
cp -R "$GVISOR_VENDOR" "$src/vendor"
chmod -R u+w "$src/vendor"
cp -R "$here/overlay/." "$src/"
for p in "$here"/patches/*.patch; do
    "$GVISOR_PATCH" -s -p1 -d "$src" <"$p"
done
cd "$src"
build() {
    GOOS=linux GOARCH=arm64 CGO_ENABLED=0 GOTOOLCHAIN=local GOPROXY=off \
        GOFLAGS="-mod=vendor -trimpath" GOCACHE="$out/.gocache" GOPATH="$out/.gopath" \
        "$GUEST_GO" build -o "$out/$1" "./runsc/cmd/$1"
}
build sentry
build kernel
