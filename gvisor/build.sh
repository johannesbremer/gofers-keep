#!/bin/sh
# Build gVisor's Sentry with the platform for the nucleus.
# Run inside `nix develop`, which sets GVISOR_SRC (gVisor's source at the
# pinned commit), GVISOR_VENDOR (its Go modules), GVISOR_PATCH and GUEST_GO.
#
#   gvisor/build.sh [OUTPUT-DIRECTORY [PROGRAMS]]     default: gvisor/out
#
# Two programs are built: `sentry`, gVisor's own, and `keepboot`, which
# boots gVisor's kernel and runs a static Linux binary in it. The binaries
# it can run are the files of the directory PROGRAMS, which are built into
# it. Without PROGRAMS, only `sentry` is built.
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
# The programs' path, before the directory changes.
programs=${2:+$(cd "$2" && pwd)}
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
if [ -n "$programs" ]; then
    mkdir "$src/runsc/cmd/keepboot/apps"
    for f in "$programs"/*; do
        [ -f "$f" ] && cp "$f" "$src/runsc/cmd/keepboot/apps/"
    done
    build keepboot
fi
