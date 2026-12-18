#!/bin/sh
# Build the program that fetches images, and the image it runs from: a
# static arm64 Linux program of Go's standard library alone, and with it
# the certificates it trusts registries by.
# Run inside `nix develop`, which sets GUEST_GO and KEEP_CA_BUNDLE.
#
#   pull/build.sh [OUTPUT-DIRECTORY]     default: pull/out
#
# The result is OUTPUT-DIRECTORY/pull.tar, which `keep pull` starts a
# container from ($KEEP_PULL, or beside the kernel).
set -eu
here=$(cd "$(dirname "$0")" && pwd)
out=${1:-$here/out}
mkdir -p "$out"
# Go wants its caches at absolute paths.
out=$(cd "$out" && pwd)
files=$out/files
mkdir -p "$files/etc/ssl/certs"
# Nothing is fetched, and Go's caches stay in the output directory.
GOOS=linux GOARCH=arm64 CGO_ENABLED=0 GOTOOLCHAIN=local GOPROXY=off GOFLAGS=-trimpath \
    GOCACHE="$out/.gocache" GOPATH="$out/.gopath" \
    "$GUEST_GO" build -ldflags=-s -o "$files/pull" "$here/pull.go"
cp "$KEEP_CA_BUNDLE" "$files/etc/ssl/certs/ca-certificates.crt"
chmod 644 "$files/etc/ssl/certs/ca-certificates.crt"
python3 "$here/../tools/make_image.py" "$out/pull.tar.new" "$files" --entrypoint /pull
mv "$out/pull.tar.new" "$out/pull.tar"
