#!/bin/sh
# Translate the Rust core (nucleus/) to Lean with Charon and Aeneas.
# The result, refinement/Nucleus/, is checked in. Run inside `nix develop`.
#
#   tools/translate_core.sh          regenerate
#   tools/translate_core.sh --check  fail if the checked-in files are stale
set -eu
root=$(cd "$(dirname "$0")/.." && pwd)
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT

(cd "$root/nucleus" && charon cargo --preset=aeneas --dest-file "$tmp/nucleus.llbc" >"$tmp/charon.log" 2>&1) || {
    cat "$tmp/charon.log"
    exit 1
}
# Aeneas exits with 0 even when it could not translate a function body.
(cd "$tmp" && aeneas -backend lean nucleus.llbc -split-files -dest out >aeneas.log 2>&1) || {
    tr '\r' '\n' <"$tmp/aeneas.log" | grep -v '^\[?25' | tail -40
    exit 1
}
if grep -q 'Error' "$tmp/aeneas.log"; then
    tr '\r' '\n' <"$tmp/aeneas.log" | grep -A6 'Error'
    exit 1
fi

if [ "${1:-}" = "--check" ]; then
    for f in "$tmp"/out/*.lean; do
        cmp -s "$f" "$root/refinement/Nucleus/$(basename "$f")" || {
            echo "refinement/Nucleus/$(basename "$f") is stale: run tools/translate_core.sh"
            exit 1
        }
    done
    echo "refinement/Nucleus is up to date"
else
    mkdir -p "$root/refinement/Nucleus"
    cp "$tmp"/out/*.lean "$root/refinement/Nucleus/"
    ls "$root/refinement/Nucleus"
fi
