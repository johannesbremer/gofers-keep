#!/bin/sh
# Translate the proven Rust crates to Lean with Charon and Aeneas:
#   nucleus/  ->  refinement/Nucleus/
#   checker/  ->  refinement/Checker/
# The results are checked in. Run inside `nix develop`.
#
#   tools/translate_core.sh          regenerate
#   tools/translate_core.sh --check  fail if the checked-in files are stale
set -eu
root=$(cd "$(dirname "$0")/.." && pwd)
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
status=0

translate() {
    crate=$1
    dest=$2
    mkdir -p "$tmp/$crate"
    (cd "$root/$crate" && charon cargo --preset=aeneas --dest-file "$tmp/$crate/$crate.llbc" >"$tmp/$crate/charon.log" 2>&1) || {
        cat "$tmp/$crate/charon.log"
        exit 1
    }
    # Aeneas exits with 0 even when it could not translate a function body.
    (cd "$tmp/$crate" && aeneas -backend lean "$crate.llbc" -split-files -dest out >aeneas.log 2>&1) || {
        tr '\r' '\n' <"$tmp/$crate/aeneas.log" | grep -v '^\[?25' | tail -40
        exit 1
    }
    if grep -q 'Error' "$tmp/$crate/aeneas.log"; then
        tr '\r' '\n' <"$tmp/$crate/aeneas.log" | grep -A6 'Error'
        exit 1
    fi
    if [ "$mode" = "--check" ]; then
        for f in "$tmp/$crate"/out/*.lean; do
            cmp -s "$f" "$root/refinement/$dest/$(basename "$f")" || {
                echo "refinement/$dest/$(basename "$f") is stale: run tools/translate_core.sh"
                status=1
            }
        done
    else
        mkdir -p "$root/refinement/$dest"
        cp "$tmp/$crate"/out/*.lean "$root/refinement/$dest/"
        echo "refinement/$dest: $(cd "$tmp/$crate/out" && ls | tr '\n' ' ')"
    fi
}

mode=${1:-}
translate nucleus Nucleus
translate checker Checker
if [ "$mode" = "--check" ] && [ "$status" = 0 ]; then
    echo "refinement/Nucleus and refinement/Checker are up to date"
fi
exit "$status"
