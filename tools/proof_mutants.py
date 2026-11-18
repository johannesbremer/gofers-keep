#!/usr/bin/env python3
"""Mutation tests for the proof that the Rust core matches the Lean model.

Each mutant puts one bug into nucleus/src/lib.rs (the same bugs as
tools/core_mutants.py). The core is translated to Lean again and the proofs in
refinement/ are rebuilt. They must fail. A mutant that survives is a bug the
proof does not rule out.

The mutants are applied in place, because refinement/ needs its fetched
libraries. The original files are restored afterwards, also on failure.

Usage, inside `nix develop`: tools/proof_mutants.py
Exit status is 0 if the original builds and every mutant fails.
"""
import pathlib
import re
import subprocess
import sys

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
from core_mutants import MUTANTS, ROOT  # noqa: E402

LIB = ROOT / "nucleus" / "src" / "lib.rs"
GENERATED = [ROOT / "refinement" / "Nucleus" / f
             for f in ("Funs.lean", "Types.lean", "FunsExternal_Template.lean")]


def build() -> tuple[bool, str]:
    """Translate the core and build the proofs. Return (ok, where it failed)."""
    r = subprocess.run([str(ROOT / "tools" / "translate_core.sh")],
                       capture_output=True, text=True)
    if r.returncode != 0:
        return False, "translation: " + (r.stdout + r.stderr).strip().splitlines()[-1][:90]
    r = subprocess.run(["lake", "build"], cwd=ROOT / "refinement",
                       capture_output=True, text=True)
    if r.returncode == 0:
        return True, ""
    m = re.search(r"error: (Refinement/\w+\.lean|Nucleus/\w+\.lean):(\d+)", r.stdout + r.stderr)
    return False, f"{m.group(1)}:{m.group(2)}" if m else "?"


def main() -> int:
    saved = {p: p.read_text() for p in [LIB, *GENERATED]}
    src = saved[LIB]
    bad = 0
    try:
        ok, where = build()
        if not ok:
            print(f"original does not build ({where})")
            return 1
        for name, old, new in MUTANTS:
            if src.count(old) != 1:
                print(f"STALE     {name}: text occurs {src.count(old)} times")
                bad += 1
                continue
            LIB.write_text(src.replace(old, new))
            ok, where = build()
            if ok:
                print(f"SURVIVED  {name}")
                bad += 1
            else:
                print(f"killed    {name}  ({where})")
            sys.stdout.flush()
    finally:
        for p, text in saved.items():
            p.write_text(text)
    print(f"{len(MUTANTS) - bad} of {len(MUTANTS)} mutants killed")
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main())
