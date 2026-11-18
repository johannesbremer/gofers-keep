#!/usr/bin/env python3
"""Mutation tests for lean/HostAbi.lean.

Each mutant removes one check or one step from the nucleus model. The proofs
must then fail. A mutant that still checks means the theorems do not depend
on that check.

Usage: tools/lean_mutants.py [path/to/HostAbi.lean]
Exit status is 0 if the original checks and every mutant fails.
"""
import pathlib
import re
import subprocess
import sys
import tempfile

# (name, text to replace, replacement). Each text must occur exactly once.
MUTANTS = [
    ("alloc: hand out a frame that is not free",
     "if s.owner f = .free ∧ s.used t < s.limit t ∧ s.stopped t = false then",
     "if s.used t < s.limit t ∧ s.stopped t = false then"),
    ("alloc: do not zero the frame",
     "             mem := update s.mem f 0,\n", ""),
    ("release: skip the reverse-map check",
     "if s.owner f = .tenant t ∧ s.rmap f = [] then",
     "if s.owner f = .tenant t then"),
    ("map: replace an existing mapping",
     "if mayMap s t f p = true ∧ s.pt ⟨t, a, v⟩ = none then",
     "if mayMap s t f p = true then"),
    ("map: do not record the mapping in the reverse map",
     "    { s with pt := update s.pt ⟨t, a, v⟩ (some ⟨f, p⟩),\n"
     "             rmap := update s.rmap f (⟨t, a, v⟩ :: s.rmap f) }",
     "    { s with pt := update s.pt ⟨t, a, v⟩ (some ⟨f, p⟩) }"),
    ("map: allow writable mappings of image frames",
     "| .image i => s.grant t i && !p.w", "| .image i => s.grant t i"),
    ("unmap: no TLB invalidation",
     "             tlb := fun c l => if l = ⟨t, a, v⟩ then none else s.tlb c l,\n", ""),
    ("unmap: TLB invalidation on one core only",
     "tlb := fun c l => if l = ⟨t, a, v⟩ then none else s.tlb c l,",
     "tlb := fun c l => if c = 0 ∧ l = ⟨t, a, v⟩ then none else s.tlb c l,"),
    ("compute: change registers on a core running another tenant",
     "  | some (t', _) => if t' = t then { s with creg := update s.creg c r } else s",
     "  | some (t', _) => { s with creg := update s.creg c r }"),
    ("dispatch: onto a core that is not idle",
     "if s.cur c = none ∧ s.stopped t = false then", "if s.stopped t = false then"),
    ("dispatch: do not load the registers",
     "               creg := update s.creg c r,\n", ""),
    ("reclaimReq: ask for frames below the floor",
     "if s.floor t + s.debt t + n ≤ s.used t then", "if True then"),
    ("stop: a tenant that owes nothing",
     "if 0 < s.debt t then { s with stopped", "if True then { s with stopped"),
    ("reap: a tenant that is not stopped",
     "if s.stopped t = true ∧ s.owner f = .tenant t then", "if s.owner f = .tenant t then"),
    ("reap: no TLB invalidation",
     "             tlb := fun c l => dropFrame f (s.tlb c l),\n", ""),
    ("imgLoad: into a frame that is not free",
     "  if s.owner f = .free then\n    { s with owner := update s.owner f (.image i),",
     "  if True then\n    { s with owner := update s.owner f (.image i),"),
]


def check(src: str) -> tuple[bool, str]:
    """Run lean on `src`. Return (ok, name of the first failing theorem)."""
    with tempfile.TemporaryDirectory() as d:
        f = pathlib.Path(d) / "HostAbi.lean"
        f.write_text(src)
        r = subprocess.run(["lean", str(f)], capture_output=True, text=True)
    if r.returncode == 0:
        return True, ""
    m = re.search(r":(\d+):\d+: error", r.stdout + r.stderr)
    if not m:
        return False, "?"
    line = int(m.group(1))
    names = re.findall(r"^theorem (\S+)", "\n".join(src.split("\n")[:line]), re.M)
    return False, names[-1] if names else "?"


def main() -> int:
    default = pathlib.Path(__file__).resolve().parent.parent / "lean" / "HostAbi.lean"
    path = pathlib.Path(sys.argv[1]) if len(sys.argv) > 1 else default
    src = path.read_text()
    ok, where = check(src)
    if not ok:
        print(f"original does not check (first error in {where})")
        return 1
    bad = 0
    for name, old, new in MUTANTS:
        if src.count(old) != 1:
            print(f"STALE     {name}: text occurs {src.count(old)} times")
            bad += 1
            continue
        ok, where = check(src.replace(old, new))
        if ok:
            print(f"SURVIVED  {name}")
            bad += 1
        else:
            print(f"killed    {name}  (first error in {where})")
    print(f"{len(MUTANTS) - bad} of {len(MUTANTS)} mutants killed")
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main())
