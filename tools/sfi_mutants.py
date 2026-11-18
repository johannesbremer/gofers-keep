#!/usr/bin/env python3
"""Mutation tests for the SFI checker in sfi/.

Each mutant drops or weakens one rule of the checker, or one part of the
definitions it relies on. The proofs must then fail. A mutant that still
checks means the theorems do not depend on that rule.

Usage, inside `nix develop`: tools/sfi_mutants.py
Exit status is 0 if the original checks and every mutant fails.
"""
import pathlib
import re
import shutil
import subprocess
import sys
import tempfile

ROOT = pathlib.Path(__file__).resolve().parent.parent
FILES = ["Sfi/Rules.lean", "Sfi/Machine.lean"]

RESERVED = "r == RT || r == RS || r == RA || r == RC || r == RB || r == LR || r == X18 || r == SP"
ADD_RULE = """    (if d == RA || d == RS then b == RB && sh == 0
     else if d == RT || d == LR then b == RC && sh == 2
     else !reserved d)"""
MOV_RULE = """    (if d == RA || d == RS then n == RA || n == RS
     else if d == RT || d == LR then n == RT || n == LR
     else !reserved d)"""

# (name, text to replace, replacement). Each text must occur exactly once.
MUTANTS = [
    ("ldr: load into a reserved register",
     "| .ldr t m => !reserved t && modeOk L m && fall", "| .ldr _ m => modeOk L m && fall"),
    ("ldr: any addressing mode",
     "| .ldr t m => !reserved t && modeOk L m && fall", "| .ldr t _ => !reserved t && fall"),
    ("str: any addressing mode", "| .str _ m => modeOk L m && fall", "| .str _ _ => fall"),
    ("[xb, #off]: any base register",
     "((b == RA || b == RS) && decide (off + 8 ≤ L.guard)) ||",
     "decide (off + 8 ≤ L.guard) ||"),
    ("[xb, #off]: offset not bounded by the guard zone",
     "((b == RA || b == RS) && decide (off + 8 ≤ L.guard)) ||", "(b == RA || b == RS) ||"),
    ("[xb, #off]: offset bound ignores the width of the access",
     "decide (off + 8 ≤ L.guard)", "decide (off ≤ L.guard)"),
    ("[x28, #off]: offset from the region base not bounded",
     "(b == RB && decide (off + 8 ≤ dataSize))", "(b == RB)"),
    ("[xb, wn, uxtw]: any base register", "| .uxtw b _ => b == RB", "| .uxtw _ _ => true"),
    ("data guard: any base register",
     "then b == RB && sh == 0", "then sh == 0"),
    ("data guard: any shift", "then b == RB && sh == 0", "then b == RB"),
    ("code guard: any base register", "then b == RC && sh == 2", "then sh == 2"),
    ("code guard: any shift", "then b == RC && sh == 2", "then b == RC"),
    ("add: may write the base registers",
     ADD_RULE, ADD_RULE.replace("else !reserved d)", "else true)")),
    ("mov: any source into a data-address register",
     "then n == RA || n == RS", "then true"),
    ("mov: any source into a code-address register",
     "then n == RT || n == LR", "then true"),
    ("mov: may write the base registers",
     MOV_RULE, MOV_RULE.replace("else !reserved d)", "else true)")),
    ("alu: may write a reserved register",
     "| .alu _ d _ _ => !reserved d && fall", "| .alu _ _ _ _ => fall"),
    ("b: target not checked",
     "| .b off => decide (validPc L (target a off))", "| .b _ => true"),
    ("b.cond: target not checked",
     "| .bcond _ off => decide (validPc L (target a off)) && fall", "| .bcond _ _ => fall"),
    ("bl: target not checked",
     "| .bl off => decide (validPc L (target a off)) && fall", "| .bl _ => fall"),
    ("bl: return address not checked",
     "| .bl off => decide (validPc L (target a off)) && fall",
     "| .bl off => decide (validPc L (target a off))"),
    ("br: any register", "| .br r => r == RT || r == LR", "| .br _ => true"),
    ("blr: any register", "| .blr r => (r == RT || r == LR) && fall", "| .blr _ => fall"),
    ("blr: return address not checked",
     "| .blr r => (r == RT || r == LR) && fall", "| .blr r => (r == RT || r == LR)"),
    ("svc: resume address not checked", "| .svc _ => fall", "| .svc _ => true"),
    ("no instruction's fall-through is checked",
     "let fall := decide (validPc L (a + 4))", "let fall := true"),
    ("reserved: x24 (code target) is free", RESERVED, RESERVED.replace("r == RT || ", "")),
    ("reserved: x25 (guest stack pointer) is free", RESERVED, RESERVED.replace("r == RS || ", "")),
    ("reserved: x26 (data address) is free", RESERVED, RESERVED.replace("r == RA || ", "")),
    ("reserved: x27 (code base) is free", RESERVED, RESERVED.replace("r == RC || ", "")),
    ("reserved: x28 (region base) is free", RESERVED, RESERVED.replace("r == RB || ", "")),
    ("reserved: x30 (link register) is free", RESERVED, RESERVED.replace("r == LR || ", "")),
    ("host register: x18 may be written", RESERVED, RESERVED.replace("r == X18 || ", "")),
    ("host register: sp may be written", RESERVED, RESERVED.replace(" || r == SP", "")),
    ("install: without asking the checker",
     "if validPc L a ∧ accepts L a i = true then", "if validPc L a then"),
    ("layout: guard zone may be smaller than an access",
     "guardMin : 8 ≤ guard", "guardMin : 1 ≤ guard"),
]


def build(pkg: pathlib.Path) -> tuple[bool, str]:
    """Build the package. Return (ok, where the first error is)."""
    r = subprocess.run(["lake", "build"], cwd=pkg, capture_output=True, text=True)
    if r.returncode == 0:
        return True, ""
    m = re.search(r"error: (Sfi/\w+\.lean):(\d+):\d+", r.stdout + r.stderr)
    if not m:
        return False, "?"
    src = (pkg / m.group(1)).read_text()
    head = "\n".join(src.split("\n")[:int(m.group(2))])
    names = re.findall(r"^(?:private )?(?:theorem|def|instance) (\S+)", head, re.M)
    where = names[-1] if names else "?"
    if "\nexample " in head and head.rfind("\nexample ") > head.rfind(where):
        where = "an example"
    return False, f"{where} in {m.group(1)}"


def main() -> int:
    with tempfile.TemporaryDirectory() as d:
        pkg = pathlib.Path(d) / "sfi"
        shutil.copytree(ROOT / "sfi", pkg, ignore=shutil.ignore_patterns(".lake"))
        srcs = {f: (pkg / f).read_text() for f in FILES}
        ok, where = build(pkg)
        if not ok:
            print(f"original does not check (first error in {where})")
            return 1
        bad = 0
        for name, old, new in MUTANTS:
            hits = [f for f in FILES if srcs[f].count(old) == 1]
            total = sum(srcs[f].count(old) for f in FILES)
            if total != 1:
                print(f"STALE     {name}: text occurs {total} times")
                bad += 1
                continue
            f = hits[0]
            (pkg / f).write_text(srcs[f].replace(old, new))
            ok, where = build(pkg)
            (pkg / f).write_text(srcs[f])
            if ok:
                print(f"SURVIVED  {name}")
                bad += 1
            else:
                print(f"killed    {name}  (first error in {where})")
            sys.stdout.flush()
        print(f"{len(MUTANTS) - bad} of {len(MUTANTS)} mutants killed")
        return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main())
