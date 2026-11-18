#!/usr/bin/env python3
"""Mutation tests for the link between the Rust core and the Lean model.

Each mutant puts one bug into a copy of nucleus/src/lib.rs. The differential
test against the Lean model (nucleus/tests/model.rs) must then fail. A mutant
that survives is a bug the link would not notice.

Usage: tools/core_mutants.py
Exit status is 0 if the original passes and every mutant fails.
"""
import os
import pathlib
import re
import shutil
import subprocess
import sys
import tempfile

ROOT = pathlib.Path(__file__).resolve().parent.parent

# (name, text to replace, replacement). Each text must occur exactly once.
MUTANTS = [
    ("alloc: do not zero the frame", "                hw.zero_frame(f);\n", ""),
    ("alloc: ignore the limit", "if self.used[t] >= self.limit[t] {", "if false {"),
    ("release: skip the mapping count check", "if self.nmap[f] != 0 {", "if false {"),
    ("map: allow writable mappings of image frames",
     "Owner::Image(i) => self.grant[t][i] && !p.w,", "Owner::Image(i) => self.grant[t][i],"),
    ("map: ignore the image grant",
     "Owner::Image(i) => self.grant[t][i] && !p.w,", "Owner::Image(_) => !p.w,"),
    ("map: do not count the mapping", "                self.nmap[f] += 1;\n", ""),
    ("unmap: no TLB invalidation",
     "                self.nmap[e.frame] -= 1;\n                hw.tlb_invalidate(l);\n",
     "                self.nmap[e.frame] -= 1;\n"),
    ("preempt: do not save the registers",
     "self.saved[t][k] = Some(hw.read_regs(c));", "self.saved[t][k] = Some(0);"),
    ("dispatch: do not load the registers", "                hw.load_regs(c, r);\n", ""),
    ("dispatch: onto a core that is not idle", "if self.cur[c].is_some() {", "if false {"),
    ("reclaim_req: one frame below the floor",
     "above_floor - self.debt[t] < n {", "above_floor - self.debt[t] + 1 < n {"),
    ("stop: a tenant that owes nothing", "if self.debt[t] == 0 {", "if false {"),
    ("reap: a tenant that is not stopped", "if !self.stopped[t] {", "if false {"),
    ("reap: no TLB invalidation",
     "                            hw.tlb_invalidate(l);\n", ""),
    ("give_back: returned frames do not reduce the debt",
     "        self.debt[t] = self.debt[t].saturating_sub(1);\n", ""),
]


def run(crate: pathlib.Path, env: dict) -> tuple[bool, str]:
    """Run the crate's tests. Return (passed, first line of the failure)."""
    r = subprocess.run(["cargo", "test", "--quiet"], cwd=crate, env=env,
                       capture_output=True, text=True)
    if r.returncode == 0:
        return True, ""
    out = r.stdout + r.stderr
    m = re.search(r"panicked at [^\n]*\n([^\n]*)", out)
    if m:
        return False, m.group(1).strip()
    m = re.search(r"^error[^\n]*", out, re.M)
    return False, m.group(0) if m else "?"


def main() -> int:
    with tempfile.TemporaryDirectory() as d:
        crate = pathlib.Path(d) / "nucleus"
        shutil.copytree(ROOT / "nucleus", crate, ignore=shutil.ignore_patterns("target"))
        env = dict(os.environ, HOSTABI_LEAN_DIR=str(ROOT / "lean"),
                   CARGO_TARGET_DIR=str(pathlib.Path(d) / "target"))
        lib = crate / "src" / "lib.rs"
        src = lib.read_text()
        ok, why = run(crate, env)
        if not ok:
            print(f"original does not pass: {why}")
            return 1
        bad = 0
        for name, old, new in MUTANTS:
            if src.count(old) != 1:
                print(f"STALE     {name}: text occurs {src.count(old)} times")
                bad += 1
                continue
            lib.write_text(src.replace(old, new))
            ok, why = run(crate, env)
            if ok:
                print(f"SURVIVED  {name}")
                bad += 1
            else:
                print(f"killed    {name}\n            {why[:110]}")
        print(f"{len(MUTANTS) - bad} of {len(MUTANTS)} mutants killed")
        return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main())
