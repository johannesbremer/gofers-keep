#!/usr/bin/env python3
"""Mutation tests for the proof in sfi-arm64/.

Each mutant drops or weakens one rule of the checker (sfi/Sfi/Rules.lean),
one entry of the decoder's whitelist (sfi/Sfi/Word.lean), or one assumption
about the layout (sfi-arm64/SfiArm64/Layout.lean). The proofs in sfi-arm64/
must then fail. A mutant that still checks means the theorems do not depend
on that rule.

One group is about what accepted code reads (Reads.lean): states count as
alike although more of them differs, or the guard zone may be read.

One group is about the nucleus's entry code (Entry.lean): another
instruction in its place, or less assumed of the handler and the frame.
One group is about what the nucleus may do to memory between two steps of
the tenant (Run.lean). The last is about the prologue, the way out and the
memory setup (EntryCode.lean, Exit.lean, Setup.lean).

The work is done on a copy in a temporary directory. The copy shares the
fetched engine (sfi-arm64/.lake/packages), so the engine is not fetched or
built again. Run `lake build` in sfi-arm64/ once before.

Usage, inside `nix develop`: tools/sfi_arm64_mutants.py [PART-OF-A-NAME ...]
Exit status is 0 if the original checks and every mutant fails.
"""
import pathlib
import re
import shutil
import subprocess
import sys
import tempfile

ROOT = pathlib.Path(__file__).resolve().parent.parent
RULES = "sfi/Sfi/Rules.lean"
WORD = "sfi/Sfi/Word.lean"
LAYOUT = "sfi-arm64/SfiArm64/Layout.lean"
ENTRY = "sfi-arm64/SfiArm64/Entry.lean"
ENTRY_CODE = "sfi-arm64/SfiArm64/EntryCode.lean"
RUN = "sfi-arm64/SfiArm64/Run.lean"
EXIT = "sfi-arm64/SfiArm64/Exit.lean"
SETUP = "sfi-arm64/SfiArm64/Setup.lean"
READS = "sfi-arm64/SfiArm64/Reads.lean"
FILES = [RULES, WORD, LAYOUT, ENTRY, ENTRY_CODE, RUN, EXIT, SETUP, READS]

RESERVED = "r == RT || r == RS || r == RA || r == RC || r == RB || r == LR || r == X18 || r == SP"
ADD_RULE = """    (if d == RA || d == RS then b == RB && sh == 0
     else if d == RT || d == LR then b == RC && sh == 2
     else !reserved d)"""
MOV_RULE = """    (if d == RA || d == RS then n == RA || n == RS
     else if d == RT || d == LR then n == RT || n == LR
     else !reserved d)"""

# (name, text to replace, replacement). Each text must occur exactly once in
# the three files together.
MUTANTS = [
    # The checker's rules. The same mutants as tools/sfi_mutants.py, without
    # those for `svc` and the toy machine's `install`, which have no
    # counterpart here.
    ("reads: states are alike whatever the code cache holds",
     "  cells : ∀ a : BitVec 64, validAddr L a.toNat ∨ inCode L a.toNat → t.mem.cells a = s.mem.cells a\n\ntheorem Alike.refl",
     "  cells : ∀ a : BitVec 64, validAddr L a.toNat → t.mem.cells a = s.mem.cells a\n\ntheorem Alike.refl"),
    ("reads: states are alike whatever the region holds",
     "  cells : ∀ a : BitVec 64, validAddr L a.toNat ∨ inCode L a.toNat → t.mem.cells a = s.mem.cells a\n\ntheorem Alike.refl",
     "  cells : ∀ a : BitVec 64, inCode L a.toNat → t.mem.cells a = s.mem.cells a\n\ntheorem Alike.refl"),
    ("reads: states are alike whatever the registers hold",
     "  rest : t = s.setMem t.mem\n", "  rest : t.pc = s.pc\n"),
    ("reads: the guard zone may be readable",
     "    (m.perm a).r = false ∧ (m.perm a).w = false ∧ (m.perm a).x = false",
     "    ((m.perm a).r = false ∨ True) ∧ (m.perm a).w = false ∧ (m.perm a).x = false"),
    ("whitelist: a logical immediate with any rotation",
     " && immr ≤ maskLevels n imms", ""),
    ("whitelist: a logical immediate whose element is all ones",
     "  imms % (maskLevels n imms + 1) != maskLevels n imms && immr ≤ maskLevels n imms",
     "  immr ≤ maskLevels n imms"),
    ("whitelist: a logical immediate without a test for its mask",
     "    else if maskOk (fld w 22 1) (fld w 10 6) (fld w 16 6) = false then none\n", ""),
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
    ("layout: guard zone may be smaller than an access",
     "guardMin : 8 ≤ guard", "guardMin : 1 ≤ guard"),
    # The whitelist. Each mutant lets through words that mean something else
    # on the real machine.
    ("add uxtw: any extension (sxtw and others)",
     "if w &&& 0xFFE0E000#32 = 0x8B204000#32 then", "if w &&& 0xFFE00000#32 = 0x8B200000#32 then"),
    ("add uxtw: shift amounts above 4",
     "if fld w 10 3 ≤ 4 then some (.addUxtw", "if fld w 10 3 ≤ 7 then some (.addUxtw"),
    ("ldr/str [xn, #off]: SIMD registers too",
     "else if w &&& 0x3F000000#32 = 0x39000000#32 then",
     "else if w &&& 0x3B000000#32 = 0x39000000#32 then"),
    ("ldr/str [xn, wm, uxtw]: any extension and a shifted index",
     "else if w &&& 0x3F20FC00#32 = 0x38204800#32 then",
     "else if w &&& 0x3F200C00#32 = 0x38200800#32 then"),
    ("mov: a shifted source is read as a plain mov",
     "else if w &&& 0xFFE0FFE0#32 = 0xAA0003E0#32 then",
     "else if w &&& 0xFFE003E0#32 = 0xAA0003E0#32 then"),
    ("add/sub shifted: the reserved shift is let through",
     "if fld w 22 2 = 3 then none\n    else some (.alu",
     "if fld w 22 2 = 4 then none\n    else some (.alu"),
    ("movn/movz/movk: the unallocated opc is let through",
     "0x92800000#32 then\n    if fld w 29 2 = 1 then none",
     "0x92800000#32 then\n    if fld w 29 2 = 4 then none"),
    ("32-bit movn/movz/movk: the unallocated opc is let through",
     "0x12800000#32 then\n    if fld w 29 2 = 1 then none",
     "0x12800000#32 then\n    if fld w 29 2 = 4 then none"),
    ("b.cond: bit 4 not checked",
     "else if w &&& 0xFF000010#32 = 0x54000000#32 then",
     "else if w &&& 0xFF000000#32 = 0x54000000#32 then"),
    ("br: other bits of the word not checked",
     "else if w &&& 0xFFFFFC1F#32 = 0xD61F0000#32 then",
     "else if w &&& 0xFFFFFC00#32 = 0xD61F0000#32 then"),
    ("regSp: sp is read as a general-purpose register",
     "if fld w lo 5 = 31 then none else some (fld w lo 5)",
     "if fld w lo 5 = 32 then none else some (fld w lo 5)"),
    ("whitelist: 32-bit logical with a shift no CPU has",
     "    if fld w 10 6 < 32 then some (.alu w.toNat (regZr w 0) (regZr w 5) (regZr w 16)) else none",
     "    if fld w 10 6 < 64 then some (.alu w.toNat (regZr w 0) (regZr w 5) (regZr w 16)) else none"),
    ("whitelist: 32-bit move wide into the upper half",
     "else if fld w 21 2 < 2 then some", "else if fld w 21 2 < 4 then some"),
    ("whitelist: 32-bit add/sub with a rotation",
     "  else if w &&& 0x9F200000#32 = 0x0B000000#32 then\n    if fld w 22 2 = 3 then none",
     "  else if w &&& 0x9F200000#32 = 0x0B000000#32 then\n    if fld w 22 2 = 4 then none"),
    ("whitelist: logical with an immediate may write sp",
     "      match regSp w 0 with\n      | some d => some (.alu w.toNat d (regZr w 5) (regZr w 5))\n      | none => none",
     "      match some (regZr w 0) with\n      | some d => some (.alu w.toNat d (regZr w 5) (regZr w 5))\n      | none => none"),
    ("whitelist: 32-bit logical with a 64-bit mask",
     "    if fld w 31 1 = 0 ∧ fld w 22 1 = 1 then none\n    else if maskOk",
     "    if fld w 31 1 = 0 ∧ fld w 22 1 = 2 then none\n    else if maskOk"),
    ("whitelist: bit-field move with an operation that does not exist",
     "if fld w 29 2 = 3 ∨ fld w 31 1 ≠ fld w 22 1 then none",
     "if fld w 31 1 ≠ fld w 22 1 then none"),
    ("whitelist: bit-field move whose width bits disagree",
     "if fld w 29 2 = 3 ∨ fld w 31 1 ≠ fld w 22 1 then none",
     "if fld w 29 2 = 3 then none"),
    ("whitelist: 32-bit bit-field move with a field that is too large",
     "else if fld w 31 1 = 0 ∧ (32 ≤ fld w 16 6 ∨ 32 ≤ fld w 10 6) then none",
     "else if fld w 31 1 = 0 ∧ 32 ≤ fld w 16 6 then none"),
    ("whitelist: high multiplication with a fourth register",
     "((fld w 21 3 = 2 ∨ fld w 21 3 = 6) ∧ fld w 15 1 = 0 ∧ fld w 10 5 = 31))) then",
     "((fld w 21 3 = 2 ∨ fld w 21 3 = 6) ∧ fld w 15 1 = 0))) then"),
    ("whitelist: 32-bit long multiplication",
     "        (fld w 31 1 = 1 ∧ (fld w 21 3 = 1 ∨ fld w 21 3 = 5 ∨",
     "        (fld w 31 1 ≤ 1 ∧ (fld w 21 3 = 1 ∨ fld w 21 3 = 5 ∨"),
    ("whitelist: add with an extended register may write sp",
     "          match regSp w 0 with\n          | some d => some (.alu w.toNat d n (regZr w 16))\n          | none => none",
     "          match some (regZr w 0) with\n          | some d => some (.alu w.toNat d n (regZr w 16))\n          | none => none"),
    ("whitelist: add with an extended register and a shift that does not exist",
     "    if 4 < fld w 10 3 then none", "    if 7 < fld w 10 3 then none"),
    ("whitelist: checksum instructions read as two-source arithmetic",
     "(8 ≤ fld w 10 6 ∧ fld w 10 6 ≤ 11) then", "(8 ≤ fld w 10 6 ∧ fld w 10 6 ≤ 23) then"),
    ("whitelist: 32-bit rev of 64 bits",
     "(fld w 10 6 = 3 ∧ fld w 31 1 = 1) ∨", "fld w 10 6 = 3 ∨"),
    ("whitelist: extr whose width bits disagree",
     "    if fld w 31 1 ≠ fld w 22 1 ∨ fld w 21 1 = 1 then none",
     "    if fld w 21 1 = 1 then none"),
    ("whitelist: 32-bit extr with a position that is too large",
     "    else if fld w 31 1 = 0 ∧ 32 ≤ fld w 10 6 then none\n    else some (.alu w.toNat (regZr w 0) (regZr w 5) (regZr w 16))\n  -- rbit",
     "    else if fld w 31 1 = 0 ∧ 64 ≤ fld w 10 6 then none\n    else some (.alu w.toNat (regZr w 0) (regZr w 5) (regZr w 16))\n  -- rbit"),
    ("whitelist: conditional compare writes a register",
     "0x3A400000#32 then\n    some (.alu w.toNat XZR (regZr w 5) (regZr w 5))",
     "0x3A400000#32 then\n    some (.alu w.toNat (regZr w 0) (regZr w 5) (regZr w 5))"),
    ("whitelist: tbz with the offset of cbz",
     "    some (.bcond w.toNat (brOff w 5 14))", "    some (.bcond w.toNat (brOff w 5 19))"),
    # What the proof assumes about the layout on the real machine.
    ("layout: the code cache may start at address 0",
     "codePos : 0 < L.codeBase", "codePos : 0 ≤ L.codeBase"),
    ("layout: the guard zone may run past the end of the address space",
     "data : L.base + dataSize + L.guard ≤ 2 ^ 64", "data : L.base + dataSize ≤ 2 ^ 64"),
    ("layout: the code cache may run past the end of the address space",
     "code : L.codeBase + codeSize ≤ 2 ^ 64", "code : L.codeBase ≤ 2 ^ 64"),
    ("memory: the guard zone may be writable",
     "(m.perm a).r = false ∧ (m.perm a).w = false ∧ (m.perm a).x = false",
     "(m.perm a).r = false ∧ (m.perm a).r = false ∧ (m.perm a).x = false"),
    ("memory: the code cache may be writable and not executable",
     "inCode L a.toNat → m.perm a = some Perm.rx", "inCode L a.toNat → m.perm a = some Perm.rw"),
    ("code cache: any word may be in it",
     "acceptsWord L a w = true ∨ w = 0#32", "acceptsWord L a w = true ∨ w = w"),
    ("code cache: a system call may be in it",
     "acceptsWord L a w = true ∨ w = 0#32", "acceptsWord L a w = true ∨ w = 0xD4000001#32"),
    # The entry code, and what its proof assumes of the handler and the frame.
    ("entry code: the target is taken from x1",
     "-- cbz  x0, exit\n  0xAA0003F8#32, -- mov  x24, x0",
     "-- cbz  x0, exit\n  0xAA0103F8#32, -- mov  x24, x1"),
    ("entry code: jumps through x0, not through the guarded register",
     "0xD61F0300#32  -- br   x24\n]\n\n/-- Where the handler's",
     "0xD61F0000#32  -- br   x0\n]\n\n/-- Where the handler's"),
    ("entry code: the link register is not set",
     "-- mov  x24, x0\n  0xAA0003FE#32, -- mov  x30, x0\n  0xD61F0300#32  -- br   x24\n]\n\n/-- Where",
     "-- mov  x24, x0\n  0xAA0003F1#32, -- mov  x17, x0\n  0xD61F0300#32  -- br   x24\n]\n\n/-- Where"),
    ("entry code: the handler's address from another place",
     "0x580002D1#32, -- ldr  x17, handler", "0x580002F1#32, -- ldr  x17, handler + 4"),
    ("entry code: the handler's address is somewhere else in the binary",
     "def handlerOffset : Nat := 96", "def handlerOffset : Nat := 104"),
    ("start code: the region base from the wrong argument",
     "0xAA0403FC#32, -- mov  x28, x4", "0xAA0303FC#32, -- mov  x28, x3"),
    ("start code: the code base from the wrong argument",
     "0xAA0303FB#32, -- mov  x27, x3", "0xAA0403FB#32, -- mov  x27, x4"),
    ("start code: jumps through x0, not through the guarded register",
     "0xD61F0300#32  -- br   x24\n]\n\n/-- The way out of the sandbox",
     "0xD61F0000#32  -- br   x0\n]\n\n/-- The way out of the sandbox"),
    ("entry slot: jumps somewhere else",
     "def slotOffset : BitVec 64 := 0xFFFFFFFFFFFFC000#64",
     "def slotOffset : BitVec 64 := 0xFFFFFFFFFFFFC004#64"),
    ("handler: need not keep x28 (region base)",
     "rb : greg r RB = greg c RB", "rb : greg r RB = greg r RB"),
    ("handler: need not keep x27 (code base)",
     "rc : greg r RC = greg c RC", "rc : greg r RC = greg r RC"),
    ("handler: need not keep x26 (data address)",
     "ra : greg r RA = greg c RA", "ra : greg r RA = greg r RA"),
    ("handler: need not keep x25 (guest stack pointer)",
     "rs : greg r RS = greg c RS", "rs : greg r RS = greg r RS"),
    ("handler: need not keep sp", "  sp : r.sp = c.sp\n", "  sp : r.sp = r.sp\n"),
    ("handler: need not return to its caller",
     "pc : r.pc = greg c LR", "pc : r.pc = r.pc"),
    ("handler: may return any address",
     "target : validPc L (greg r 0).toNat", "target : validPc L (greg r 0).toNat ∨ True"),
    ("handler: may leave anything in the code cache",
     "  codeOk : CodeOk progS L r.mem\n", "  codeOk : CodeOk progS L r.mem ∨ True\n"),
    ("stack: need not be writable",
     "rw : ∀ i, i < 16 → m.perm (F + BitVec.ofNat 64 i) = some Perm.rw",
     "rw : ∀ i, i < 16 → m.perm (F + BitVec.ofNat 64 i) = some Perm.ro"),
    ("entry code: the handler's address may be on writable memory",
     "litPerm : ∀ i, i < 8 → m.perm (E + BitVec.ofNat 64 (96 + i)) = some Perm.rx",
     "litPerm : ∀ i, i < 8 → m.perm (E + BitVec.ofNat 64 (96 + i)) = some Perm.rw"),
    ("stack: sp need not be a multiple of 16",
     "aligned : F.toNat % 16 = 0", "aligned : F.toNat % 8 = 0"),
    # What the nucleus may do to memory.
    ("memory: mapping in the region may reach the code cache",
     "(hcells : ∀ a : BitVec 64, ¬ validAddr L a.toNat → m.cells a = s.mem.cells a) :",
     "(hcells : ∀ a : BitVec 64, ¬ validAddr L a.toNat → ¬ inCode L a.toNat →\n"
     "        m.cells a = s.mem.cells a) :"),
    ("memory: mapping in the region may reach the guard zone",
     "(hcells : ∀ a : BitVec 64, ¬ validAddr L a.toNat → m.cells a = s.mem.cells a) :",
     "(hcells : ∀ a : BitVec 64, ¬ validAddr L a.toNat → ¬ inGuardZone L a.toNat →\n"
     "        m.cells a = s.mem.cells a) :"),
    ("memory: mapping may reach anything",
     "(hcells : ∀ a : BitVec 64, ¬ validAddr L a.toNat → m.cells a = s.mem.cells a) :",
     "(hcells : ∀ a : BitVec 64, ¬ validAddr L a.toNat → m.cells a = m.cells a) :"),
    ("memory: installing code may change permissions of the code cache",
     "(hperm : ∀ a : BitVec 64, m.perm a = s.mem.perm a)",
     "(hperm : ∀ a : BitVec 64, ¬ inCode L a.toNat → m.perm a = s.mem.perm a)"),
    ("layout: the code cache may overlap the region",
     "  apart : L.base + dataSize + L.guard ≤ L.codeBase ∨ L.codeBase + codeSize ≤ L.base\n",
     "  apart : True\n"),
    ("mrs: the fifteen system registers next to the flags too",
     "else if w &&& 0xFFFFFFE0#32 = 0xD53B4200#32 then\n    some (.alu w.toNat (regZr w 0) XZR XZR)",
     "else if w &&& 0xFFFFF0E0#32 = 0xD53B4000#32 then\n    some (.alu w.toNat (regZr w 0) XZR XZR)"),
    ("mrs nzcv: counts as writing no register",
     "else if w &&& 0xFFFFFFE0#32 = 0xD53B4200#32 then\n    some (.alu w.toNat (regZr w 0) XZR XZR)",
     "else if w &&& 0xFFFFFFE0#32 = 0xD53B4200#32 then\n    some (.alu w.toNat XZR XZR XZR)"),
    ("msr: the fifteen system registers next to the flags too",
     "else if w &&& 0xFFFFFFE0#32 = 0xD51B4200#32 then",
     "else if w &&& 0xFFFFF0E0#32 = 0xD51B4000#32 then"),
    # The prologue, the way out, the memory setup.
    ("way out: loads x29 and x30 from the slots of x27 and x28",
     "0xA9457BFD#32, -- ldp  x29, x30, [sp, #80]", "0xA9447BFD#32, -- ldp  x29, x30, [sp, #64]"),
    ("way out: takes sp back by 144 bytes only",
     "0x910283FF#32, -- add  sp, sp, #160", "0x910243FF#32, -- add  sp, sp, #144"),
    ("way out: returns through x29",
     "0xD65F03C0#32  -- ret", "0xD65F03A0#32  -- ret x29"),
    ("prologue: saves x19 and x20 in place of x21 and x22",
     "0xA9015BF5#32, -- stp  x21, x22, [sp, #16]", "0xA90153F3#32, -- stp  x19, x20, [sp, #16]"),
    ("prologue: a frame of 144 bytes",
     "0xD10283FF#32, -- sub  sp, sp, #160", "0xD10243FF#32, -- sub  sp, sp, #144"),
    ("stack: the 176 bytes need not be writable",
     "rw : ∀ i, i < n → m.perm (B + BitVec.ofNat 64 i) = some Perm.rw",
     "rw : ∀ i, i < n → m.perm (B + BitVec.ofNat 64 i) = some Perm.ro"),
    ("page: may be writable",
     "perm : ∀ i, i < 180 → m.perm (E + BitVec.ofNat 64 i) = some Perm.rx",
     "perm : ∀ i, i < 180 → m.perm (E + BitVec.ofNat 64 i) = some Perm.rw"),
    ("setup: reserved code memory need not be empty",
     "m2.perm x = some Perm.rx ∧ m2.isLazyFree x = false ∧ m2.read8 x = 0#8)",
     "m2.perm x = some Perm.rx ∧ m2.isLazyFree x = false ∧ True)"),
    ("setup: the nucleus's page may lie in the region",
     "(hapart : L.base + dataSize + L.guard ≤ page ∨ L.codeBase + codeSize ≤ L.base)",
     "(hapart : True)"),
    ("setup: the region's memory may be accessible",
     "(m1.perm x).r = false ∧ (m1.perm x).w = false ∧ (m1.perm x).x = false)",
     "True)"),
    # The floating-point and vector part of the whitelist (decodeFp and
    # decodeVec): an encoding the engine does not execute, or a write of a
    # general-purpose register that the rules are not told of.
    ("vector: a floating-point vector operation (fmaxnm)",
     "  op == 3 ||\n  (!(size == 3 && q == 0) &&", "  op == 3 || op == 24 ||\n  (!(size == 3 && q == 0) &&"),
    ("vector: a floating-point compare of two registers",
     "  (op == 28 && size == 2)", "  (op == 28 && size == 2) || (op == 12 && 2 ≤ size)"),
    ("vector: a floating-point maximum across the lanes",
     "(op == 3 || (u == 0 && op == 27) || op == 10 || op == 26)",
     "(op == 3 || (u == 0 && op == 27) || op == 10 || op == 26 || op == 12)"),
    ("vector: an immediate with the bit no form has",
     "if immh == 0 then opc % 2 == 0 &&", "if immh == 0 then opc % 2 == opc % 2 &&"),
    ("vector: umov with an imm5 that names no element",
     "  imm5 % 16 != 0 && op == 0 &&\n    ((imm4 == 7", "  op == 0 &&\n    ((imm4 == 7"),
    ("vector: ins of a register into the lower half only",
     "((imm4 == 1 && !(insSize imm5 == 64 && q == 0)) || (q == 1 && imm4 == 3))",
     "((imm4 == 1 && !(insSize imm5 == 64 && q == 0)) || imm4 == 3)"),
    ("vector: umov writes no register for the rules",
     "    if insToGpr (fld w 30 1) (fld w 29 1) (fld w 16 5) (fld w 11 4) then\n      some (.alu w.toNat (regZr w 0) XZR XZR)",
     "    if insToGpr (fld w 30 1) (fld w 29 1) (fld w 16 5) (fld w 11 4) then\n      some (.alu w.toNat XZR XZR XZR)"),
    ("vector: fmov into a register writes none for the rules",
     "    if fmovToGpr (fld w 31 1) (fld w 22 2) (fld w 19 2) (fld w 16 3) then\n      some (.alu w.toNat (regZr w 0) XZR XZR)",
     "    if fmovToGpr (fld w 31 1) (fld w 22 2) (fld w 19 2) (fld w 16 3) then\n      some (.alu w.toNat XZR XZR XZR)"),
    ("vector: fcvtzs with a fixed point writes no register for the rules",
     "    if okFixed true (fld w 31 1) (fld w 22 2) (fld w 19 2) (fld w 16 3) (fld w 10 6) then\n      some (.alu w.toNat (regZr w 0) XZR XZR)",
     "    if okFixed true (fld w 31 1) (fld w 22 2) (fld w 19 2) (fld w 16 3) (fld w 10 6) then\n      some (.alu w.toNat XZR XZR XZR)"),
    ("vector: fmov of half precision",
     "(sf == 1 && ftype == 2 && rmode == 1)", "(sf == 1 && 2 ≤ ftype && rmode == 1)"),
    ("vector: dup into a scalar with an imm5 that names no element",
     "if fld w 16 5 % 16 = 0 then none else", "if False then none else"),
    ("vector: uzp with the opcode no form has",
     "if (fld w 12 3 = 0 ∨ fld w 12 3 = 4) ∨", "if (fld w 12 3 = 4) ∨"),
    ("vector: ext of 8 bytes beyond the half", "if fld w 30 1 = 0 ∧ 8 ≤ fld w 11 4 then none",
     "if False then none"),
    ("vector: pmull of 16 bits", "if fld w 22 2 = 0 ∨ fld w 22 2 = 3 then",
     "if fld w 22 2 ≠ 2 then"),
    ("vector: sqdmull, which the engine does not model",
     "(fld w 12 4 ≤ 8 ∨ fld w 12 4 = 10 ∨ fld w 12 4 = 12)",
     "(fld w 12 4 ≤ 9 ∨ fld w 12 4 = 10 ∨ fld w 12 4 = 12)"),
    ("vector: sha with the opcode no form has", "if fld w 12 3 = 7 then none else",
     "if False then none else"),
    ("fp: an opcode of two sources no form has", "if fld w 22 2 < 2 ∧ fld w 12 4 ≤ 8 then",
     "if fld w 22 2 < 2 ∧ fld w 12 4 ≤ 9 then"),
    ("fp: frint with the opcode no form has", "op ≤ 15 && op != 13", "op ≤ 15 && op != 99"),
    ("fp: compare with the opcode no form has", "if fld w 22 2 < 2 ∧ fld w 14 2 = 0 ∧",
     "if fld w 22 2 < 2 ∧ fld w 14 2 ≤ 1 ∧"),
    ("fp: fmadd of half precision",
     "  else if w &&& 0xFF000000#32 = 0x1F000000#32 then\n    if fld w 22 2 < 2 then",
     "  else if w &&& 0xFF000000#32 = 0x1F000000#32 then\n    if fld w 22 2 < 4 then"),
    ("checksum: 64 bits of data in the 32-bit form", "    if ((fld w 31 1 == 1) == (fld w 10 2 == 3)) = true then",
     "    if True then"),
    ("fp: fixed point of 32 bits with a scale no form has", "  !(sf == 0 && scale < 32) && ftype < 2 &&",
     "  ftype < 2 &&"),
]


def build(top: pathlib.Path) -> tuple[bool, str]:
    """Build sfi-arm64. Return (ok, where the first error is)."""
    pkg = top / "sfi-arm64"
    r = subprocess.run(["lake", "build"], cwd=pkg, capture_output=True, text=True)
    if r.returncode == 0:
        return True, ""
    m = re.search(r"error: (\S+\.lean):(\d+):\d+", r.stdout + r.stderr)
    if not m:
        return False, "?"
    path = (pkg / m.group(1)).resolve()
    src = path.read_text()
    head = "\n".join(src.split("\n")[:int(m.group(2))])
    names = re.findall(r"^(?:private )?(?:theorem|def|instance|structure) (\S+)", head, re.M)
    where = names[-1] if names else "?"
    return False, f"{where} in {path.name}"


def main() -> int:
    with tempfile.TemporaryDirectory() as d:
        top = pathlib.Path(d)
        for pkg in ["sfi", "sfi-arm64"]:
            shutil.copytree(ROOT / pkg, top / pkg, ignore=shutil.ignore_patterns(".lake"))
        packages = ROOT / "sfi-arm64" / ".lake" / "packages"
        if not packages.is_dir():
            print("run `lake build` in sfi-arm64/ first, to fetch the engine")
            return 1
        (top / "sfi-arm64" / ".lake").mkdir()
        (top / "sfi-arm64" / ".lake" / "packages").symlink_to(packages)
        srcs = {f: (top / f).read_text() for f in FILES}
        ok, where = build(top)
        if not ok:
            print(f"original does not check (first error in {where})")
            return 1
        bad = 0
        only = sys.argv[1:]
        for name, old, new in MUTANTS:
            if only and not any(o in name for o in only):
                continue
            hits = [f for f in FILES if srcs[f].count(old) == 1]
            total = sum(srcs[f].count(old) for f in FILES)
            if total != 1:
                print(f"STALE     {name}: text occurs {total} times")
                bad += 1
                continue
            f = hits[0]
            (top / f).write_text(srcs[f].replace(old, new))
            ok, where = build(top)
            (top / f).write_text(srcs[f])
            if ok:
                print(f"SURVIVED  {name}")
                bad += 1
            else:
                print(f"killed    {name}  (first error in {where})")
            sys.stdout.flush()
        if only:
            print(f"{bad} of the selected mutants survived or were stale")
        else:
            print(f"{len(MUTANTS) - bad} of {len(MUTANTS)} mutants killed")
        return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main())
