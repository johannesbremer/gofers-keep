#!/usr/bin/env python3
"""Mutation tests for the Rust checker, the gate with its count of a
tenant's memory and its note of where a tenant's sandboxes lie, and the
two decisions that the gate asks before the host layer acts (checker/src/).

Each mutant puts one bug into the checker, the layout constructor, the
gate, the account of memory or one of the two decisions. Two things must then fail:
  * the tests: the differential test against the Lean rules
    (checker/tests/model.rs) and the tests of the layout constructor, of
    the gate and of the decisions;
  * the proof that the checker decides as the Lean rules
    (refinement/CheckerProof), after translating the checker again.
A mutant that survives either is a bug that link would not notice.

The mutants are applied in place, because refinement/ needs its fetched
libraries. The original files are restored afterwards, also on failure.

Usage, inside `nix develop`: tools/checker_mutants.py [PART-OF-A-NAME ...]
Exit status is 0 if the original passes both and every mutant fails both.
"""
import pathlib
import re
import subprocess
import sys

ROOT = pathlib.Path(__file__).resolve().parent.parent
LIB = ROOT / "checker" / "src" / "lib.rs"
GATE = ROOT / "checker" / "src" / "gate.rs"
POLICY = ROOT / "checker" / "src" / "policy.rs"
ACCOUNT = ROOT / "checker" / "src" / "account.rs"
GENERATED = [ROOT / "refinement" / "Checker" / f for f in ("Funs.lean", "Types.lean")]

# (name, text to replace, replacement). Each text must occur exactly once.
MUTANTS = [
    ("decode: register 31 accepted where it means sp",
     "if r == 31 { None } else { Some(r) }", "if r == 99 { None } else { Some(r) }"),
    ("decode: branch offsets not sign-extended",
     "        ((x as i64) - 2 * (half as i64)) * 4\n", "        (x as i64) * 4\n"),
    ("decode: load/store offset not scaled by the access size",
     "(x as u64) * (1u64 << size)", "(x as u64) * (1u64 << (size - size))"),
    ("decode: sign-extending loads accepted as loads",
     "} else if opc == 1 {\n        Some(Instr::Ldr { t, m })\n    } else {\n        None\n    }",
     "} else {\n        Some(Instr::Ldr { t, m })\n    }"),
    ("decode: unallocated move-wide opcode accepted",
     "0x92800000 {\n        if fld(w, 29, 2) == 1 {", "0x92800000 {\n        if fld(w, 29, 2) == 9 {"),
    ("decode: unallocated 32-bit move-wide opcode accepted",
     "0x12800000 {\n        if fld(w, 29, 2) == 1 {", "0x12800000 {\n        if fld(w, 29, 2) == 9 {"),
    ("decode: ret through any register",
     "} else if w == 0xD65F03C0 {", "} else if w & 0xFFFFFC1F == 0xD65F0000 {"),
    ("decode: add with any extend accepted as the guard",
     "if w & 0xFFE0E000 == 0x8B204000 {", "if w & 0xFFE00000 == 0x8B200000 {"),
    ("decode: 32-bit logical with a shift no CPU has",
     "    if w & 0x9F000000 == 0x0A000000 {\n        if fld(w, 10, 6) < 32 {",
     "    if w & 0x9F000000 == 0x0A000000 {\n        if fld(w, 10, 6) < 64 {"),
    ("decode: a logical immediate whose rotation is beyond its element",
     "    imms % (levels + 1) != levels && immr <= levels\n",
     "    imms % (levels + 1) != levels\n"),
    ("decode: a logical immediate whose element is all ones",
     "    imms % (levels + 1) != levels && immr <= levels\n", "    immr <= levels\n"),
    ("decode: a logical immediate with elements of 16 bits read as 8",
     "    } else if imms < 48 {\n        15\n", "    } else if imms < 48 {\n        7\n"),
    ("decode: 32-bit move wide into the upper half",
     "} else if fld(w, 21, 2) < 2 {", "} else if fld(w, 21, 2) < 4 {"),
    ("decode: 32-bit add/sub may write sp",
     "    } else if w & 0x9F800000 == 0x11000000 {\n        match reg_sp(w, 5) {\n            Some(n) => {\n                if fld(w, 29, 1) == 1 {\n                    Some(Instr::Alu {\n                        op: w,\n                        d: reg_zr(w, 0),\n                        a: n,\n                        b: n,\n                    })\n                } else {\n                    match reg_sp(w, 0) {",
     "    } else if w & 0x9F800000 == 0x11000000 {\n        match reg_sp(w, 5) {\n            Some(n) => {\n                if fld(w, 29, 1) == 1 {\n                    Some(Instr::Alu {\n                        op: w,\n                        d: reg_zr(w, 0),\n                        a: n,\n                        b: n,\n                    })\n                } else {\n                    match Some(reg_zr(w, 0)) {"),
    ("decode: logical with an immediate may write sp",
     "            match reg_sp(w, 0) {\n                Some(d) => Some(Instr::Alu {\n                    op: w,\n                    d,\n                    a: reg_zr(w, 5),",
     "            match Some(reg_zr(w, 0)) {\n                Some(d) => Some(Instr::Alu {\n                    op: w,\n                    d,\n                    a: reg_zr(w, 5),"),
    ("decode: 32-bit logical with a 64-bit mask",
     "        if fld(w, 31, 1) == 0 && fld(w, 22, 1) == 1 {\n            None\n        } else if !mask_ok(",
     "        if false {\n            None\n        } else if !mask_ok("),
    ("decode: bit-field move with an operation that does not exist",
     "if fld(w, 29, 2) == 3 || fld(w, 31, 1) != fld(w, 22, 1) {",
     "if fld(w, 31, 1) != fld(w, 22, 1) {"),
    ("decode: 32-bit bit-field move with a field that is too large",
     "(fld(w, 16, 6) >= 32 || fld(w, 10, 6) >= 32)", "(fld(w, 16, 6) >= 32)"),
    ("decode: high multiplication with a fourth register",
     "                        && fld(w, 15, 1) == 0\n                        && fld(w, 10, 5) == 31)))",
     "                        && fld(w, 15, 1) == 0)))"),
    ("decode: add with an extended register may write sp",
     "                        match reg_sp(w, 0) {\n                            Some(d) => Some(Instr::Alu {\n                                op: w,\n                                d,\n                                a: n,\n                                b: reg_zr(w, 16),",
     "                        match Some(reg_zr(w, 0)) {\n                            Some(d) => Some(Instr::Alu {\n                                op: w,\n                                d,\n                                a: n,\n                                b: reg_zr(w, 16),"),
    ("decode: add with an extended register and a shift that does not exist",
     "        if fld(w, 10, 3) > 4 {", "        if fld(w, 10, 3) > 7 {"),
    ("decode: checksum instructions read as two-source arithmetic",
     "(fld(w, 10, 6) >= 8 && fld(w, 10, 6) <= 11)", "(fld(w, 10, 6) >= 8 && fld(w, 10, 6) <= 23)"),
    ("decode: 32-bit rev of 64 bits",
     "            || (fld(w, 10, 6) == 3 && fld(w, 31, 1) == 1)", "            || fld(w, 10, 6) == 3"),
    ("decode: extr whose width bits disagree",
     "        if fld(w, 31, 1) != fld(w, 22, 1) || fld(w, 21, 1) == 1 {",
     "        if fld(w, 21, 1) == 1 {"),
    # A conditional compare writes flags only. (Reading the flags field as
    # the destination would change no decision: it is never a reserved
    # register. So the mutant takes the first operand.)
    ("decode: conditional compare counts as writing its first operand",
     "            d: XZR,\n            a: reg_zr(w, 5),", "            d: reg_zr(w, 5),\n            a: reg_zr(w, 5),"),
    ("decode: tbz with the offset of cbz",
     "            off: br_off(w, 5, 14),", "            off: br_off(w, 5, 19),"),
    ("reserved: x18 may be written", " || r == X18", ""),
    ("valid_pc: unaligned addresses", " && a % 4 == 0", ""),
    ("target_ok: a branch before address zero is refused outright",
     "            valid_pc(l, 0)\n", "            false\n"),
    ("mode_ok: offset not bounded by the guard zone",
     "off <= l.guard && l.guard - off >= 8", "off <= l.guard"),
    ("mode_ok: any base register with a small offset", "(b == RA || b == RS) && off", "off"),
    ("accepts: data guard with any shift", "b == RB && sh == 0", "b == RB"),
    ("accepts: code guard from any base", "b == RC && sh == 2", "sh == 2"),
    ("accepts: mov of anything into a data-address register", "n == RA || n == RS", "true"),
    ("accepts: alu may write a reserved register",
     "            d,\n            a: _,\n            b: _,\n        } => !reserved(d) && fall(l, a),",
     "            d: _,\n            a: _,\n            b: _,\n        } => fall(l, a),"),
    ("accepts: b target not checked",
     "Instr::B { off } => target_ok(l, a, off),", "Instr::B { off: _ } => true,"),
    ("accepts: br through any register",
     "Instr::Br { r } => r == RT || r == LR,", "Instr::Br { r: _ } => true,"),
    ("layout: guard zone smaller than an access", "if guard < 8 ||", "if guard < 7 ||"),
    ("layout: region may reach past the address limit",
     "} else if base > ADDR_LIMIT - DATA_SIZE - guard {", "} else if base > ADDR_LIMIT - guard {"),
    ("layout: code cache at address 0", "code_base == 0 || ", ""),
    ("layout: code cache not at a multiple of 4", " || code_base % 4 != 0", ""),
    ("layout: code cache may reach past the address limit",
     " || code_base > ADDR_LIMIT - CODE_SIZE", ""),
    ("layout: code cache may overlap the region",
     "} else if base + DATA_SIZE + guard > code_base && code_base + CODE_SIZE > base {",
     "} else if false {"),
    ("mrs: the fifteen system registers next to the flags too",
     "} else if w & 0xFFFFFFE0 == 0xD53B4200 {", "} else if w & 0xFFFFF0E0 == 0xD53B4000 {"),
    ("mrs nzcv: counts as writing no register",
     "            d: reg_zr(w, 0),\n            a: XZR,\n            b: XZR,",
     "            d: XZR,\n            a: XZR,\n            b: XZR,"),
    ("msr: the fifteen system registers next to the flags too",
     "} else if w & 0xFFFFFFE0 == 0xD51B4200 {", "} else if w & 0xFFFFF0E0 == 0xD51B4000 {"),
    ("in_code: one byte past the code cache",
     "    a >= l.code_base && a - l.code_base < CODE_SIZE\n",
     "    a >= l.code_base && a - l.code_base <= CODE_SIZE\n"),
    ("in_code: any address",
     "    a >= l.code_base && a - l.code_base < CODE_SIZE\n", "    true\n"),
    ("may_install: address not checked",
     "    valid_pc(l, a) && accepts_word(l, a, w)\n", "    accepts_word(l, a, w)\n"),
    # The gate (checker/src/gate.rs).
    ("gate install: without asking the checker",
     "&& may_install(&self.layout, addr, word) {", "&& true {"),
    ("gate install: the entry slot may be overwritten",
     "if addr != self.layout.code_base && may_install(&self.layout, addr, word) {",
     "if may_install(&self.layout, addr, word) {"),
    ("gate setup: the nucleus's page may lie in the guard zone",
     "    if base + DATA_SIZE + GUARD > page && code_base + CODE_SIZE > base {\n        None",
     "    if false {\n        None"),
    ("gate setup: the page's address may wrap around",
     "    if page > u64::MAX - PAGE_SIZE {\n        return None;\n    }\n", ""),
    ("gate setup: the entry slot is not written",
     "        host.write_code(l.code_base, SLOT);\n", ""),
    ("gate setup: another word in the entry slot",
     "pub const SLOT: u32 = 0x17FF_F000;", "pub const SLOT: u32 = 0x17FF_E000;"),
    ("gate setup: the handler's address at the wrong place",
     "host.write_addr(page + HANDLER_OFFSET, handler);",
     "host.write_addr(page + EXIT_OFFSET, handler);"),
    ("gate setup: the nucleus's page written into the code cache",
     "host.write_page(page, &PAGE);", "host.write_page(l.code_base, &PAGE);"),
    ("gate setup: a smaller guard zone than the layout says",
     "let Some(base) = host.reserve_region(DATA_SIZE + GUARD) else {",
     "let Some(base) = host.reserve_region(DATA_SIZE) else {"),
    ("gate read: any guest address",
     "        if g <= DATA_SIZE - 8 {\n            self.host.read(",
     "        if g <= DATA_SIZE {\n            self.host.read("),
    ("gate output: any stream", "(fd == 1 || fd == 2) && g <= DATA_SIZE", "g <= DATA_SIZE"),
    ("gate output: range may end past the region",
     "(fd == 1 || fd == 2) && g <= DATA_SIZE && len <= DATA_SIZE - g {",
     "(fd == 1 || fd == 2) && g <= DATA_SIZE && len <= DATA_SIZE {"),
    ("gate map: at the code cache",
     "self.host.map(self.layout.base + g, len)", "self.host.map(self.layout.code_base + g, len)"),
    ("gate map: a guest address taken as a host address",
     "self.host.map(self.layout.base + g, len)", "self.host.map(g, len)"),
    ("gate unmap: at the code cache",
     "self.host.unmap(self.layout.base + g, len)",
     "self.host.unmap(self.layout.code_base + g, len)"),
    ("gate map_object: at the code cache",
     ".map_object(self.layout.base + g, len, object, offset, writable)",
     ".map_object(self.layout.code_base + g, len, object, offset, writable)"),
    ("gate map_object: a guest address taken as a host address",
     ".map_object(self.layout.base + g, len, object, offset, writable)",
     ".map_object(g, len, object, offset, writable)"),
    ("gate read_image: range may end past the region",
     "        if g <= DATA_SIZE && len <= DATA_SIZE - g {\n            Some(self.host.read_image(",
     "        if g <= DATA_SIZE && len <= DATA_SIZE {\n            Some(self.host.read_image("),
    ("gate read_image: any range",
     "        if g <= DATA_SIZE && len <= DATA_SIZE - g {\n            Some(self.host.read_image(",
     "        if true {\n            Some(self.host.read_image("),
    ("gate read_image: at the code cache",
     "self.host.read_image(self.layout.base + g, len, offset)",
     "self.host.read_image(self.layout.code_base + g, len, offset)"),
    ("gate read_image: a guest address taken as a host address",
     "self.host.read_image(self.layout.base + g, len, offset)",
     "self.host.read_image(g, len, offset)"),
    ("gate input: range may end past the region",
     "        if g <= DATA_SIZE && len <= DATA_SIZE - g {\n            Some(self.host.input(",
     "        if g <= DATA_SIZE && len <= DATA_SIZE {\n            Some(self.host.input("),
    ("gate input: any range",
     "        if g <= DATA_SIZE && len <= DATA_SIZE - g {\n            Some(self.host.input(",
     "        if true {\n            Some(self.host.input("),
    ("gate input: at the code cache",
     "self.host.input(self.layout.base + g, len)",
     "self.host.input(self.layout.code_base + g, len)"),
    ("gate input: a guest address taken as a host address",
     "self.host.input(self.layout.base + g, len)", "self.host.input(g, len)"),
    ("gate random: range may end past the region",
     "        if g <= DATA_SIZE && len <= DATA_SIZE - g {\n            self.host.random(",
     "        if g <= DATA_SIZE && len <= DATA_SIZE {\n            self.host.random("),
    ("gate random: any range",
     "        if g <= DATA_SIZE && len <= DATA_SIZE - g {\n            self.host.random(",
     "        if true {\n            self.host.random("),
    ("gate random: at the code cache",
     "self.host.random(self.layout.base + g, len)",
     "self.host.random(self.layout.code_base + g, len)"),
    ("gate random: a guest address taken as a host address",
     "self.host.random(self.layout.base + g, len)", "self.host.random(g, len)"),
    ("gate file: range may end past the region",
     "        if g <= DATA_SIZE && len <= DATA_SIZE - g {\n            Some(self.host.file(",
     "        if g <= DATA_SIZE && len <= DATA_SIZE {\n            Some(self.host.file("),
    ("gate file: any range",
     "        if g <= DATA_SIZE && len <= DATA_SIZE - g {\n            Some(self.host.file(",
     "        if true {\n            Some(self.host.file("),
    ("gate file: at the code cache",
     ".file(op, handle, self.layout.base + g, len, arg)",
     ".file(op, handle, self.layout.code_base + g, len, arg)"),
    ("gate file: a guest address taken as a host address",
     ".file(op, handle, self.layout.base + g, len, arg)", ".file(op, handle, g, len, arg)"),
    ("gate net: range may end past the region",
     "        if g <= DATA_SIZE && len <= DATA_SIZE - g {\n            Some(self.host.net(",
     "        if g <= DATA_SIZE && len <= DATA_SIZE {\n            Some(self.host.net("),
    ("gate net: any range",
     "        if g <= DATA_SIZE && len <= DATA_SIZE - g {\n            Some(self.host.net(",
     "        if true {\n            Some(self.host.net("),
    ("gate net: at the code cache",
     ".net(op, handle, self.layout.base + g, len, arg)",
     ".net(op, handle, self.layout.code_base + g, len, arg)"),
    ("gate net: a guest address taken as a host address",
     ".net(op, handle, self.layout.base + g, len, arg)", ".net(op, handle, g, len, arg)"),
    ("gate named: any bytes as the name",
     "            && one_name(name)\n", ""),
    ("gate named: any bytes as the second name",
     "            && (other.len() == 0 || one_name(other))\n", ""),
    ("gate named: the second name must be one, and the first need not",
     "            && one_name(name)\n            && (other.len() == 0 || one_name(other))\n",
     "            && one_name(other)\n"),
    ("gate named: the names change places on the way to the host",
     ".named(op, handle, name, other, self.layout.base + g, len, arg)",
     ".named(op, handle, other, name, self.layout.base + g, len, arg)"),
    ("gate named: memory outside the region",
     "        if g <= DATA_SIZE\n            && len <= DATA_SIZE - g\n            && one_name(name)",
     "        if one_name(name)"),
    ("gate named: at the code cache",
     ".named(op, handle, name, other, self.layout.base + g, len, arg)",
     ".named(op, handle, name, other, self.layout.code_base + g, len, arg)"),
    ("gate connect: wherever the tenant asks",
     "        if may_connect(address, network, loopback) {", "        if true {"),
    ("gate connect: the loopback is taken for the network",
     "may_connect(address, network, loopback)", "may_connect(address, loopback, network)"),
    ("gate connect: as if every tenant had a network",
     "        let network = self.host.network();", "        let network = true;"),
    ("gate connect: as if the loopback were allowed",
     "        let loopback = self.host.loopback();", "        let loopback = true;"),
    ("gate connect: to another address than was asked about",
     "            Some(self.host.connect(address, port, kind))",
     "            Some(self.host.connect([address[3], address[2], address[1], address[0]], port, kind))"),
    ("gate setup: a sandbox wherever the host puts it",
     "        if !host.account().place(&l) {\n            host.account().give(2);\n            return None;\n        }\n",
     ""),
    ("gate apart: region against region not compared",
     "    disjoint(a.base, an, b.base, bn)\n        && disjoint(a.base, an, bc, cn)",
     "    disjoint(a.base, an, bc, cn)"),
    ("gate apart: region against the other's code cache not compared",
     "        && disjoint(a.base, an, bc, cn)\n", ""),
    ("gate apart: code cache against the other's region not compared",
     "        && disjoint(ac, cn, b.base, bn)\n", ""),
    ("gate apart: code cache against code cache not compared",
     "        && disjoint(ac, cn, b.base, bn)\n        && disjoint(ac, cn, bc, cn)",
     "        && disjoint(ac, cn, b.base, bn)"),
    ("gate apart: the other's page is not counted",
     "    let bc = b.code_base - PAGE_SIZE;", "    let bc = b.code_base;"),
    ("gate apart: the guard zone is not counted",
     "    let an = DATA_SIZE + a.guard;", "    let an = DATA_SIZE;"),
    ("gate apart: stretches compared on one side only",
     "    x + n <= y || y + m <= x", "    x + n <= y || y <= x"),
    ("gate apart: layouts not checked for their bounds",
     "    if !bounded(a) || !bounded(b) {\n        return false;\n    }\n", ""),
    ("gate start: stack pointer not bounded",
     "if sp < DATA_SIZE && valid_pc(&self.layout, target) {",
     "if sp <= DATA_SIZE && valid_pc(&self.layout, target) {"),
    ("gate start: target not checked",
     "if sp < DATA_SIZE && valid_pc(&self.layout, target) {", "if sp < DATA_SIZE {"),
    ("gate start: region base is the code base",
     "                rb: self.layout.base,", "                rb: self.layout.code_base,"),
    ("gate start: code base is the region base",
     "                rc: self.layout.code_base,", "                rc: self.layout.base,"),
    ("gate start: data address outside the region",
     "                ra: self.layout.base,", "                ra: self.layout.code_base,"),
    ("gate resume: target not checked",
     "        if valid_pc(&self.layout, target) {\n            Some(target)",
     "        if true {\n            Some(target)"),
    ("gate write: any guest address",
     "        if g <= DATA_SIZE - 8 {\n            self.host.write(",
     "        if g <= DATA_SIZE {\n            self.host.write("),
    ("gate map: any range of whole pages",
     "    pub fn map(&mut self, g: u64, len: u64) -> bool {\n        if g <= DATA_SIZE && len <= DATA_SIZE - g && whole(g) && whole(len) {",
     "    pub fn map(&mut self, g: u64, len: u64) -> bool {\n        if whole(g) && whole(len) {"),
    ("gate map: a range that does not start at a page",
     "    pub fn map(&mut self, g: u64, len: u64) -> bool {\n        if g <= DATA_SIZE && len <= DATA_SIZE - g && whole(g) && whole(len) {",
     "    pub fn map(&mut self, g: u64, len: u64) -> bool {\n        if g <= DATA_SIZE && len <= DATA_SIZE - g && whole(len) {"),
    ("gate map: a range that is not whole pages long",
     "    pub fn map(&mut self, g: u64, len: u64) -> bool {\n        if g <= DATA_SIZE && len <= DATA_SIZE - g && whole(g) && whole(len) {",
     "    pub fn map(&mut self, g: u64, len: u64) -> bool {\n        if g <= DATA_SIZE && len <= DATA_SIZE - g && whole(g) {"),
    ("gate unmap: any range of whole pages",
     "    pub fn unmap(&mut self, g: u64, len: u64) -> bool {\n        if g <= DATA_SIZE && len <= DATA_SIZE - g && whole(g) && whole(len) {",
     "    pub fn unmap(&mut self, g: u64, len: u64) -> bool {\n        if whole(g) && whole(len) {"),
    ("gate unmap: a range that does not start at a page",
     "    pub fn unmap(&mut self, g: u64, len: u64) -> bool {\n        if g <= DATA_SIZE && len <= DATA_SIZE - g && whole(g) && whole(len) {",
     "    pub fn unmap(&mut self, g: u64, len: u64) -> bool {\n        if g <= DATA_SIZE && len <= DATA_SIZE - g && whole(len) {"),
    ("gate unmap: a range that is not whole pages long",
     "    pub fn unmap(&mut self, g: u64, len: u64) -> bool {\n        if g <= DATA_SIZE && len <= DATA_SIZE - g && whole(g) && whole(len) {",
     "    pub fn unmap(&mut self, g: u64, len: u64) -> bool {\n        if g <= DATA_SIZE && len <= DATA_SIZE - g && whole(g) {"),
    ("gate map_object: any range of whole pages",
     "        if g <= DATA_SIZE\n            && len <= DATA_SIZE - g\n            && whole(g)\n",
     "        if whole(g)\n"),
    ("gate map_object: a range that does not start at a page",
     "            && len <= DATA_SIZE - g\n            && whole(g)\n", "            && len <= DATA_SIZE - g\n"),
    ("gate map_object: a range that is not whole pages long",
     "            && whole(len)\n            && whole(offset)\n", "            && whole(offset)\n"),
    ("gate map_object: an offset that is not whole pages",
     "            && whole(len)\n            && whole(offset)\n", "            && whole(len)\n"),
    ("gate map_object: any object number",
     "            && object < OBJECTS\n", ""),
    ("gate map_object: an offset past all numbers",
     "            && object < OBJECTS\n            && len <= u64::MAX - offset\n",
     "            && object < OBJECTS\n"),
    ("gate map: the tenant's own pages are taken again",
     "if !self.host.account().take(pages - had) {", "if !self.host.account().take(pages) {"),
    ("gate map: nothing is taken",
     "if !self.host.account().take(pages - had) {", "if !self.host.account().take(0) {"),
    ("gate map: mapped beyond the limit",
     "            if !self.host.account().take(pages - had) {\n                self.host.over();\n"
     "                return false;\n            }\n",
     "            self.host.account().take(pages - had);\n"),
    ("gate map: the pages are not noted as the tenant's own",
     "                note(&mut self.own, lo, hi, 1);\n", ""),
    ("gate map: a mapping the host refused stays counted",
     "                self.host.account().give(pages);\n", ""),
    ("gate map: a mapping the host refused gives back only what it took",
     "self.host.account().give(pages);", "self.host.account().give(pages - had);"),
    ("gate map: a mapping the host refused leaves the pages noted",
     "                self.host.account().give(pages);\n                note(&mut self.own, lo, hi, 0);\n",
     "                self.host.account().give(pages);\n"),
    ("gate unmap: nothing is given back",
     "            // Whatever the host says, there is no memory there now.\n"
     "            self.host.account().give(had);\n",
     "            // Whatever the host says, there is no memory there now.\n"),
    ("gate unmap: every page of the range is given back",
     "            let had = held(&self.own, lo, hi);\n            let did = self.host.unmap(",
     "            let had = len / PAGE_SIZE;\n            let did = self.host.unmap("),
    ("gate unmap: the pages stay noted as the tenant's own",
     "            self.host.account().give(had);\n            note(&mut self.own, lo, hi, 0);\n"
     "            did\n        } else {\n            false\n        }\n    }\n\n"
     "    /// Make a memory object",
     "            self.host.account().give(had);\n"
     "            did\n        } else {\n            false\n        }\n    }\n\n"
     "    /// Make a memory object"),
    ("gate map_object: the object is not counted",
     "            if !self\n                .host\n                .account()\n"
     "                .reach(object, (offset + len) / PAGE_SIZE)\n            {\n"
     "                self.host.over();\n                return false;\n            }\n",
     ""),
    ("gate map_object: the object is counted up to the first page asked for",
     ".reach(object, (offset + len) / PAGE_SIZE)", ".reach(object, offset / PAGE_SIZE)"),
    ("gate map_object: mapped beyond the limit",
     "            if !self\n                .host\n                .account()\n"
     "                .reach(object, (offset + len) / PAGE_SIZE)\n            {\n"
     "                self.host.over();\n                return false;\n            }\n",
     "            self.host\n                .account()\n"
     "                .reach(object, (offset + len) / PAGE_SIZE);\n"),
    ("gate map_object: the tenant's own pages stay counted",
     "            // Mapped or not, what was the tenant's own there is gone.\n"
     "            self.host.account().give(had);\n",
     "            // Mapped or not, what was the tenant's own there is gone.\n"),
    ("gate map_object: the pages stay noted as the tenant's own",
     "            // Mapped or not, what was the tenant's own there is gone.\n"
     "            self.host.account().give(had);\n            note(&mut self.own, lo, hi, 0);\n",
     "            // Mapped or not, what was the tenant's own there is gone.\n"
     "            self.host.account().give(had);\n"),
    ("gate install: a new page of code is not counted",
     "if !self.host.account().take(pages - self.code) {", "if !self.host.account().take(0) {"),
    ("gate install: the pages before a new page of code are not counted",
     "if !self.host.account().take(pages - self.code) {", "if !self.host.account().take(1) {"),
    ("gate install: the count of code pages is not kept",
     "                self.code = pages;\n", ""),
    ("gate install: code is written beyond the limit",
     "                if !self.host.account().take(pages - self.code) {\n"
     "                    self.host.over();\n                    return false;\n                }\n",
     "                self.host.account().take(pages - self.code);\n"),
    ("gate install: the nucleus's page is not counted",
     "let pages = (addr - self.layout.code_base) / PAGE_SIZE + 2;",
     "let pages = (addr - self.layout.code_base) / PAGE_SIZE + 1;"),
    ("gate setup: a sandbox is not counted",
     "if !host.account().take(2) {", "if !host.account().take(0) {"),
    ("gate setup: a sandbox beyond the limit",
     "        if !host.account().take(2) {\n            host.over();\n            return None;\n        }\n",
     "        host.account().take(2);\n"),
    ("gate setup: the pages of code start uncounted",
     "            code: 2,\n", "            code: 0,\n"),
    ("gate setup: a table with a page too few",
     "own: vec![0; PAGES],", "own: vec![0; PAGES - 1],"),
    ("gate setup: a table that says every page is the tenant's own",
     "own: vec![0; PAGES],", "own: vec![1; PAGES],"),
    ("gate held: pages that are not the tenant's own are counted",
     "        if own[i] != 0 {\n            n += 1;\n        }\n", "        n += 1;\n"),
    ("gate held: the last page is not counted",
     "    while i < to {\n        if own[i] != 0 {", "    while i + 1 < to {\n        if own[i] != 0 {"),
    ("gate note: the last page is not noted",
     "    while i < to {\n        own[i] = is;", "    while i + 1 < to {\n        own[i] = is;"),
    ("gate note: every page is noted as the tenant's own",
     "        own[i] = is;\n", "        own[i] = 1;\n"),
    ("gate whole: half a page is whole",
     "    x % PAGE_SIZE == 0\n", "    x % (PAGE_SIZE / 2) == 0\n"),
    ("account new: an account starts with a page taken",
     "            used: 0,\n", "            used: 1,\n"),
    ("account new: objects start counted",
     "            marks: [0; 256],\n", "            marks: [1; 256],\n"),
    ("account new: what the host layer holds starts high",
     "            rest: 0,\n", "            rest: 1,\n"),
    ("account set_rest: what the host layer holds is forgotten",
     "        self.rest = pages;\n", "        self.rest = 0;\n"),
    ("account take: a page past the limit",
     "&& pages <= self.limit - self.rest - self.used", "&& pages <= self.limit - self.rest - self.used + 1"),
    ("account take: what the host layer holds is not counted",
     "        if self.rest <= self.limit\n            && self.used <= self.limit - self.rest\n"
     "            && pages <= self.limit - self.rest - self.used\n",
     "        if self.used <= self.limit\n            && pages <= self.limit - self.used\n"),
    ("account take: nothing is taken",
     "            self.used += pages;\n            true\n", "            true\n"),
    ("account take: any number of pages",
     "            && pages <= self.limit - self.rest - self.used\n", ""),
    ("account give: nothing is given back",
     "            self.used -= pages;\n", "            self.used -= 0;\n"),
    ("account give: more than there is leaves a page",
     "            self.used = 0;\n", "            self.used = 1;\n"),
    ("account reach: an object is taken whole again",
     "} else if self.take(end - mark) {", "} else if self.take(end) {"),
    ("account reach: how far an object is counted is not kept",
     "            self.marks[i] = end;\n            true\n", "            true\n"),
    ("account reach: an object is counted less far again",
     "        if end <= mark {\n            true\n", "        if end <= mark {\n            self.marks[i] = end;\n            true\n"),
    ("account reach: counted beyond the limit",
     "} else if self.take(end - mark) {", "} else if self.take(end - mark) || true {"),
    ("account place: sandboxes are not compared",
     "if self.places.len() < SANDBOXES && clear(&self.places, l, 0) {",
     "if self.places.len() < SANDBOXES {"),
    ("account place: the first sandbox is not compared",
     "clear(&self.places, l, 0)", "clear(&self.places, l, 1)"),
    ("account place: the new sandbox is not noted",
     "            self.places.push(*l);\n            true\n", "            true\n"),
    ("account place: any number of sandboxes",
     "if self.places.len() < SANDBOXES && clear(", "if clear("),
    ("account clear: every second sandbox is compared",
     "        i += 1;\n    }\n    true\n}", "        i += 2;\n    }\n    true\n}"),
    ("account clear: the last sandbox is not compared",
     "    while i < places.len() {\n        if !apart(", "    while i + 1 < places.len() {\n        if !apart("),
    ("account clear: apart from one is apart from all",
     "        if !apart(&places[i], l) {\n            return false;\n        }\n",
     "        if apart(&places[i], l) {\n            return true;\n        }\n"),
    ("policy name: the empty name is one",
     "    n != 0 && n <= 255 && plain(name, 0)", "    n <= 255 && plain(name, 0)"),
    ("policy name: a name of 256 bytes is one",
     "n != 0 && n <= 255 &&", "n != 0 && n <= 256 &&"),
    ("policy name: a `/` in a name",
     "if name[i] == b'/' || name[i] == 0 {", "if name[i] == 0 {"),
    ("policy name: a zero byte in a name",
     "if name[i] == b'/' || name[i] == 0 {", "if name[i] == b'/' {"),
    ("policy name: the first byte not looked at",
     "&& plain(name, 0)", "&& plain(name, 1)"),
    ("policy name: `.` is a name",
     " && !is_dot(name)", ""),
    ("policy name: `..` is a name",
     " && !is_dots(name)", ""),
    ("policy name: `..` with any second byte is no name",
     "name.len() == 2 && name[0] == b'.' && name[1] == b'.'", "name.len() == 2 && name[0] == b'.'"),
    ("policy name: `..namedfork` is a name",
     " && !is_fork(name)", ""),
    ("policy name: `..NAMEDFORK` is a name",
     "if small(name[i]) != FORK[i] {", "if name[i] != FORK[i] {"),
    ("policy name: `..Namedfork` is a name",
     "if b >= b'A' && b <= b'Z' { b + 32 } else { b }", "if b > b'N' && b <= b'Z' { b + 32 } else { b }"),
    ("policy name: `..namedfoRk` is a name",
     "if b >= b'A' && b <= b'Z' { b + 32 } else { b }", "if b >= b'A' && b < b'R' { b + 32 } else { b }"),
    ("policy name: `..namedfork` compared from its third byte",
     "fork_from(name, 0)", "fork_from(name, 2)"),
    ("policy name: `..namedfork` without its last byte compared",
     "    while i < 11 {\n        if small(", "    while i < 10 {\n        if small("),
    ("policy connect: without a network",
     "    network && first != 0 && first < 224", "    first != 0 && first < 224"),
    ("policy connect: to addresses that begin with 0",
     "network && first != 0 && first < 224", "network && first < 224"),
    ("policy connect: to addresses that begin with 224",
     "first != 0 && first < 224 &&", "first != 0 && first <= 224 &&"),
    ("policy connect: to the loopback, allowed or not",
     " && (first != 127 || loopback)", ""),
    ("policy connect: never to the loopback",
     "(first != 127 || loopback)", "first != 127"),
    ("policy connect: the second byte decides",
     "let first = address[0];", "let first = address[1];"),
    # The floating-point and vector part of the decoder.
    ("vector: a floating-point vector operation accepted",
     "    (op == 3)\n        | (!((size == 3) & (q == 0))", "    (op == 3) | (op == 24)\n        | (!((size == 3) & (q == 0))"),
    ("vector: umov writes no register",
     "fn vector_to_gpr(w: u32) -> Instr {\n    Instr::Alu {\n        op: w,\n        d: reg_zr(w, 0),",
     "fn vector_to_gpr(w: u32) -> Instr {\n    Instr::Alu {\n        op: w,\n        d: XZR,"),
    ("vector: uzp with the opcode no form has",
     "vector_if(!((op == 0) | (op == 4) | ((size == 3) & (q == 0))), w)",
     "vector_if(!((op == 4) | ((size == 3) & (q == 0))), w)"),
    ("vector: the size of an element from the wrong bit",
     "    if imm5 % 2 == 1 {\n        8", "    if imm5 % 2 == 0 {\n        8"),
    ("checksum: 64 bits of data in the 32-bit form",
     "        if (fld(w, 31, 1) == 1) == (fld(w, 10, 2) == 3) {", "        if true {"),
    ("fp: an opcode of two sources no form has",
     "vector_if((ftype < 2) & (fld(w, 12, 4) <= 8), w)", "vector_if((ftype < 2) & (fld(w, 12, 4) <= 9), w)"),
]


def run(cmd, cwd) -> subprocess.CompletedProcess:
    return subprocess.run(cmd, cwd=cwd, capture_output=True, text=True)


def test() -> tuple[bool, str]:
    """The crate's tests. Return (passed, first line of the failure)."""
    r = run(["cargo", "test", "--quiet"], ROOT / "checker")
    if r.returncode == 0:
        return True, ""
    out = r.stdout + r.stderr
    m = re.search(r"panicked at [^\n]*\n([^\n]*)", out) or re.search(r"^error[^\n]*", out, re.M)
    return False, (m.group(1) if m and m.lastindex else m.group(0) if m else "?").strip()[:100]


def proof() -> tuple[bool, str]:
    """Translate and build the proof. Return (built, where it failed)."""
    r = run([str(ROOT / "tools" / "translate_core.sh")], ROOT)
    if r.returncode != 0:
        lines = (r.stdout + r.stderr).strip().splitlines()
        return False, "translation: " + (lines[-1][:80] if lines else "?")
    r = run(["lake", "build", "CheckerProof"], ROOT / "refinement")
    if r.returncode == 0:
        return True, ""
    m = re.search(r"error: (CheckerProof/\w+\.lean|Checker/\w+\.lean):(\d+)", r.stdout + r.stderr)
    return False, f"{m.group(1)}:{m.group(2)}" if m else "?"


def main() -> int:
    saved = {p: p.read_text() for p in [LIB, GATE, POLICY, ACCOUNT, *GENERATED]}
    bad = 0
    only: list[str] = []
    try:
        for what, (ok, where) in (("test", test()), ("proof", proof())):
            if not ok:
                print(f"original fails its {what} ({where})")
                return 1
        only = sys.argv[1:]
        for name, old, new in MUTANTS:
            if only and not any(o in name for o in only):
                continue
            file = (GATE if name.startswith("gate ")
                    else POLICY if name.startswith("policy ")
                    else ACCOUNT if name.startswith("account ") else LIB)
            src = saved[file]
            if src.count(old) != 1:
                print(f"STALE     {name}: text occurs {src.count(old)} times")
                bad += 1
                continue
            file.write_text(src.replace(old, new))
            t_ok, t_where = test()
            p_ok, p_where = proof()
            if t_ok or p_ok:
                bad += 1
            print(f"{'SURVIVED' if t_ok or p_ok else 'killed  '}  {name}")
            print(f"            test:  {'PASSED' if t_ok else t_where}")
            print(f"            proof: {'BUILT' if p_ok else p_where}")
            sys.stdout.flush()
            file.write_text(src)
    finally:
        for p, text in saved.items():
            p.write_text(text)
    if only:
        print(f"{bad} of the selected mutants survived or were stale")
    else:
        print(f"{len(MUTANTS) - bad} of {len(MUTANTS)} mutants killed by both")
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main())
