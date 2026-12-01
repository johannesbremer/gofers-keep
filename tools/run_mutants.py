#!/usr/bin/env python3
"""Mutation tests for the theorem about a whole run (refinement/CheckerProof/).

Each mutant weakens one assumption of the theorem, or lets the model of a
run do more than it says: the handler keeps less, the host layer changes
more, a move is possible where it should not be. The proofs must then fail.
A mutant that still checks means the theorem did not need that assumption.

The mutants are applied in place, because refinement/ needs its fetched
libraries. The original files are restored afterwards, also on failure.
Nothing in refinement/ may be edited or built while this runs.

Usage, inside `nix develop`: tools/run_mutants.py [PART-OF-A-NAME ...]
Exit status is 0 if the original builds and every mutant fails.
"""
import pathlib
import re
import subprocess
import sys

ROOT = pathlib.Path(__file__).resolve().parent.parent
DIR = ROOT / "refinement" / "CheckerProof"
RUN = DIR / "WholeRun.lean"
SETUP = DIR / "Setup.lean"
GATE = DIR / "Gate.lean"
LAYOUT = DIR / "Layout.lean"

# (name, file, text to replace, replacement). The text must occur exactly
# once in the file.
MUTANTS = [
    ("world: the nucleus's stack may lie in the tenant's region or the code cache", RUN,
     "  outF : Outside W.L W.F 176\n", "  outF : Outside W.L W.F 16\n"),
    ("world: only the entry code need lie outside region and code cache", RUN,
     "  outE : Outside W.L W.E 180\n", "  outE : Outside W.L W.E 40\n"),
    ("world: the handler may lie in the code cache", RUN,
     "  handler : ¬ inCode W.L W.Hd.toNat ∧ ¬ Within W.E 180 W.Hd\n",
     "  handler : True ∧ ¬ Within W.E 180 W.Hd\n"),
    ("world: the host's return address may lie on the nucleus's page", RUN,
     "¬ Within W.E 180 (W.vals 11) ∧ W.vals 11 ≠ W.Hd", "True ∧ W.vals 11 ≠ W.Hd"),
    ("handler: need not keep x28 (region base)", RUN,
     "  rb : greg r Sfi.RB = greg c Sfi.RB\n", "  rb : greg r Sfi.RB = greg r Sfi.RB\n"),
    ("handler: need not keep x27 (code base)", RUN,
     "  rc : greg r Sfi.RC = greg c Sfi.RC\n", "  rc : greg r Sfi.RC = greg r Sfi.RC\n"),
    ("handler: need not keep x25 (guest stack pointer)", RUN,
     "  rs : greg r Sfi.RS = greg c Sfi.RS\n", "  rs : greg r Sfi.RS = greg r Sfi.RS\n"),
    ("handler: need not keep sp", RUN, "  sp : r.sp = c.sp\n", "  sp : r.sp = r.sp\n"),
    ("handler: need not return to its caller", RUN,
     "  pc : r.pc = greg c 30\n", "  pc : r.pc = r.pc\n"),
    ("handler: may change memory behind the gates' backs", RUN,
     "  mem : Handling W.all c.mem r.mem\n", "  mem : True\n"),
    ("handler: may call gates of sandboxes that are not the tenant's", RUN,
     "  | calls {m m' m'' : Memory} {B : Box H} (hB : B ∈ bs) {g g' : Gate H}",
     "  | calls {m m' m'' : Memory} {B : Box H} (hB : True) {g g' : Gate H}"),
    ("handler: may change by itself any byte but those of the code cache", RUN,
     "      (hcells : ∀ a : BitVec 64, ¬ Sfi.validAddr B.L a.toNat → m'.cells a = m.cells a)\n      (hr : Handling bs m' m'') : Handling bs m m''",
     "      (hcells : ∀ a : BitVec 64, ¬ inCode B.L a.toNat → m'.cells a = m.cells a)\n      (hr : Handling bs m' m'') : Handling bs m m''"),
    ("handler: may change by itself bytes of a region that is not the tenant's", RUN,
     "  | region {m m' m'' : Memory} {B : Box H} (hB : B ∈ bs)",
     "  | region {m m' m'' : Memory} {B : Box H} (hB : True)"),
    ("handler: may return an address the gate did not give", RUN,
     "(hres : Gate.resume W.inst g target = ok (some a)) (hx0 : greg r 0 = a.bv) : Move W c r",
     "(hres : Gate.resume W.inst g target = ok (some a)) (hx0 : greg r 0 = greg r 0) : "
     "Move W c r"),
    ("world: the tenant's sandboxes need not lie apart", RUN,
     "  apart : ∀ B ∈ W.all, ∀ B' ∈ W.all, B.L ≠ B'.L → Apart B.L B'.L\n", "  apart : True\n"),
    ("world: the nucleus's stack may be memory of another sandbox", RUN,
     "  stack : ∀ B ∈ W.others, ∀ i, i < 176 → ¬ Foot B.L (W.F + BitVec.ofNat 64 i).toNat\n",
     "  stack : True\n"),
    ("world: nothing is assumed of the other sandboxes", RUN,
     "  others : ∀ B ∈ W.others, BoxOk B\n", "  others : True\n"),
    ("set-up: does not rest on the nucleus's page", RUN,
     "  SfiArm64.inGuardZone L a.toNat ∨ inCode L a.toNat ∨\n"
     "    Within (BitVec.ofNat 64 (L.codeBase - 16384)) 180 a",
     "  SfiArm64.inGuardZone L a.toNat ∨ inCode L a.toNat ∨ False"),
    ("sandboxes: the nucleus's page is no byte of a sandbox", LAYOUT,
     "    (L.codeBase - 16384 ≤ a ∧ a < L.codeBase + Sfi.codeSize)",
     "    (L.codeBase ≤ a ∧ a < L.codeBase + Sfi.codeSize)"),
    ("outside: the nucleus's stack counts as memory outside the tenant", RUN,
     "    (∀ i, i < 176 → a ≠ W.F + BitVec.ofNat 64 i) → m.cells a = W.m0.cells a",
     "    m.cells a = W.m0.cells a"),
    ("outside: the tenant's other sandboxes count as memory outside the tenant", RUN,
     "  ∀ a : BitVec 64, (∀ B ∈ W.all, ¬ Foot B.L a.toNat) →\n    (∀ i, i < 176",
     "  ∀ a : BitVec 64, (∀ B ∈ [W.box], ¬ Foot B.L a.toNat) →\n    (∀ i, i < 176"),
    ("next run: the host may have changed what the set-up of a sandbox rests on", RUN,
     "    (hmem : ∀ B ∈ W'.all, ∀ a : BitVec 64, Rests B.L a → s0.mem.cells a = d.mem.cells a)\n",
     "    (hmem : True)\n"),
    ("next run: in a sandbox the tenant did not have", RUN,
     "    (hboxes : ∀ B ∈ W'.all, B ∈ W.all)\n", "    (hboxes : True)\n"),
    ("one more sandbox: it need not lie apart from the others", RUN,
     "        Apart L0 L → Setup prog L0 Hd0 (mem h0) → Setup prog L0 Hd0 (mem g.host) := by",
     "        True → Setup prog L0 Hd0 (mem h0) → Setup prog L0 Hd0 (mem g.host) := by"),
    ("run: the host overwrites x18 at any time", RUN,
     "| host {s : State} (hin : inCode W.L s.pc.toNat) (v : BitVec 64) :",
     "| host {s : State} (hin : True) (v : BitVec 64) :"),
    ("run: shared memory changes memory anywhere", RUN,
     "      (hcells : ∀ a : BitVec 64, ¬ Sfi.validAddr W.L a.toNat → m.cells a = s.mem.cells a) :\n"
     "      Move W s { s with mem := m }",
     "      (hcells : True) :\n      Move W s { s with mem := m }"),
    ("run: shared memory changes memory at any time", RUN,
     "| share {s : State} (hin : inCode W.L s.pc.toNat) (m : Memory)",
     "| share {s : State} (hin : True) (m : Memory)"),
    ("run: the machine steps anywhere", RUN,
     "| step {s s' : State} (hat : Within W.E 180 s.pc ∨ inCode W.L s.pc.toNat)",
     "| step {s s' : State} (hat : True)"),
    ("run: a stopped thread continues behind the first instruction of the way out", RUN,
     "Move W s { s with pc := W.E + 40#64, status := .Running }",
     "Move W s { s with pc := W.E + 44#64, status := .Running }"),
    ("run: a stopped thread goes back into sandboxed code where the gate did not say", RUN,
     "      (hres : Gate.resume W.inst g target = ok (some a)) :\n"
     "      Move W s { s with pc := a.bv, status := .Running }",
     "      (hres : a = a) :\n"
     "      Move W s { s with pc := a.bv, status := .Running }"),
    ("start: the host passes another value for the region base", RUN,
     "greg s0 3 = r.rc.bv → greg s0 4 = r.rb.bv →", "greg s0 3 = r.rc.bv → greg s0 4 = greg s0 4 →"),
    ("start: 160 bytes of stack below sp", RUN,
     "        StackAt F 176 s0.mem → Outside L F 176 →",
     "        StackAt F 160 s0.mem → Outside L F 176 →"),
    ("start: the prologue is called at another address", RUN,
     "s0.pc = (worldOf inst mem L prog handler F s0).E + 104#64 → s0.sp = F + 176#64 →",
     "s0.pc = (worldOf inst mem L prog handler F s0).E + 108#64 → s0.sp = F + 176#64 →"),
    ("host: reserved region memory may be accessible", SETUP,
     "        ((mem h').perm x).r = false ∧ ((mem h').perm x).w = false ∧\n"
     "          ((mem h').perm x).x = false) ∧\n"
     "      (∀ x : BitVec 64, ¬ (a.val ≤ x.toNat ∧ x.toNat < a.val + n.val) →\n"
     "        (mem h').cells x = (mem h).cells x)\n  reserve_code :",
     "        True) ∧\n"
     "      (∀ x : BitVec 64, ¬ (a.val ≤ x.toNat ∧ x.toNat < a.val + n.val) →\n"
     "        (mem h').cells x = (mem h).cells x)\n  reserve_code :"),
    ("host: reserving a region may change other memory", SETUP,
     "          ((mem h').perm x).x = false) ∧\n"
     "      (∀ x : BitVec 64, ¬ (a.val ≤ x.toNat ∧ x.toNat < a.val + n.val) →\n"
     "        (mem h').cells x = (mem h).cells x)\n  reserve_code :",
     "          ((mem h').perm x).x = false) ∧\n      True\n  reserve_code :"),
    ("host: reserved code memory need not be empty", SETUP,
     "        (mem h').perm x = some Perm.rx ∧ (mem h').isLazyFree x = false ∧\n"
     "          (mem h').read8 x = 0#8) ∧\n"
     "      (∀ x : BitVec 64, ¬ (a.val ≤ x.toNat ∧ x.toNat < a.val + n.val) →\n"
     "        (mem h').cells x = (mem h).cells x)\n  write_page :",
     "        (mem h').perm x = some Perm.rx ∧ (mem h').isLazyFree x = false ∧\n"
     "          True) ∧\n"
     "      (∀ x : BitVec 64, ¬ (a.val ≤ x.toNat ∧ x.toNat < a.val + n.val) →\n"
     "        (mem h').cells x = (mem h).cells x)\n  write_page :"),
    ("host: reserving code memory may change other memory", SETUP,
     "          (mem h').read8 x = 0#8) ∧\n"
     "      (∀ x : BitVec 64, ¬ (a.val ≤ x.toNat ∧ x.toNat < a.val + n.val) →\n"
     "        (mem h').cells x = (mem h).cells x)\n  write_page :",
     "          (mem h').read8 x = 0#8) ∧\n      True\n  write_page :"),
    ("host: writing the page may write other words", SETUP,
     "∃ h', inst.write_page h a ws = ok h' ∧ mem h' = writeWords (mem h) a.bv "
     "(ws.val.map (·.bv))\n  write_addr",
     "∃ h', inst.write_page h a ws = ok h' ∧ True\n  write_addr"),
    ("host: mapping may change memory outside the region", GATE,
     "    ∃ b h', inst.map h a len = ok (b, h') ∧\n"
     "      (∀ x : BitVec 64, ¬ Sfi.validAddr L x.toNat → (mem h').cells x = (mem h).cells x)",
     "    ∃ b h', inst.map h a len = ok (b, h') ∧\n      True"),
    ("host: mapping an object may change memory outside the region", GATE,
     "    ∃ b h', inst.map_object h a len obj off w = ok (b, h') ∧\n"
     "      (∀ x : BitVec 64, ¬ Sfi.validAddr L x.toNat → (mem h').cells x = (mem h).cells x)",
     "    ∃ b h', inst.map_object h a len obj off w = ok (b, h') ∧\n      True"),
    ("host: making an object may change memory", GATE,
     "∃ r h', inst.new_object h = ok (r, h') ∧ mem h' = mem h",
     "∃ r h', inst.new_object h = ok (r, h') ∧ True"),
    ("host: reading the image may change memory outside the region", GATE,
     "    ∃ r h', inst.read_image h a len off = ok (r, h') ∧\n"
     "      (∀ x, (mem h').perm x = (mem h).perm x) ∧\n"
     "      (∀ x : BitVec 64, ¬ Sfi.validAddr L x.toNat → (mem h').cells x = (mem h).cells x)",
     "    ∃ r h', inst.read_image h a len off = ok (r, h') ∧\n"
     "      (∀ x, (mem h').perm x = (mem h).perm x) ∧\n      True"),
    ("host: reading input may change memory outside the region", GATE,
     "    ∃ r h', inst.input h a len = ok (r, h') ∧\n"
     "      (∀ x, (mem h').perm x = (mem h).perm x) ∧\n"
     "      (∀ x : BitVec 64, ¬ Sfi.validAddr L x.toNat → (mem h').cells x = (mem h).cells x)",
     "    ∃ r h', inst.input h a len = ok (r, h') ∧\n"
     "      (∀ x, (mem h').perm x = (mem h).perm x) ∧\n      True"),
    ("host: random bytes may go outside the region", GATE,
     "    ∃ b h', inst.random h a len = ok (b, h') ∧\n"
     "      (∀ x, (mem h').perm x = (mem h).perm x) ∧\n"
     "      (∀ x : BitVec 64, ¬ Sfi.validAddr L x.toNat → (mem h').cells x = (mem h).cells x)",
     "    ∃ b h', inst.random h a len = ok (b, h') ∧\n"
     "      (∀ x, (mem h').perm x = (mem h).perm x) ∧\n      True"),
    ("host: a file call may change memory outside the region", GATE,
     "    ∃ r h', inst.file h op hd a len arg = ok (r, h') ∧\n"
     "      (∀ x, (mem h').perm x = (mem h).perm x) ∧\n"
     "      (∀ x : BitVec 64, ¬ Sfi.validAddr L x.toNat → (mem h').cells x = (mem h).cells x)",
     "    ∃ r h', inst.file h op hd a len arg = ok (r, h') ∧\n"
     "      (∀ x, (mem h').perm x = (mem h).perm x) ∧\n      True"),
    ("host: waiting may change memory", GATE,
     "∃ h', inst.wait h ns w = ok h' ∧ mem h' = mem h", "∃ h', inst.wait h ns w = ok h' ∧ True"),
    ("host: a network call may change memory outside the region", GATE,
     "    ∃ r h', inst.net h op hd a len arg = ok (r, h') ∧\n"
     "      (∀ x, (mem h').perm x = (mem h).perm x) ∧\n"
     "      (∀ x : BitVec 64, ¬ Sfi.validAddr L x.toNat → (mem h').cells x = (mem h).cells x)",
     "    ∃ r h', inst.net h op hd a len arg = ok (r, h') ∧\n"
     "      (∀ x, (mem h').perm x = (mem h).perm x) ∧\n      True"),
    ("host: asking for signals may change memory", GATE,
     "∃ r h', inst.signals h = ok (r, h') ∧ mem h' = mem h",
     "∃ r h', inst.signals h = ok (r, h') ∧ True"),
    ("host: handing out the account may change memory", GATE,
     "  account : ∀ h, ∃ a back, inst.account h = ok (a, back) ∧ ∀ a', mem (back a') = mem h\n"
     "  over :",
     "  account : ∀ h, ∃ a back, inst.account h = ok (a, back) ∧ True\n  over :"),
    ("host: saying that the limit is passed may change memory", GATE,
     "  over : ∀ h, ∃ h', inst.over h = ok h' ∧ mem h' = mem h\n",
     "  over : ∀ h, ∃ h', inst.over h = ok h' ∧ True\n"),
    ("host: handing out the account during setup may change memory", SETUP,
     "  account : ∀ h, ∃ a back, inst.account h = ok (a, back) ∧ ∀ a', mem (back a') = mem h\n"
     "  over :",
     "  account : ∀ h, ∃ a back, inst.account h = ok (a, back) ∧ True\n  over :"),
    ("account: the host may hand out another account", GATE,
     "    Same a (acct h) ∧ ∀ a', Same (acct (back a')) a'\n",
     "    True ∧ ∀ a', Same (acct (back a')) a'\n"),
    ("account: the host may not keep what the gate gives back", GATE,
     "    Same a (acct h) ∧ ∀ a', Same (acct (back a')) a'\n",
     "    Same a (acct h) ∧ ∀ a' : Account, True\n"),
    ("account: an account with another count is the same", GATE,
     "  a.limit = b.limit ∧ a.used = b.used ∧ a.marks = b.marks ∧ a.places = b.places\n",
     "  a.limit = b.limit ∧ True ∧ a.marks = b.marks ∧ a.places = b.places\n"),
    ("account: an account with another limit is the same", GATE,
     "  a.limit = b.limit ∧ a.used = b.used ∧ a.marks = b.marks ∧ a.places = b.places\n",
     "  True ∧ a.used = b.used ∧ a.marks = b.marks ∧ a.places = b.places\n"),
    ("account: an account with other marks is the same", GATE,
     "  a.limit = b.limit ∧ a.used = b.used ∧ a.marks = b.marks ∧ a.places = b.places\n",
     "  a.limit = b.limit ∧ a.used = b.used ∧ True ∧ a.places = b.places\n"),
    ("account: an account with other sandboxes noted is the same", GATE,
     "  a.limit = b.limit ∧ a.used = b.used ∧ a.marks = b.marks ∧ a.places = b.places\n",
     "  a.limit = b.limit ∧ a.used = b.used ∧ a.marks = b.marks ∧ True\n"),
    ("account: saying that the limit is passed may change the account", GATE,
     "  over : ∀ h h', inst.over h = ok h' → Same (acct h') (acct h)\n",
     "  over : ∀ h h', inst.over h = ok h' → True\n"),
    ("account: mapping may change the account", GATE,
     "  map : ∀ h a len b h', inst.map h a len = ok (b, h') → Same (acct h') (acct h)\n",
     "  map : ∀ h a len b h', inst.map h a len = ok (b, h') → True\n"),
    ("account: unmapping may change the account", GATE,
     "  unmap : ∀ h a len b h', inst.unmap h a len = ok (b, h') → Same (acct h') (acct h)\n",
     "  unmap : ∀ h a len b h', inst.unmap h a len = ok (b, h') → True\n"),
    ("account: mapping an object may change the account", GATE,
     "  map_object : ∀ h a len obj off w b h', inst.map_object h a len obj off w = ok (b, h') →\n"
     "    Same (acct h') (acct h)\n",
     "  map_object : ∀ h a len obj off w b h', inst.map_object h a len obj off w = ok (b, h') →\n"
     "    True\n"),
    ("account: writing code may change the account", GATE,
     "  write_code : ∀ h a w h', inst.write_code h a w = ok h' → Same (acct h') (acct h)\n",
     "  write_code : ∀ h a w h', inst.write_code h a w = ok h' → True\n"),
    ("account: reserving the region may change the account", GATE,
     "  reserve_region : ∀ h n o h', inst.reserve_region h n = ok (o, h') → Same (acct h') (acct h)\n",
     "  reserve_region : ∀ h n o h', inst.reserve_region h n = ok (o, h') → True\n"),
    ("account: reserving code memory may change the account", GATE,
     "  reserve_code : ∀ h n o h', inst.reserve_code h n = ok (o, h') → Same (acct h') (acct h)\n",
     "  reserve_code : ∀ h n o h', inst.reserve_code h n = ok (o, h') → True\n"),
    ("account: writing the nucleus's page may change the account", GATE,
     "  write_page : ∀ h a ws h', inst.write_page h a ws = ok h' → Same (acct h') (acct h)\n",
     "  write_page : ∀ h a ws h', inst.write_page h a ws = ok h' → True\n"),
    ("account: writing the handler's address may change the account", GATE,
     "  write_addr : ∀ h a v h', inst.write_addr h a v = ok h' → Same (acct h') (acct h)\n",
     "  write_addr : ∀ h a v h', inst.write_addr h a v = ok h' → True\n"),
    ("account: writing memory may change the account", GATE,
     "  write : ∀ h a v b h', inst.write h a v = ok (b, h') → Same (acct h') (acct h)\n",
     "  write : ∀ h a v b h', inst.write h a v = ok (b, h') → True\n"),
    ("account: output may change the account", GATE,
     "  output : ∀ h fd a len r h', inst.output h fd a len = ok (r, h') → Same (acct h') (acct h)\n",
     "  output : ∀ h fd a len r h', inst.output h fd a len = ok (r, h') → True\n"),
    ("account: making an object may change the account", GATE,
     "  new_object : ∀ h r h', inst.new_object h = ok (r, h') → Same (acct h') (acct h)\n",
     "  new_object : ∀ h r h', inst.new_object h = ok (r, h') → True\n"),
    ("account: reading the image may change the account", GATE,
     "  read_image : ∀ h a len off r h', inst.read_image h a len off = ok (r, h') →\n"
     "    Same (acct h') (acct h)\n",
     "  read_image : ∀ h a len off r h', inst.read_image h a len off = ok (r, h') →\n    True\n"),
    ("account: reading input may change the account", GATE,
     "  input : ∀ h a len r h', inst.input h a len = ok (r, h') → Same (acct h') (acct h)\n",
     "  input : ∀ h a len r h', inst.input h a len = ok (r, h') → True\n"),
    ("account: waiting may change the account", GATE,
     "  wait : ∀ h ns w h', inst.wait h ns w = ok h' → Same (acct h') (acct h)\n",
     "  wait : ∀ h ns w h', inst.wait h ns w = ok h' → True\n"),
    ("account: asking for signals may change the account", GATE,
     "  signals : ∀ h r h', inst.signals h = ok (r, h') → Same (acct h') (acct h)\n",
     "  signals : ∀ h r h', inst.signals h = ok (r, h') → True\n"),
    ("account: random bytes may change the account", GATE,
     "  random : ∀ h a len b h', inst.random h a len = ok (b, h') → Same (acct h') (acct h)\n",
     "  random : ∀ h a len b h', inst.random h a len = ok (b, h') → True\n"),
    ("account: a file call may change the account", GATE,
     "  file : ∀ h op hd a len arg r h', inst.file h op hd a len arg = ok (r, h') →\n"
     "    Same (acct h') (acct h)\n",
     "  file : ∀ h op hd a len arg r h', inst.file h op hd a len arg = ok (r, h') →\n    True\n"),
    ("account: a network call may change the account", GATE,
     "  net : ∀ h op hd a len arg r h', inst.net h op hd a len arg = ok (r, h') →\n"
     "    Same (acct h') (acct h)\n",
     "  net : ∀ h op hd a len arg r h', inst.net h op hd a len arg = ok (r, h') →\n    True\n"),
    ("account: a call by a name may change the account", GATE,
     "    inst.named h op hd nm other a len arg = ok (r, h') → Same (acct h') (acct h)\n",
     "    inst.named h op hd nm other a len arg = ok (r, h') → True\n"),
    ("account: connecting may change the account", GATE,
     "  connect : ∀ h address port kind r h', inst.connect h address port kind = ok (r, h') →\n"
     "    Same (acct h') (acct h)\n",
     "  connect : ∀ h address port kind r h', inst.connect h address port kind = ok (r, h') →\n"
     "    True\n"),
    ("host: a call by a name may change memory outside the region", GATE,
     "    ∃ r h', inst.named h op hd nm other a len arg = ok (r, h') ∧\n"
     "      (∀ x, (mem h').perm x = (mem h).perm x) ∧\n"
     "      (∀ x : BitVec 64, ¬ Sfi.validAddr L x.toNat → (mem h').cells x = (mem h).cells x)",
     "    ∃ r h', inst.named h op hd nm other a len arg = ok (r, h') ∧\n"
     "      (∀ x, (mem h').perm x = (mem h).perm x) ∧\n      True"),
    ("host: connecting may change memory", GATE,
     "    ∃ r h', inst.connect h address port kind = ok (r, h') ∧ mem h' = mem h\n",
     "    ∃ r h', inst.connect h address port kind = ok (r, h') ∧ True\n"),
    ("setup: the new sandbox need not lie apart from those that are noted", SETUP,
     "        ∀ l0 ∈ (acct h0).places.val, ApartR l0 g.layout ⦄ := by",
     "        ∀ l0 ∈ (acct h0).places.val, True ⦄ := by"),
    ("host: writing code may write another word", GATE,
     "    ∃ h', inst.write_code h a w = ok h' ∧ mem h' = (mem h).write32 a.bv w.bv\n  read :",
     "    ∃ h', inst.write_code h a w = ok h' ∧ True\n  read :"),
]


def build() -> tuple[bool, str]:
    r = subprocess.run(["lake", "build", "CheckerProof"], cwd=ROOT / "refinement",
                       capture_output=True, text=True)
    if r.returncode == 0:
        return True, ""
    m = re.search(r"error: (CheckerProof/\w+\.lean):(\d+)", r.stdout + r.stderr)
    return False, f"{m.group(1)}:{m.group(2)}" if m else "?"


def main() -> int:
    files = sorted({f for _, f, _, _ in MUTANTS})
    saved = {f: f.read_text() for f in files}
    bad = 0
    ran = 0
    try:
        ok, where = build()
        if not ok:
            print(f"original does not build ({where})")
            return 1
        only = sys.argv[1:]
        for name, f, old, new in MUTANTS:
            if only and not any(o in name for o in only):
                continue
            ran += 1
            src = saved[f]
            if src.count(old) != 1:
                print(f"STALE     {name}: text occurs {src.count(old)} times")
                bad += 1
                continue
            f.write_text(src.replace(old, new))
            ok, where = build()
            f.write_text(src)
            if ok:
                print(f"SURVIVED  {name}")
                bad += 1
            else:
                print(f"killed    {name}  ({where})")
            sys.stdout.flush()
    finally:
        for f, text in saved.items():
            f.write_text(text)
    print(f"{ran - bad} of {ran} mutants killed")
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main())
