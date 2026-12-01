/-
  What sandboxed code reads.

  The theorems of `Step.lean` and `Run.lean` say what a step of accepted
  code changes. This file says what it reads: bytes of the tenant's region,
  and the words of the code cache that it executes, and nothing else.

  It is said without a list of the addresses a step reads, which the
  engine's machine does not have. Take two states of the machine that are
  the same but for memory, and whose memory holds the same in the tenant's
  region and in the code cache (`Alike`). What memory holds anywhere else
  may differ in any way: that is the nucleus's own memory, and the memory
  of other tenants. Then a step of accepted code from the one is matched
  by a step from the other, and the two states after it are alike again
  (`step_alike`), over any number of steps (`steps_alike`). So no register,
  no flag, no byte of the region and no decision of accepted code depends
  on a byte outside the tenant's region and the code cache.

  How it is proven: every instruction on the whitelist but the loads and
  the stores does the same whatever memory holds (`Quiet`, `rep_quiet`). A
  load reads through a checked addressing mode: if the machine lets it
  through, its bytes are bytes of the region (`load_in_region`), which the
  two memories share; if not, it faults in both. A store writes the same
  bytes into both.

  Not said here: what the nucleus reads when sandboxed code enters it, and
  what can be learned from how long a step takes.
-/
import SfiArm64.Run

open Sfi

namespace SfiArm64

open Arm64 (State Memory Perm Program Step Steps)

variable {prog : Program}

/-! ## Memory that is the same in some bytes -/

theorem isLazyFree_of_cells {m m' : Memory} {a : BitVec 64} (h : m'.cells a = m.cells a) :
    m'.isLazyFree a = m.isLazyFree a := by
  simp only [Memory.isLazyFree, h]

theorem read8_of_cells {m m' : Memory} {a : BitVec 64} (h : m'.cells a = m.cells a) :
    m'.read8 a = m.read8 a := by
  simp only [Memory.read8, h]

/-- The `n` bytes from `ea` on hold the same in both memories: contents
and permissions. -/
def SameAt (m m' : Memory) (ea : BitVec 64) (n : Nat) : Prop :=
  ∀ i, i < n → m'.cells (ea + BitVec.ofNat 64 i) = m.cells (ea + BitVec.ofNat 64 i)

theorem SameAt.zero {m m' : Memory} {ea : BitVec 64} {n : Nat} (h : SameAt m m' ea (n + 1)) :
    m'.cells ea = m.cells ea := by
  simpa using h 0 (by omega)

theorem SameAt.succ {m m' : Memory} {ea : BitVec 64} {n : Nat} (h : SameAt m m' ea (n + 1)) :
    SameAt m m' (ea + 1#64) n := by
  intro i hi
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_comm 1 i]
  exact h (i + 1) (by omega)

theorem SameAt.mono {m m' : Memory} {ea : BitVec 64} {n k : Nat} (h : SameAt m m' ea n)
    (hk : k ≤ n) : SameAt m m' ea k :=
  fun i hi => h i (by omega)

theorem allPerm_congr {m m' : Memory} (p : Option Perm → Bool) :
    ∀ (n : Nat) (ea : BitVec 64), SameAt m m' ea n → m'.allPerm p ea n = m.allPerm p ea n
  | 0, _, _ => rfl
  | n + 1, ea, h => by
    simp only [Memory.allPerm]
    rw [perm_of_cells h.zero, allPerm_congr p n (ea + 1#64) h.succ]

theorem allNoLazyFree_congr {m m' : Memory} :
    ∀ (n : Nat) (ea : BitVec 64), SameAt m m' ea n →
      m'.allNoLazyFree ea n = m.allNoLazyFree ea n
  | 0, _, _ => rfl
  | n + 1, ea, h => by
    simp only [Memory.allNoLazyFree]
    rw [isLazyFree_of_cells h.zero, allNoLazyFree_congr n (ea + 1#64) h.succ]

/-- Whether the machine lets a load through is a matter of the bytes it
would read. -/
theorem canRead_congr {m m' : Memory} {ea : BitVec 64} {n : Nat} (h : SameAt m m' ea n) :
    m'.canRead ea n = m.canRead ea n := by
  simp only [Memory.canRead, allPerm_congr _ n ea h, allNoLazyFree_congr n ea h]

/-- Whether the machine lets a store through is a matter of the bytes it
would write. -/
theorem canWrite_congr {m m' : Memory} {ea : BitVec 64} {n : Nat} (h : SameAt m m' ea n) :
    m'.canWrite ea n = m.canWrite ea n := by
  simp only [Memory.canWrite, allPerm_congr _ n ea h]

/-- What a load reads is a matter of the bytes it reads. -/
theorem readSized_congr {m m' : Memory} {ea : BitVec 64} {sz : Arm64.MemWidth} (sg : Bool)
    (h : SameAt m m' ea sz.bytes) : m'.readSized sz sg ea = m.readSized sz sg ea := by
  have c : ∀ i, i < sz.bytes →
      m'.read8 (ea + BitVec.ofNat 64 i) = m.read8 (ea + BitVec.ofNat 64 i) :=
    fun i hi => read8_of_cells (h i hi)
  cases sz
  · have c0 := c 0 (by decide)
    simp only [BitVec.add_zero] at c0
    simp only [Memory.readSized, c0]
  · simp only [Memory.readSized, Memory.read16, c 0 (by decide), c 1 (by decide)]
  · simp only [Memory.readSized, Memory.read32, c 0 (by decide), c 1 (by decide),
      c 2 (by decide), c 3 (by decide)]
  · simp only [Memory.readSized, Memory.read64, c 0 (by decide), c 1 (by decide),
      c 2 (by decide), c 3 (by decide), c 4 (by decide), c 5 (by decide), c 6 (by decide),
      c 7 (by decide)]

/-- A byte after a store is a matter of the byte before it and of the
store. -/
theorem cells_write8_congr {m m' : Memory} {a : BitVec 64} (b : BitVec 64) (v : BitVec 8)
    (h : m'.cells a = m.cells a) : (m'.write8 b v).cells a = (m.write8 b v).cells a := by
  by_cases hab : a = b
  · subst hab
    simp only [Memory.write8, Memory.rawPerm, ↓reduceIte, h]
  · rw [cells_write8_ne _ _ hab, cells_write8_ne _ _ hab, h]

theorem cells_writeSized_congr {m m' : Memory} {a : BitVec 64} (sz : Arm64.MemWidth)
    (ea v : BitVec 64) (h : m'.cells a = m.cells a) :
    (m'.writeSized sz ea v).cells a = (m.writeSized sz ea v).cells a := by
  cases sz <;>
    simp only [Memory.writeSized, Memory.write16, Memory.write32, Memory.write64] <;>
    repeat (first | exact h | apply cells_write8_congr)

/-! ## Instructions that do not touch memory -/

/-- An instruction that does not touch memory leaves it as it was. -/
theorem Quiet.mem {j : Arm64.Instr} (h : Quiet j) (prog : Program) (s : State) :
    (prog.evalInst j s).mem = s.mem := by
  have h1 := h.eq prog s s.mem
  have h2 : s.setMem s.mem = s := rfl
  rw [h2] at h1
  exact (congrArg State.mem h1).trans rfl

/-- Every instruction that a rule instruction stands for is a load through
an addressing mode of the rules, a store through one, or an instruction
that does not touch memory. -/
theorem rep_quiet {i : Sfi.Instr} {j : Arm64.Instr} (h : Rep i j) :
    (∃ rw sz t m, i = .ldr t m ∧ j = .ldr rw sz false (xreg t) (xmode m)) ∨
    (∃ sz t m, i = .str t m ∧ j = .str sz (xreg t) (xmode m)) ∨ Quiet j := by
  cases h with
  | ldr rw sz t m => exact Or.inl ⟨rw, sz, t, m, rfl, rfl⟩
  | str sz t m => exact Or.inr (Or.inl ⟨sz, t, m, rfl, rfl⟩)
  | vec _ _ _ _ _ _ hq => exact Or.inr (Or.inr hq)
  | _ =>
    refine Or.inr (Or.inr ?_)
    quiet [Arm64.execLogicalShift, Arm64.execAddSubShift, Arm64.execAddSubImm,
      Arm64.execLogicalImm, Arm64.execAddSubExt, Arm64.execAddSubCarry, Arm64.execCondCompare,
      Arm64.execMoveWide, Arm64.execBitfield, Arm64.execCondSelect, Arm64.execDataProc1,
      Arm64.execDataProc2, Arm64.execDataProc3]

/-! ## Loads and stores -/

/-- A load with a checked base and no write-back: if the machine lets it
through, the target register gets what memory holds; if not, it faults. -/
theorem execLdr_eq (s : State) (rw : Arm64.RegWidth) (sz : Arm64.MemWidth) (rt : Arm64.Reg)
    (addr : Arm64.AddrMode) (h1 : Arm64.checkAddrSPAligned s addr = true)
    (h2 : (Arm64.evalAddrMode s addr).2 = none) :
    Arm64.execLdr rw sz false rt addr s =
      if s.mem.canRead (Arm64.evalAddrMode s addr).1 sz.bytes = true then
        (s.writeReg rw rt (s.mem.readSized sz false (Arm64.evalAddrMode s addr).1)).advancePC
      else s.setStatus (.Exception "permission fault") := by
  unfold Arm64.execLdr
  simp only [h1, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  generalize Arm64.evalAddrMode s addr = r at h2
  obtain ⟨ea, wb⟩ := r
  simp only at h2
  subst h2
  simp only
  by_cases hc : s.mem.canRead ea sz.bytes = true
  · simp only [hc, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  · have hc' : s.mem.canRead ea sz.bytes = false := by simpa using hc
    simp only [hc', Bool.not_false, ↓reduceIte, Bool.false_eq_true]

/-- A store with a checked base and no write-back: if the machine lets it
through, memory gets the register; if not, it faults. -/
theorem execStr_eq (s : State) (sz : Arm64.MemWidth) (rt : Arm64.Reg) (addr : Arm64.AddrMode)
    (h1 : Arm64.checkAddrSPAligned s addr = true) (h2 : (Arm64.evalAddrMode s addr).2 = none) :
    Arm64.execStr sz rt addr s =
      if s.mem.canWrite (Arm64.evalAddrMode s addr).1 sz.bytes = true then
        (s.setMem (s.mem.writeSized sz (Arm64.evalAddrMode s addr).1 (s.readReg64 rt))).advancePC
      else s.setStatus (.Exception "permission fault") := by
  unfold Arm64.execStr
  simp only [h1, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  generalize Arm64.evalAddrMode s addr = r at h2
  obtain ⟨ea, wb⟩ := r
  simp only at h2
  subst h2
  simp only
  by_cases hc : s.mem.canWrite ea sz.bytes = true
  · simp only [hc, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  · simp only [Bool.not_eq_true] at hc
    simp only [hc, Bool.not_false, ↓reduceIte, Bool.false_eq_true]

/-- A store through an accepted addressing mode that the machine lets
through writes bytes of the tenant's region only. -/
theorem store_in_region {L : Layout} (hL : Fits L) {s : State} (h : Inv prog L s) {m : Mode}
    (hm : modeOk L m = true) (sz : Arm64.MemWidth)
    (hw : s.mem.canWrite (Arm64.evalAddrMode s (xmode m)).1 sz.bytes = true) :
    ∀ i, i < sz.bytes →
      validAddr L ((Arm64.evalAddrMode s (xmode m)).1 + BitVec.ofNat 64 i).toNat := by
  obtain ⟨-, -, hlo, hhi⟩ := mode_ok hL h hm
  intro i hi
  generalize (Arm64.evalAddrMode s (xmode m)).1 = ea at hw hlo hhi ⊢
  have hb : sz.bytes ≤ 8 := by cases sz <;> decide
  have hd := hL.data
  have hwi := (allPerm_iff s.mem _ ea sz.bytes).mp hw i hi
  have hat : (ea + BitVec.ofNat 64 i).toNat = ea.toNat + i := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    simp only [dataSize] at hhi hd
    omega
  by_cases hv : validAddr L (ea + BitVec.ofNat 64 i).toNat
  · exact hv
  · have hgz : inGuardZone L (ea + BitVec.ofNat 64 i).toNat := by
      simp only [validAddr, inGuardZone, dataSize] at hv hhi ⊢
      omega
    rw [(h.mem.guard _ hgz).2.1] at hwi
    simp at hwi

/-! ## States that sandboxed code cannot tell apart -/

/-- Two states that sandboxed code cannot tell apart: they are the same
state but for memory, and memory holds the same, contents and permissions,
in the tenant's region and in the code cache. Everywhere else the two
memories may differ in any way. -/
structure Alike (L : Layout) (s t : State) : Prop where
  rest : t = s.setMem t.mem
  cells : ∀ a : BitVec 64, validAddr L a.toNat ∨ inCode L a.toNat → t.mem.cells a = s.mem.cells a

theorem Alike.refl (L : Layout) (s : State) : Alike L s s := ⟨rfl, fun _ _ => rfl⟩

theorem Alike.symm {L : Layout} {s t : State} (h : Alike L s t) : Alike L t s := by
  obtain ⟨hr, hc⟩ := h
  refine ⟨?_, fun a ha => (hc a ha).symm⟩
  rw [hr]
  rfl

theorem Alike.trans {L : Layout} {s t u : State} (h1 : Alike L s t) (h2 : Alike L t u) :
    Alike L s u := by
  obtain ⟨hr1, hc1⟩ := h1
  obtain ⟨hr2, hc2⟩ := h2
  refine ⟨?_, fun a ha => (hc2 a ha).trans (hc1 a ha)⟩
  rw [hr2, hr1]
  rfl

/-- Alike states have the same registers, flags, `sp`, pc and status: all
of the machine that is not memory. -/
theorem Alike.regs {L : Layout} {s t : State} (h : Alike L s t) :
    t.regs = s.regs ∧ t.vregs = s.vregs ∧ t.sp = s.sp ∧ t.pc = s.pc ∧ t.pstate = s.pstate ∧
      t.fpsr = s.fpsr ∧ t.status = s.status := by
  rw [h.rest]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- A state with other memory that holds the same in the tenant's region
and in the code cache is alike. -/
theorem alike_setMem {L : Layout} (s : State) (m : Memory)
    (h : ∀ a : BitVec 64, validAddr L a.toNat ∨ inCode L a.toNat → m.cells a = s.mem.cells a) :
    Alike L s (s.setMem m) := ⟨rfl, h⟩

/-- Alike states are one state with two memories. -/
theorem Alike.cases {L : Layout} {s t : State} (h : Alike L s t) :
    ∃ m : Memory, t = s.setMem m ∧
      ∀ a : BitVec 64, validAddr L a.toNat ∨ inCode L a.toNat → m.cells a = s.mem.cells a :=
  ⟨t.mem, h.rest, h.cells⟩

/-! ## One instruction -/

/-- Running an engine instruction that an accepted rule instruction stands
for, from two states that are alike, gives two states that are alike. -/
theorem exec_alike {L : Layout} (hL : Fits L) (prog : Program) {s t : State}
    (hs : Inv prog L s) (ht : Inv prog L t) (ha : Alike L s t) {i : Sfi.Instr}
    {j : Arm64.Instr} (hacc : accepts L s.pc.toNat i = true) (hrep : Rep i j) :
    Alike L (prog.evalInst j s) (prog.evalInst j t) := by
  obtain ⟨m', rfl, hcells⟩ := ha.cases
  have hsame : ∀ (ea : BitVec 64) (n : Nat),
      (∀ k, k < n → validAddr L (ea + BitVec.ofNat 64 k).toNat) → SameAt s.mem m' ea n :=
    fun ea n hv k hk => hcells _ (Or.inl (hv k hk))
  rcases rep_quiet hrep with ⟨rw, sz, r, m, rfl, rfl⟩ | ⟨sz, r, m, rfl, rfl⟩ | hq
  · -- a load
    simp only [accepts, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hacc
    obtain ⟨⟨-, hm⟩, -⟩ := hacc
    obtain ⟨h1, h2, -, -⟩ := mode_ok hL hs hm
    have es : prog.evalInst (.ldr rw sz false (xreg r) (xmode m)) s =
        Arm64.execLdr rw sz false (xreg r) (xmode m) s := rfl
    have et : prog.evalInst (.ldr rw sz false (xreg r) (xmode m)) (s.setMem m') =
        Arm64.execLdr rw sz false (xreg r) (xmode m) (s.setMem m') := rfl
    rw [es, et, execLdr_eq s rw sz _ _ h1 h2, execLdr_eq (s.setMem m') rw sz _ _ h1 h2]
    have hea : Arm64.evalAddrMode (s.setMem m') (xmode m) = Arm64.evalAddrMode s (xmode m) := rfl
    have hmem : (s.setMem m').mem = m' := rfl
    rw [hea, hmem]
    generalize hgen : (Arm64.evalAddrMode s (xmode m)).1 = ea
    by_cases hr : s.mem.canRead ea sz.bytes = true
    · have hin := load_in_region hL hs hm sz (hgen ▸ hr)
      rw [hgen] at hin
      have hsm := hsame ea sz.bytes hin
      have hr' : m'.canRead ea sz.bytes = true := (canRead_congr hsm).trans hr
      simp only [hr, hr', ↓reduceIte, readSized_congr false hsm]
      exact ⟨rfl, hcells⟩
    · have hr' : ¬ m'.canRead ea sz.bytes = true := by
        intro hc
        have hin := load_in_region hL ht hm sz (hea ▸ hmem ▸ hgen ▸ hc)
        rw [hea, hgen] at hin
        exact hr ((canRead_congr (hsame ea sz.bytes hin)).symm.trans hc)
      simp only [hr, hr']
      exact ⟨rfl, hcells⟩
  · -- a store
    simp only [accepts, Bool.and_eq_true, decide_eq_true_eq] at hacc
    obtain ⟨hm, -⟩ := hacc
    obtain ⟨h1, h2, -, -⟩ := mode_ok hL hs hm
    have es : prog.evalInst (.str sz (xreg r) (xmode m)) s =
        Arm64.execStr sz (xreg r) (xmode m) s := rfl
    have et : prog.evalInst (.str sz (xreg r) (xmode m)) (s.setMem m') =
        Arm64.execStr sz (xreg r) (xmode m) (s.setMem m') := rfl
    rw [es, et, execStr_eq s sz _ _ h1 h2, execStr_eq (s.setMem m') sz _ _ h1 h2]
    have hea : Arm64.evalAddrMode (s.setMem m') (xmode m) = Arm64.evalAddrMode s (xmode m) := rfl
    have hmem : (s.setMem m').mem = m' := rfl
    have hreg : (s.setMem m').readReg64 (xreg r) = s.readReg64 (xreg r) := rfl
    rw [hea, hmem, hreg]
    generalize hgen : (Arm64.evalAddrMode s (xmode m)).1 = ea
    by_cases hw : s.mem.canWrite ea sz.bytes = true
    · have hin := store_in_region hL hs hm sz (hgen ▸ hw)
      rw [hgen] at hin
      have hw' : m'.canWrite ea sz.bytes = true :=
        (canWrite_congr (hsame ea sz.bytes hin)).trans hw
      simp only [hw, hw', ↓reduceIte]
      exact ⟨rfl, fun a ha => cells_writeSized_congr sz ea _ (hcells a ha)⟩
    · have hw' : ¬ m'.canWrite ea sz.bytes = true := by
        intro hc
        have hin := store_in_region hL ht hm sz (hea ▸ hmem ▸ hgen ▸ hc)
        rw [hea, hgen] at hin
        exact hw ((canWrite_congr (hsame ea sz.bytes hin)).symm.trans hc)
      simp only [hw, hw']
      exact ⟨rfl, hcells⟩
  · -- an instruction that does not touch memory
    rw [hq.eq prog s m']
    refine ⟨rfl, fun a ha => ?_⟩
    show m'.cells a = (prog.evalInst j s).mem.cells a
    rw [hq.mem prog s]
    exact hcells a ha

/-! ## One step, and any number of steps -/

/-- What the engine fetches is a matter of the four bytes at the pc. -/
theorem fetchMem_congr (prog : Program) {m m' : Memory} {pc : BitVec 64}
    (h : SameAt m m' pc 4) : prog.fetchMem m' pc = prog.fetchMem m pc := by
  have e1 : m'.canExec pc 4 = m.canExec pc 4 := by
    simp only [Memory.canExec, allPerm_congr _ 4 pc h]
  have e2 : m'.read32 pc = m.read32 pc := read32_congr h
  simp only [Program.fetchMem, e1, e2]

/-- One step of the tenant reads nothing outside the tenant's region and
the code cache. From two states that are alike, at a pc that is not a
hooked entry point: a step from the one is matched by a step from the
other, and the states after the two steps are alike. -/
theorem step_alike {L : Layout} (hL : Fits L) {prog : Program} {s t s' : State}
    (hs : Inv prog L s) (ht : Inv prog L t) (ha : Alike L s t)
    (hx : prog.externAt? s.pc = none) (h : Step prog s s') :
    ∃ t', Step prog t t' ∧ Alike L s' t' := by
  obtain ⟨m', rfl, hcells⟩ := ha.cases
  have hf : prog.fetchMem (s.setMem m').mem (s.setMem m').pc = prog.fetchMem s.mem s.pc :=
    fetchMem_congr prog fun k hk => hcells _ (Or.inr (inCode_add hL hs.pc hk))
  cases h with
  | exec h_run h_fetch =>
    rename_i inst
    refine ⟨prog.evalInst inst (s.setMem m'), Step.exec h_run (hf.trans h_fetch), ?_⟩
    rcases hs.code s.pc hs.pc hx with hw | hz
    · rcases fetch_ok hL prog hs hx hw with hnone | ⟨i, j, hacc, hr, hj⟩
      · rw [hnone] at h_fetch
        cases h_fetch
      · rw [hj] at h_fetch
        cases h_fetch
        exact exec_alike hL prog hs ht ⟨rfl, hcells⟩ hacc hr
    · have hnone : prog.fetchMem s.mem s.pc = none := by
        simp only [Program.fetchMem, hz, decode_zero, ite_self]
      rw [hnone] at h_fetch
      cases h_fetch
  | halt_unmapped h_run h_fetch h_ext =>
    exact ⟨_, Step.halt_unmapped h_run (hf.trans h_fetch) h_ext, rfl, hcells⟩
  | extern h_run h_ext h_keep h_symtab => rw [hx] at h_ext; cases h_ext
  | extern_fault h_run h_ext h_nkeep => rw [hx] at h_ext; cases h_ext

/-- What sandboxed code reads, over a run. Take two states that are alike:
the same registers, flags and pc, and memory that holds the same in the
tenant's region and in the code cache, and anything at all elsewhere.
However many steps accepted code takes from the one, it takes as many from
the other, and the two states at the end are alike: the same registers,
flags, pc and status (`Alike.regs`), and the same bytes in the region and
in the code cache.

So nothing that accepted code computes, stores or decides depends on a
byte of memory outside its region and its code cache. -/
theorem steps_alike {L : Layout} (hL : Fits L) {prog : Program} (hn : NoHooks L prog)
    {s t s' : State} (hs : Inv prog L s) (ht : Inv prog L t) (ha : Alike L s t)
    (h : Steps prog s s') : ∃ t', Steps prog t t' ∧ Alike L s' t' := by
  induction h generalizing t with
  | refl s => exact ⟨t, Steps.refl t, ha⟩
  | step h1 _ ih =>
    obtain ⟨t1, ht1, ha1⟩ := step_alike hL hs ht ha (hn _ hs.pc) h1
    obtain ⟨t', ht', ha'⟩ := ih (step_safe hL hn hs h1).1 (step_safe hL hn ht ht1).1 ha1
    exact ⟨t', Steps.step ht1 ht', ha'⟩

/-! ## Runs of the whole system -/

theorem cells_write32_congr {m m' : Memory} {a : BitVec 64} (b : BitVec 64) (w : BitVec 32)
    (h : m'.cells a = m.cells a) : (m'.write32 b w).cells a = (m.write32 b w).cells a := by
  simp only [Memory.write32]
  repeat (first | exact h | apply cells_write8_congr)

open Classical in
/-- The memory that holds what `m` holds at the addresses `p` names, and
what `n` holds everywhere else. -/
noncomputable def patch (p : BitVec 64 → Prop) (m n : Memory) : Memory :=
  ⟨fun a => if p a then m.cells a else n.cells a⟩

theorem patch_in {p : BitVec 64 → Prop} {m n : Memory} {a : BitVec 64} (h : p a) :
    (patch p m n).cells a = m.cells a := by
  simp only [patch, h, ↓reduceIte]

theorem patch_out {p : BitVec 64 → Prop} {m n : Memory} {a : BitVec 64} (h : ¬ p a) :
    (patch p m n).cells a = n.cells a := by
  simp only [patch, h, ↓reduceIte]

/-- One move of the whole system, from two states that are alike. The
tenant's step from the one is matched by its step from the other
(`step_alike`). Where the nucleus puts code into the code cache of the
one, or changes the region of the one, the same move from the other is
the one that puts the same bytes there (`patch`) and leaves the rest of
the other's memory as it is. Where the host overwrites `x18`, it does so
with the same value. The states after the two moves are alike. -/
theorem move_alike {L : Layout} (hL : Fits L) {prog : Program} {s t s' : State}
    (hs : Inv prog L s) (ht : Inv prog L t) (ha : Alike L s t)
    (hx : prog.externAt? s.pc = none) (h : Move prog L s s') :
    ∃ t', Move prog L t t' ∧ Alike L s' t' := by
  cases h with
  | step h1 =>
    obtain ⟨t', h1', ha'⟩ := step_alike hL hs ht ha hx h1
    exact ⟨t', .step h1', ha'⟩
  | install m hcells hperm hacc =>
    obtain ⟨m', rfl, hal⟩ := ha.cases
    refine ⟨_, .install (patch (fun a => inCode L a.toNat) m m') (fun a hn => patch_out hn)
      (fun a => ?_) (fun a hv hxa => ?_), rfl, fun a hr => ?_⟩
    · by_cases hc : inCode L a.toNat
      · rw [perm_of_cells (patch_in (p := fun a => inCode L a.toNat) hc), hperm a]
        exact (perm_of_cells (hal a (Or.inr hc))).symm
      · exact perm_of_cells (patch_out hc)
    · have e : (patch (fun a => inCode L a.toNat) m m').read32 a = m.read32 a :=
        read32_congr fun i hi => patch_in (p := fun a => inCode L a.toNat) (inCode_add hL hv hi)
      rw [e]
      exact hacc a hv hxa
    · show (patch (fun a => inCode L a.toNat) m m').cells a = m.cells a
      by_cases hc : inCode L a.toNat
      · exact patch_in (p := fun a => inCode L a.toNat) hc
      · rw [patch_out hc, hcells a hc]
        exact hal a hr
  | region m hcells =>
    obtain ⟨m', rfl, hal⟩ := ha.cases
    refine ⟨_, .region (patch (fun a => validAddr L a.toNat) m m') (fun a hn => patch_out hn),
      rfl, fun a hr => ?_⟩
    show (patch (fun a => validAddr L a.toNat) m m').cells a = m.cells a
    by_cases hv : validAddr L a.toNat
    · exact patch_in (p := fun a => validAddr L a.toNat) hv
    · rw [patch_out hv, hcells a hv]
      exact hal a hr
  | host v =>
    obtain ⟨m', rfl, hal⟩ := ha.cases
    exact ⟨_, .host v, rfl, hal⟩

/-- What sandboxed code reads, over a run of the whole system. Take two
states that are alike, and any run from the one: the tenant executes, the
nucleus puts accepted code into the code cache and changes the tenant's
region, the host overwrites `x18`. Then there is a run from the other in
which the tenant takes the same number of steps and the nucleus and the
host do the same (`move_alike`), and the two states at the end are alike.

So whatever the tenant can come to see in a run, it can come to see
whatever memory holds outside its region and its code cache: what it sees
tells it nothing about that memory. -/
theorem run_alike {L : Layout} (hL : Fits L) {prog : Program} (hn : NoHooks L prog)
    {s t s' : State} (hs : Inv prog L s) (ht : Inv prog L t) (ha : Alike L s t)
    (h : Run prog L s s') : ∃ t', Run prog L t t' ∧ Alike L s' t' := by
  induction h generalizing t with
  | refl s => exact ⟨t, .refl t, ha⟩
  | move h1 _ ih =>
    obtain ⟨t1, ht1, ha1⟩ := move_alike hL hs ht ha (hn _ hs.pc) h1
    obtain ⟨t', ht', ha'⟩ :=
      ih (move_inv hL hn.keep hs h1) (move_inv hL hn.keep ht ht1) ha1
    exact ⟨t', .move ht1 ht', ha'⟩

end SfiArm64
