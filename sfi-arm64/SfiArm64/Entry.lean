/-
  The nucleus's entry code on the engine's machine.

  Sandboxed code leaves through the entry slot, a single `b` to the entry
  code (`EntryCode.lean`). This file runs those instructions on the engine's
  semantics and proves what they do to the registers the sandbox relies on.

  * `entry_call`: from the entry slot the machine reaches the call of the
    handler. Until then nothing has changed but `x0`, `x17`, `x30`, the
    flags' slot in the frame, and the pc.
  * `entry_return`: from the instruction after the call, with an address
    `a` other than 0 in `x0`, the machine reaches `a` with `a` in `x24` and
    `x30`. Nothing else has changed but `x17` and the flags.

  What the handler does between the two is not machine code here: it is
  Rust, proven separately (`refinement/CheckerProof/Gate.lean`).
-/
import SfiArm64.Run
import SfiArm64.EntryCode

open Sfi

namespace SfiArm64

open Arm64 (State Memory Perm Program Step Steps)

/-! ## Runs -/

theorem Steps.trans {prog : Program} {s1 s2 s3 : State} (h12 : Steps prog s1 s2)
    (h23 : Steps prog s2 s3) : Steps prog s1 s3 := by
  induction h12 with
  | refl _ => exact h23
  | step h _ ih => exact Steps.step h (ih h23)

theorem Steps.one {prog : Program} {s1 s2 : State} (h : Step prog s1 s2) : Steps prog s1 s2 :=
  Steps.step h (Steps.refl _)

/-! ## Memory -/

theorem allNoLazyFree_iff (m : Memory) (ea : BitVec 64) (n : Nat) :
    m.allNoLazyFree ea n = true ↔ ∀ i, i < n → m.isLazyFree (ea + BitVec.ofNat 64 i) = false := by
  induction n generalizing ea with
  | zero => simp [Memory.allNoLazyFree]
  | succ n ih =>
    simp only [Memory.allNoLazyFree, Bool.and_eq_true, Bool.not_eq_true', ih]
    constructor
    · rintro ⟨h0, hr⟩ i hi
      cases i with
      | zero => simpa using h0
      | succ i =>
        have := hr i (by omega)
        rwa [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_comm 1 i] at this
    · intro h
      refine ⟨by simpa using h 0 (by omega), fun i hi => ?_⟩
      have := h (i + 1) (by omega)
      rwa [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_comm 1 i]

/-- A write does not make a byte reclaimable. -/
theorem isLazyFree_write8 (m : Memory) (a b : BitVec 64) (v : BitVec 8)
    (h : m.isLazyFree a = false) : (m.write8 b v).isLazyFree a = false := by
  unfold Memory.isLazyFree Memory.write8 at *
  by_cases hab : a = b
  · subst hab
    simp only [↓reduceIte]
    cases m.rawPerm a <;> rfl
  · simpa only [hab, ↓reduceIte] using h

theorem isLazyFree_write64 (m : Memory) (a b v : BitVec 64) (h : m.isLazyFree a = false) :
    (m.writeSized .X64 b v).isLazyFree a = false := by
  simp only [Memory.writeSized, Memory.write64]
  repeat apply isLazyFree_write8
  exact h

theorem read64_congr {m m' : Memory} {a : BitVec 64}
    (h : ∀ i, i < 8 → m'.cells (a + BitVec.ofNat 64 i) = m.cells (a + BitVec.ofNat 64 i)) :
    m'.read64 a = m.read64 a := by
  simp only [Memory.read64, Memory.read8]
  rw [h 0 (by decide), h 1 (by decide), h 2 (by decide), h 3 (by decide), h 4 (by decide),
    h 5 (by decide), h 6 (by decide), h 7 (by decide)]

/-! ## The entry code and the frame in memory -/

/-- The entry code lies at `E`: its words are in memory, executable, and no
address of it is a hooked entry point. -/
structure CodeAt (prog : Program) (E : BitVec 64) (m : Memory) : Prop where
  aligned : E.toNat % 4 = 0
  fits : E.toNat + 44 ≤ 2 ^ 64
  word : ∀ k (hk : k < 11), m.read32 (E + BitVec.ofNat 64 (4 * k)) = entryCode[k]
  exec : ∀ i, i < 44 → (m.perm (E + BitVec.ofNat 64 i)).x = true
  nohook : ∀ k, k < 11 → prog.externAt? (E + BitVec.ofNat 64 (4 * k)) = none

/-- The frame lies at `F`: 32 bytes of readable and writable memory, at an
address that is a multiple of 16 as the machine wants `sp` to be. -/
structure FrameAt (F : BitVec 64) (m : Memory) : Prop where
  aligned : F.toNat % 16 = 0
  fits : F.toNat + 32 ≤ 2 ^ 64
  rw : ∀ i, i < 32 → m.perm (F + BitVec.ofNat 64 i) = some Perm.rw
  noLazy : ∀ i, i < 32 → m.isLazyFree (F + BitVec.ofNat 64 i) = false

theorem FrameAt.canRead {F : BitVec 64} {m : Memory} (h : FrameAt F m) {o : Nat}
    (ho : o + 8 ≤ 32) : m.canRead (F + BitVec.ofNat 64 o) 8 = true := by
  simp only [Memory.canRead, Bool.and_eq_true]
  refine ⟨(allPerm_iff m _ _ 8).mpr fun i hi => ?_, (allNoLazyFree_iff m _ 8).mpr fun i hi => ?_⟩
  · rw [BitVec.add_assoc, ← BitVec.ofNat_add, h.rw (o + i) (by omega)]; rfl
  · rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact h.noLazy (o + i) (by omega)

theorem FrameAt.canWrite {F : BitVec 64} {m : Memory} (h : FrameAt F m) {o : Nat}
    (ho : o + 8 ≤ 32) : m.canWrite (F + BitVec.ofNat 64 o) 8 = true := by
  refine (allPerm_iff m _ _ 8).mpr fun i hi => ?_
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, h.rw (o + i) (by omega)]; rfl

/-- The machine accepts `F` as a stack pointer. -/
theorem FrameAt.spAligned {F : BitVec 64} {m : Memory} (h : FrameAt F m) {s : State}
    (hs : s.sp = F) : s.spAligned = true := by
  have := h.aligned
  simp only [State.spAligned, hs, beq_iff_eq]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_and, BitVec.toNat_ofNat]
  have e : (15 : Nat) = 2 ^ 4 - 1 := rfl
  rw [show (0b1111 % 2 ^ 64 : Nat) = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  omega

/-- A store into the frame keeps the frame and the entry code. -/
theorem FrameAt.store {F : BitVec 64} {m : Memory} (h : FrameAt F m) (ea v : BitVec 64) :
    FrameAt F (m.writeSized .X64 ea v) :=
  ⟨h.aligned, h.fits, fun i hi => by rw [perm_writeSized]; exact h.rw i hi,
    fun i hi => isLazyFree_write64 m _ ea v (h.noLazy i hi)⟩

theorem CodeAt.store {prog : Program} {E : BitVec 64} {m : Memory} (h : CodeAt prog E m)
    {ea : BitVec 64} (v : BitVec 64) (hw : m.canWrite ea 8 = true) :
    CodeAt prog E (m.writeSized .X64 ea v) := by
  refine ⟨h.aligned, h.fits, fun k hk => ?_, fun i hi => by rw [perm_writeSized]; exact h.exec i hi,
    h.nohook⟩
  rw [← h.word k hk]
  refine read32_congr fun i hi => store_cells (sz := .X64) v hw (Or.inr ?_)
  have := h.exec (4 * k + i) (by omega)
  rwa [BitVec.ofNat_add, ← BitVec.add_assoc] at this

/-- The engine fetches instruction `k` of the entry code. -/
theorem CodeAt.fetch {prog : Program} {E : BitVec 64} {m : Memory} (h : CodeAt prog E m)
    {k : Nat} (hk : k < 11) :
    prog.fetchMem m (E + BitVec.ofNat 64 (4 * k)) = Arm64.decode entryCode[k] := by
  have hal := h.aligned
  have hfit := h.fits
  have hn : (E + BitVec.ofNat 64 (4 * k)).toNat = E.toNat + 4 * k := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hexec : m.canExec (E + BitVec.ofNat 64 (4 * k)) 4 = true := by
    refine (allPerm_iff m _ _ 4).mpr fun i hi => ?_
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact h.exec (4 * k + i) (by omega)
  have hmod : (E.toNat + 4 * k) % 4 = 0 := by omega
  simp only [Program.fetchMem, h.nohook k hk, Option.isSome_none, Bool.false_eq_true, ↓reduceIte,
    hn, hmod, ne_eq, not_true_eq_false, hexec, Bool.not_true, h.word k hk]

/-- The entry code is still there in a memory that has the same permissions
and the same bytes at its addresses. -/
theorem CodeAt.congr {prog : Program} {E : BitVec 64} {m m' : Memory} (h : CodeAt prog E m)
    (hperm : ∀ a, m'.perm a = m.perm a)
    (hcells : ∀ i, i < 44 → m'.cells (E + BitVec.ofNat 64 i) = m.cells (E + BitVec.ofNat 64 i)) :
    CodeAt prog E m' := by
  refine ⟨h.aligned, h.fits, fun k hk => ?_, fun i hi => by rw [hperm]; exact h.exec i hi,
    h.nohook⟩
  rw [← h.word k hk]
  refine read32_congr fun i hi => ?_
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact hcells (4 * k + i) (by omega)

/-- The same for the frame. -/
theorem FrameAt.congr {F : BitVec 64} {m m' : Memory} (h : FrameAt F m)
    (hperm : ∀ a, m'.perm a = m.perm a)
    (hcells : ∀ i, i < 32 → m'.cells (F + BitVec.ofNat 64 i) = m.cells (F + BitVec.ofNat 64 i)) :
    FrameAt F m' := by
  refine ⟨h.aligned, h.fits, fun i hi => by rw [hperm]; exact h.rw i hi, fun i hi => ?_⟩
  have := h.noLazy i hi
  unfold Memory.isLazyFree at *
  rwa [hcells i hi]

/-! ## The instructions -/

theorem decode_slot : Arm64.decode slotWord = some (.b slotOffset) := by decide

theorem decode_e0 : Arm64.decode entryCode[0] = some (.sysReg true 0x5a10#15 (xreg 17)) := by
  decide
theorem decode_e1 :
    Arm64.decode entryCode[1] = some (.str .X64 (xreg 17) (.Offset .sp 16#64)) := by decide
theorem decode_e2 :
    Arm64.decode entryCode[2] = some (.ldr .W64 .X64 false (xreg 0) (.Offset .sp 8#64)) := by
  decide
theorem decode_e3 :
    Arm64.decode entryCode[3] = some (.ldr .W64 .X64 false (xreg 17) (.Offset .sp 0#64)) := by
  decide
theorem decode_e4 : Arm64.decode entryCode[4] = some (.blr (xreg 17)) := by decide
theorem decode_e5 :
    Arm64.decode entryCode[5] = some (.ldr .W64 .X64 false (xreg 17) (.Offset .sp 16#64)) := by
  decide
theorem decode_e6 : Arm64.decode entryCode[6] = some (.sysReg false 0x5a10#15 (xreg 17)) := by
  decide
theorem decode_e7 : Arm64.decode entryCode[7] = some (.cbz .W64 false (xreg 0) 16#64) := by
  decide
theorem decode_e8 :
    Arm64.decode entryCode[8] = some (.logicalShift .W64 .ORR (xreg 24) .xzr (xreg 0) .LSL 0) := by
  decide
theorem decode_e9 :
    Arm64.decode entryCode[9] = some (.logicalShift .W64 .ORR (xreg 30) .xzr (xreg 0) .LSL 0) := by
  decide
theorem decode_e10 : Arm64.decode entryCode[10] = some (.br (xreg 24)) := by decide

/-- A store through `sp` into memory that can be written. -/
theorem execStr_sp (s : State) (rt : Arm64.Reg) (off : BitVec 64) (hsp : s.spAligned = true)
    (hw : s.mem.canWrite (s.sp + off) 8 = true) :
    Arm64.execStr .X64 rt (.Offset .sp off) s =
      (s.setMem (s.mem.writeSized .X64 (s.sp + off) (s.readReg64 rt))).advancePC := by
  simp [Arm64.execStr, Arm64.checkAddrSPAligned, Arm64.checkRegSPAligned, Arm64.AddrMode.baseReg,
    Arm64.evalAddrMode, State.readReg64, Arm64.MemWidth.bytes, hsp, hw]

/-- A load through `sp` from memory that can be read. -/
theorem execLdr_sp (s : State) (d : Nat) (off : BitVec 64) (hsp : s.spAligned = true)
    (hr : s.mem.canRead (s.sp + off) 8 = true) :
    Arm64.execLdr .W64 .X64 false (xreg d) (.Offset .sp off) s =
      (s.writeReg64 (xreg d) (s.mem.read64 (s.sp + off))).advancePC := by
  simp [Arm64.execLdr, Arm64.checkAddrSPAligned, Arm64.checkRegSPAligned, Arm64.AddrMode.baseReg,
    Arm64.evalAddrMode, State.readReg64, Arm64.MemWidth.bytes, State.writeReg, Memory.readSized,
    hsp, hr]

set_option maxRecDepth 8192 in
theorem eval_slot (prog : Program) (s : State) :
    prog.evalInst (.b slotOffset) s = s.setPC (s.pc + slotOffset) := rfl

set_option maxRecDepth 8192 in
theorem eval_mrs (prog : Program) (s : State) :
    ∃ v, prog.evalInst (.sysReg true 0x5a10#15 (xreg 17)) s =
      (s.writeReg64 (xreg 17) v).advancePC := ⟨_, rfl⟩

set_option maxRecDepth 8192 in
theorem eval_str (prog : Program) (s : State) (off : BitVec 64) :
    prog.evalInst (.str .X64 (xreg 17) (.Offset .sp off)) s =
      Arm64.execStr .X64 (xreg 17) (.Offset .sp off) s := rfl

set_option maxRecDepth 8192 in
theorem eval_ldr (prog : Program) (s : State) (d : Nat) (off : BitVec 64) :
    prog.evalInst (.ldr .W64 .X64 false (xreg d) (.Offset .sp off)) s =
      Arm64.execLdr .W64 .X64 false (xreg d) (.Offset .sp off) s := rfl

set_option maxRecDepth 8192 in
theorem eval_blr (prog : Program) (s : State) :
    prog.evalInst (.blr (xreg 17)) s =
      (s.writeReg64 (xreg 30) (s.pc + 4#64)).setPC (s.readReg64 (xreg 17)) := rfl

set_option maxRecDepth 8192 in
theorem eval_msr (prog : Program) (s : State) :
    ∃ p, prog.evalInst (.sysReg false 0x5a10#15 (xreg 17)) s = (s.setPState p).advancePC :=
  ⟨_, rfl⟩

set_option maxRecDepth 8192 in
theorem eval_cbz (prog : Program) (s : State) (off : BitVec 64) :
    prog.evalInst (.cbz .W64 false (xreg 0) off) s =
      if (s.readReg64 (xreg 0) == 0#64) = true then s.setPC (s.pc + off) else s.advancePC := rfl

theorem evalLogical_orr_zero (y : BitVec 64) (ps : Arm64.PState) :
    Arm64.evalLogical .W64 .ORR 0#64 y ps = (y, none) := by
  simp [Arm64.evalLogical]

theorem shiftVal_lsl_zero (y : BitVec 64) : Arm64.shiftVal .W64 y .LSL 0 = y := by
  simp [Arm64.shiftVal, Arm64.shift64]

set_option maxRecDepth 8192 in
theorem eval_mov (prog : Program) (s : State) (d : Nat) :
    prog.evalInst (.logicalShift .W64 .ORR (xreg d) .xzr (xreg 0) .LSL 0) s =
      (s.writeReg64 (xreg d) (s.readReg64 (xreg 0))).advancePC := by
  simp [Program.evalInst, Arm64.execInstWithSvc, Arm64.execLogicalShift, State.writeReg,
    State.readReg, State.readReg64, evalLogical_orr_zero, shiftVal_lsl_zero]

set_option maxRecDepth 8192 in
theorem eval_br (prog : Program) (s : State) :
    prog.evalInst (.br (xreg 24)) s = s.setPC (s.readReg64 (xreg 24)) := rfl

/-! ## Running the entry code -/

/-- The entry slot lies at `S`: its word is in memory, executable, and `S`
is not a hooked entry point. -/
structure SlotAt (prog : Program) (S : BitVec 64) (m : Memory) : Prop where
  aligned : S.toNat % 4 = 0
  word : m.read32 S = slotWord
  exec : m.canExec S 4 = true
  nohook : prog.externAt? S = none

theorem SlotAt.fetch {prog : Program} {S : BitVec 64} {m : Memory} (h : SlotAt prog S m) :
    prog.fetchMem m S = some (.b slotOffset) := by
  have hal := h.aligned
  simp only [Program.fetchMem, h.nohook, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, hal,
    ne_eq, not_true_eq_false, h.exec, Bool.not_true, h.word, decode_slot]

/-- The machine runs at instruction `k` of the entry code, with `sp` at the
frame. -/
structure Mid (prog : Program) (E F : BitVec 64) (k : Nat) (s : State) : Prop where
  run : s.status = .Running
  pc : s.pc = E + BitVec.ofNat 64 (4 * k)
  sp : s.sp = F
  code : CodeAt prog E s.mem
  frame : FrameAt F s.mem

/-- The engine executes instruction `k`. -/
theorem Mid.step {prog : Program} {E F : BitVec 64} {k : Nat} {s : State} (h : Mid prog E F k s)
    (hk : k < 11) {i : Arm64.Instr} (hd : Arm64.decode entryCode[k] = some i) :
    Step prog s (prog.evalInst i s) :=
  Step.exec h.run (by rw [h.pc, h.code.fetch hk, hd])

theorem pc_next4 (E : BitVec 64) (k : Nat) :
    E + BitVec.ofNat 64 (4 * k) + 4#64 = E + BitVec.ofNat 64 (4 * (k + 1)) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.mul_succ]

/-- After an instruction that writes one register and goes on. -/
theorem Mid.reg {prog : Program} {E F : BitVec 64} {k : Nat} {s : State} (h : Mid prog E F k s)
    (d : Nat) (hd : d ≠ SP) (v : BitVec 64) :
    Mid prog E F (k + 1) (s.writeReg64 (xreg d) v).advancePC :=
  ⟨h.run, by show s.pc + 4#64 = _; rw [h.pc, pc_next4], (sp_writeReg64 s v hd).trans h.sp,
    h.code, h.frame⟩

/-- After an instruction that writes the flags and goes on. -/
theorem Mid.flags {prog : Program} {E F : BitVec 64} {k : Nat} {s : State} (h : Mid prog E F k s)
    (p : Arm64.PState) : Mid prog E F (k + 1) (s.setPState p).advancePC :=
  ⟨h.run, by show s.pc + 4#64 = _; rw [h.pc, pc_next4], h.sp, h.code, h.frame⟩

theorem greg_reg (s : State) (d k : Nat) (v : BitVec 64) (hk : k < 31) :
    greg (s.writeReg64 (xreg d) v).advancePC k = if d = k then v else greg s k :=
  greg_writeReg64 s d k v hk

/-- From the entry slot to the call of the handler. The machine arrives at
the address in the frame's first word, with the return address in `x30`.
`sp` is where it was. Of the registers, only `x0`, `x17` and `x30` have
changed, and of memory only the eight bytes at `sp + 16`. -/
theorem entry_call {prog : Program} {S E F : BitVec 64} {s : State}
    (hrun : s.status = .Running) (hpc : s.pc = S) (hE : S + slotOffset = E)
    (hslot : SlotAt prog S s.mem) (hsp : s.sp = F) (hcode : CodeAt prog E s.mem)
    (hframe : FrameAt F s.mem) :
    ∃ c, Steps prog s c ∧ c.status = .Running ∧ c.pc = s.mem.read64 F ∧ c.sp = F ∧
      greg c 30 = E + 20#64 ∧
      (∀ k, k < 31 → k ≠ 0 → k ≠ 17 → k ≠ 30 → greg c k = greg s k) ∧
      (∃ v, c.mem = s.mem.writeSized .X64 (F + 16#64) v) ∧
      CodeAt prog E c.mem ∧ FrameAt F c.mem := by
  -- the slot: b
  have st0 : Step prog s (prog.evalInst (.b slotOffset) s) :=
    Step.exec hrun (by rw [hpc, hslot.fetch])
  rw [eval_slot, hpc, hE] at st0
  obtain ⟨s1, hs1⟩ : ∃ x, x = s.setPC E := ⟨_, rfl⟩
  rw [← hs1] at st0
  have m0 : Mid prog E F 0 s1 := by
    subst hs1
    exact ⟨hrun, by show E = _; simp, hsp, hcode, hframe⟩
  have r1 : ∀ k, greg s1 k = greg s k := fun k => by rw [hs1]; rfl
  have mem1 : s1.mem = s.mem := by rw [hs1]; rfl
  -- mrs x17, nzcv
  obtain ⟨v1, e1⟩ := eval_mrs prog s1
  have st1 := m0.step (by decide) decode_e0
  rw [e1] at st1
  obtain ⟨s2, hs2⟩ : ∃ x, x = (s1.writeReg64 (xreg 17) v1).advancePC := ⟨_, rfl⟩
  rw [← hs2] at st1
  have m1 : Mid prog E F 1 s2 := hs2 ▸ m0.reg 17 (by decide) v1
  have r2 : ∀ k, k < 31 → greg s2 k = if 17 = k then v1 else greg s1 k :=
    fun k hk => hs2 ▸ greg_reg s1 17 k v1 hk
  have mem2 : s2.mem = s1.mem := by rw [hs2]; rfl
  -- str x17, [sp, #16]
  have hw2 : s2.mem.canWrite (s2.sp + 16#64) 8 = true := by
    rw [m1.sp]; exact m1.frame.canWrite (o := 16) (by omega)
  have st2 := m1.step (by decide) decode_e1
  rw [eval_str, execStr_sp s2 _ _ (m1.frame.spAligned m1.sp) hw2] at st2
  obtain ⟨s3, hs3⟩ : ∃ x, x = (s2.setMem (s2.mem.writeSized .X64 (s2.sp + 16#64)
      (s2.readReg64 (xreg 17)))).advancePC := ⟨_, rfl⟩
  rw [← hs3] at st2
  have m2 : Mid prog E F 2 s3 := by
    subst hs3
    exact ⟨m1.run, by show s2.pc + 4#64 = _; rw [m1.pc, pc_next4], m1.sp, m1.code.store _ hw2,
      m1.frame.store _ _⟩
  have r3 : ∀ k, greg s3 k = greg s2 k := fun k => by rw [hs3]; rfl
  have mem3 : s3.mem = s2.mem.writeSized .X64 (F + 16#64) (s2.readReg64 (xreg 17)) := by
    rw [hs3, ← m1.sp]; rfl
  -- ldr x0, [sp, #8]
  have hr3 : s3.mem.canRead (s3.sp + 8#64) 8 = true := by
    rw [m2.sp]; exact m2.frame.canRead (o := 8) (by omega)
  have st3 := m2.step (by decide) decode_e2
  rw [eval_ldr, execLdr_sp s3 _ _ (m2.frame.spAligned m2.sp) hr3] at st3
  obtain ⟨s4, hs4⟩ : ∃ x, x = (s3.writeReg64 (xreg 0) (s3.mem.read64 (s3.sp + 8#64))).advancePC :=
    ⟨_, rfl⟩
  rw [← hs4] at st3
  have m3 : Mid prog E F 3 s4 := hs4 ▸ m2.reg 0 (by decide) _
  have r4 : ∀ k, k < 31 → greg s4 k = if 0 = k then _ else greg s3 k :=
    fun k hk => hs4 ▸ greg_reg s3 0 k _ hk
  have mem4 : s4.mem = s3.mem := by rw [hs4]; rfl
  -- ldr x17, [sp]
  have hr4 : s4.mem.canRead (s4.sp + 0#64) 8 = true := by
    rw [m3.sp]; exact m3.frame.canRead (o := 0) (by omega)
  have st4 := m3.step (by decide) decode_e3
  rw [eval_ldr, execLdr_sp s4 _ _ (m3.frame.spAligned m3.sp) hr4] at st4
  obtain ⟨s5, hs5⟩ : ∃ x, x = (s4.writeReg64 (xreg 17) (s4.mem.read64 (s4.sp + 0#64))).advancePC :=
    ⟨_, rfl⟩
  rw [← hs5] at st4
  have m4 : Mid prog E F 4 s5 := hs5 ▸ m3.reg 17 (by decide) _
  have r5 : ∀ k, k < 31 → greg s5 k = if 17 = k then _ else greg s4 k :=
    fun k hk => hs5 ▸ greg_reg s4 17 k _ hk
  have mem5 : s5.mem = s4.mem := by rw [hs5]; rfl
  -- blr x17
  have st5 := m4.step (by decide) decode_e4
  rw [eval_blr] at st5
  refine ⟨_, Steps.step st0 (Steps.step st1 (Steps.step st2 (Steps.step st3 (Steps.step st4
    (Steps.one st5))))), m4.run, ?_, ?_, ?_, ?_, ?_, m4.code, m4.frame⟩
  · -- the pc is the handler's address from the frame
    show s5.readReg64 (xreg 17) = _
    rw [readReg64_xreg s5 (by decide), r5 17 (by decide)]
    simp only [↓reduceIte]
    rw [m3.sp, mem4, mem3, mem2, mem1, BitVec.add_zero]
    refine read64_congr fun i hi => cells_writeSized _ _ _ _ _ fun j hj heq => ?_
    have hf := hframe.fits
    have e1 : (F + BitVec.ofNat 64 i).toNat = F.toNat + i := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have e2 : (F + 16#64 + BitVec.ofNat 64 j).toNat = F.toNat + 16 + j := by
      rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
      simp only [Arm64.MemWidth.bytes] at hj
      omega
    rw [heq] at e1
    simp only [Arm64.MemWidth.bytes] at hj
    omega
  · show (s5.writeReg64 (xreg 30) (s5.pc + 4#64)).sp = F
    exact (sp_writeReg64 s5 (d := 30) (s5.pc + 4#64) (by decide)).trans m4.sp
  · show greg (s5.writeReg64 (xreg 30) (s5.pc + 4#64)) 30 = _
    rw [greg_writeReg64 s5 30 30 _ (by decide)]
    simp only [↓reduceIte]
    rw [m4.pc, pc_next4]
  · intro k hk h0 h17 h30
    show greg (s5.writeReg64 (xreg 30) (s5.pc + 4#64)) k = _
    rw [greg_writeReg64 s5 30 k _ hk, r5 k hk, r4 k hk, r3, r2 k hk, r1]
    simp only [Ne.symm h30, Ne.symm h17, Ne.symm h0, ↓reduceIte]
  · exact ⟨_, by show s5.mem = _; rw [mem5, mem4, mem3, mem2, mem1]⟩

/-- From the instruction after the call of the handler back into the
sandbox. If the handler returned an address other than 0 in `x0`, the
machine arrives at that address, with the address in `x24` and `x30`. `sp`
and memory are as they were, and of the other registers only `x17` has
changed. -/
theorem entry_return {prog : Program} {E F : BitVec 64} {r : State} (h : Mid prog E F 5 r)
    (ha : greg r 0 ≠ 0#64) :
    ∃ s', Steps prog r s' ∧ s'.status = .Running ∧ s'.pc = greg r 0 ∧ s'.sp = F ∧
      greg s' 24 = greg r 0 ∧ greg s' 30 = greg r 0 ∧
      (∀ k, k < 31 → k ≠ 17 → k ≠ 24 → k ≠ 30 → greg s' k = greg r k) ∧ s'.mem = r.mem := by
  -- ldr x17, [sp, #16]
  have hr0 : r.mem.canRead (r.sp + 16#64) 8 = true := by
    rw [h.sp]; exact h.frame.canRead (o := 16) (by omega)
  have st0 := h.step (by decide) decode_e5
  rw [eval_ldr, execLdr_sp r _ _ (h.frame.spAligned h.sp) hr0] at st0
  obtain ⟨r1, hr1⟩ : ∃ x, x = (r.writeReg64 (xreg 17) (r.mem.read64 (r.sp + 16#64))).advancePC :=
    ⟨_, rfl⟩
  rw [← hr1] at st0
  have m1 : Mid prog E F 6 r1 := hr1 ▸ h.reg 17 (by decide) _
  have g1 : ∀ k, k < 31 → greg r1 k = if 17 = k then _ else greg r k :=
    fun k hk => hr1 ▸ greg_reg r 17 k _ hk
  have mem1 : r1.mem = r.mem := by rw [hr1]; rfl
  -- msr nzcv, x17
  obtain ⟨p, e2⟩ := eval_msr prog r1
  have st1 := m1.step (by decide) decode_e6
  rw [e2] at st1
  obtain ⟨r2, hr2⟩ : ∃ x, x = (r1.setPState p).advancePC := ⟨_, rfl⟩
  rw [← hr2] at st1
  have m2 : Mid prog E F 7 r2 := hr2 ▸ m1.flags p
  have g2 : ∀ k, greg r2 k = greg r1 k := fun k => by rw [hr2]; rfl
  have mem2 : r2.mem = r1.mem := by rw [hr2]; rfl
  have x0 : greg r2 0 = greg r 0 := by
    rw [g2, g1 0 (by decide)]; simp only [show ¬ (17 = 0) by decide, ↓reduceIte]
  -- cbz x0: not taken
  have st2 := m2.step (by decide) decode_e7
  have hne : (r2.readReg64 (xreg 0) == 0#64) = false := by
    rw [readReg64_xreg r2 (by decide), x0]; simpa using ha
  rw [eval_cbz, hne] at st2
  simp only [Bool.false_eq_true, ↓reduceIte] at st2
  obtain ⟨r3, hr3⟩ : ∃ x, x = r2.advancePC := ⟨_, rfl⟩
  rw [← hr3] at st2
  have m3 : Mid prog E F 8 r3 := by
    subst hr3
    exact ⟨m2.run, by show r2.pc + 4#64 = _; rw [m2.pc, pc_next4], m2.sp, m2.code, m2.frame⟩
  have g3 : ∀ k, greg r3 k = greg r2 k := fun k => by rw [hr3]; rfl
  have mem3 : r3.mem = r2.mem := by rw [hr3]; rfl
  -- mov x24, x0
  have st3 := m3.step (by decide) decode_e8
  rw [eval_mov] at st3
  obtain ⟨r4, hr4⟩ : ∃ x, x = (r3.writeReg64 (xreg 24) (r3.readReg64 (xreg 0))).advancePC :=
    ⟨_, rfl⟩
  rw [← hr4] at st3
  have m4 : Mid prog E F 9 r4 := hr4 ▸ m3.reg 24 (by decide) _
  have g4 : ∀ k, k < 31 → greg r4 k = if 24 = k then _ else greg r3 k :=
    fun k hk => hr4 ▸ greg_reg r3 24 k _ hk
  have mem4 : r4.mem = r3.mem := by rw [hr4]; rfl
  -- mov x30, x0
  have st4 := m4.step (by decide) decode_e9
  rw [eval_mov] at st4
  obtain ⟨r5, hr5⟩ : ∃ x, x = (r4.writeReg64 (xreg 30) (r4.readReg64 (xreg 0))).advancePC :=
    ⟨_, rfl⟩
  rw [← hr5] at st4
  have m5 : Mid prog E F 10 r5 := hr5 ▸ m4.reg 30 (by decide) _
  have g5 : ∀ k, k < 31 → greg r5 k = if 30 = k then _ else greg r4 k :=
    fun k hk => hr5 ▸ greg_reg r4 30 k _ hk
  have mem5 : r5.mem = r4.mem := by rw [hr5]; rfl
  -- br x24
  have st5 := m5.step (by decide) decode_e10
  rw [eval_br] at st5
  -- what x0 holds along the way
  have x0_3 : r3.readReg64 (xreg 0) = greg r 0 := by
    rw [readReg64_xreg r3 (by decide), g3, x0]
  have x0_4 : r4.readReg64 (xreg 0) = greg r 0 := by
    rw [readReg64_xreg r4 (by decide), g4 0 (by decide)]
    simp only [show ¬ (24 = 0) by decide, ↓reduceIte]
    rw [g3, x0]
  have x24 : greg r5 24 = greg r 0 := by
    rw [g5 24 (by decide)]
    simp only [show ¬ (30 = 24) by decide, ↓reduceIte]
    rw [g4 24 (by decide)]
    simp only [↓reduceIte]
    exact x0_3
  refine ⟨_, Steps.step st0 (Steps.step st1 (Steps.step st2 (Steps.step st3 (Steps.step st4
    (Steps.one st5))))), m5.run, ?_, m5.sp, x24, ?_, ?_, ?_⟩
  · show r5.readReg64 (xreg 24) = _
    rw [readReg64_xreg r5 (by decide), x24]
  · show greg r5 30 = _
    rw [g5 30 (by decide)]
    simp only [↓reduceIte]
    exact x0_4
  · intro k hk h17 h24 h30
    show greg r5 k = _
    rw [g5 k hk, g4 k hk, g3, g2, g1 k hk]
    simp only [Ne.symm h30, Ne.symm h24, Ne.symm h17, ↓reduceIte]
  · show r5.mem = _
    rw [mem5, mem4, mem3, mem2, mem1]

/-! ## An entry into the nucleus and back -/

/-- What the handler has to do between the call and its return, for the
entry code and the invariant. `c` is the machine at the call, `r` at the
return.

* It returns to the caller, with `sp` where it was, and with the four
  registers `x25` to `x28` as they were. The calling convention of the host
  makes every function do that.
* The entry code and the frame are still in place.
* `x0` holds an address of the code cache.
* Memory still has the layout's permissions, and the code cache holds only
  what may be there. -/
structure Returned (prog progS : Program) (L : Layout) (E F : BitVec 64) (c r : State) :
    Prop where
  run : r.status = .Running
  pc : r.pc = greg c LR
  sp : r.sp = c.sp
  rs : greg r RS = greg c RS
  ra : greg r RA = greg c RA
  rc : greg r RC = greg c RC
  rb : greg r RB = greg c RB
  code : CodeAt prog E r.mem
  frame : FrameAt F r.mem
  target : validPc L (greg r 0).toNat
  mem : MemOk L r.mem
  codeOk : CodeOk progS L r.mem

/-- Sandboxed code jumps to the entry slot in a state that satisfies the
invariant, with `sp` at the frame. Then the machine runs the entry code up
to the call of the handler (`c`), and if the handler does what `Returned`
says, the machine runs on into the code cache and arrives in a state that
satisfies the invariant again, with `sp` still at the frame.

`progS` is the program of the sandbox theorem, in which the entry slot is
an entry point of the nucleus. `prog` is the program of the real machine,
in which the entry slot and the entry code are instructions like any other.
So this is `HooksKeep` of the sandbox theorem, proven of the machine code,
with the handler's part as the assumption `Returned`. -/
theorem entry_inv {prog progS : Program} {L : Layout} (hL : Fits L) {S E F : BitVec 64}
    {s : State} (hinv : Inv progS L s) (hrun : s.status = .Running) (hpc : s.pc = S)
    (hE : S + slotOffset = E) (hslot : SlotAt prog S s.mem) (hsp : s.sp = F)
    (hcode : CodeAt prog E s.mem) (hframe : FrameAt F s.mem) :
    ∃ c, Steps prog s c ∧ c.status = .Running ∧ c.pc = s.mem.read64 F ∧ c.sp = F ∧
      (∃ v, c.mem = s.mem.writeSized .X64 (F + 16#64) v) ∧
      CodeAt prog E c.mem ∧ FrameAt F c.mem ∧
      ∀ r, Returned prog progS L E F c r →
        ∃ s', Steps prog r s' ∧ s'.status = .Running ∧ s'.sp = F ∧ Inv progS L s' := by
  obtain ⟨c, hsteps, hcrun, hcpc, hcsp, hclr, hcregs, hcmem, hccode, hcframe⟩ :=
    entry_call hrun hpc hE hslot hsp hcode hframe
  refine ⟨c, hsteps, hcrun, hcpc, hcsp, hcmem, hccode, hcframe, fun r hr => ?_⟩
  have mid : Mid prog E F 5 r :=
    ⟨hr.run, by rw [hr.pc]; exact hclr, hr.sp.trans hcsp, hr.code, hr.frame⟩
  have hne : greg r 0 ≠ 0#64 := by
    intro h0
    have := hr.target.1
    rw [h0] at this
    have := hL.codePos
    simp at *
    omega
  obtain ⟨s', hst, hrun', hpc', hsp', h24, h30, hregs, hmem⟩ := entry_return mid hne
  refine ⟨s', hst, hrun', hsp', ?_⟩
  -- The registers the handler keeps are as they were when the sandbox left.
  have keep : ∀ k, k < 31 → k ≠ 0 → k ≠ 17 → k ≠ 24 → k ≠ 30 → greg r k = greg c k →
      greg s' k = greg s k := by
    intro k hk h0 h17 h24 h30 hrk
    rw [hregs k hk h17 h24 h30, hrk, hcregs k hk h0 h17 h30]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, hmem ▸ hr.mem, hmem ▸ hr.codeOk⟩
  · rw [keep RB (by decide) (by decide) (by decide) (by decide) (by decide) hr.rb]; exact hinv.rb
  · rw [keep RC (by decide) (by decide) (by decide) (by decide) (by decide) hr.rc]; exact hinv.rc
  · rw [keep RA (by decide) (by decide) (by decide) (by decide) (by decide) hr.ra]; exact hinv.ra
  · rw [keep RS (by decide) (by decide) (by decide) (by decide) (by decide) hr.rs]; exact hinv.rs
  · show validPc L (greg s' 24).toNat
    rw [h24]; exact hr.target
  · show validPc L (greg s' 30).toNat
    rw [h30]; exact hr.target
  · rw [hpc']; exact hr.target

end SfiArm64
