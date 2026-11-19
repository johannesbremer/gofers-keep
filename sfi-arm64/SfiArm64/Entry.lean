/-
  The nucleus's entry code on the engine's machine.

  Sandboxed code leaves through the entry slot, a single `b` to the entry
  code (`EntryCode.lean`). This file runs those instructions on the engine's
  semantics and proves what they do to the registers the sandbox relies on.

  * `entry_call`: from the entry slot the machine reaches the call of the
    handler. Until then nothing has changed but `x17`, `x30`, the flags'
    slot on the stack, and the pc.
  * `entry_return`: from the instruction after the call, with an address
    `a` other than 0 in `x0`, the machine reaches `a` with `a` in `x24` and
    `x30`. Nothing else has changed but `x17` and the flags.
  * `entry_inv`: so an entry into the nucleus and back keeps the invariant,
    if the handler does its part.
  * `start_run`: the start code puts its five arguments into the registers
    the sandbox relies on and jumps to the first.

  What the handler does between call and return is not machine code here:
  it is Rust, proven separately (`refinement/CheckerProof/Gate.lean`).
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

/-- Steps, each taken from a state whose pc satisfies `P`. The last state
need not satisfy it. -/
inductive StepsAt (prog : Program) (P : BitVec 64 → Prop) : State → State → Prop where
  | refl (s : State) : StepsAt prog P s s
  | step {s1 s2 s3 : State} (hp : P s1.pc) (h1 : Step prog s1 s2) (h2 : StepsAt prog P s2 s3) :
      StepsAt prog P s1 s3

theorem StepsAt.steps {prog : Program} {P : BitVec 64 → Prop} {s u : State}
    (h : StepsAt prog P s u) : Steps prog s u := by
  induction h with
  | refl s => exact .refl s
  | step _ h1 _ ih => exact .step h1 ih

theorem StepsAt.trans {prog : Program} {P : BitVec 64 → Prop} {s1 s2 s3 : State}
    (h12 : StepsAt prog P s1 s2) (h23 : StepsAt prog P s2 s3) : StepsAt prog P s1 s3 := by
  induction h12 with
  | refl s => exact h23
  | step hp h1 _ ih => exact .step hp h1 (ih h23)

theorem StepsAt.one {prog : Program} {P : BitVec 64 → Prop} {s1 s2 : State} (hp : P s1.pc)
    (h : Step prog s1 s2) : StepsAt prog P s1 s2 :=
  .step hp h (.refl s2)

theorem StepsAt.mono {prog : Program} {P Q : BitVec 64 → Prop} {s u : State}
    (hpq : ∀ a, P a → Q a) (h : StepsAt prog P s u) : StepsAt prog Q s u := by
  induction h with
  | refl s => exact .refl s
  | step hp h1 _ ih => exact .step (hpq _ hp) h1 ih

/-- `a` is the address of one of the `n` bytes at `E`. -/
def Within (E : BitVec 64) (n : Nat) (a : BitVec 64) : Prop :=
  ∃ i, i < n ∧ a = E + BitVec.ofNat 64 i

/-- A piece of a block lies within the block. -/
theorem Within.shift {E : BitVec 64} {x n N : Nat} {a : BitVec 64} (h : Within (E + BitVec.ofNat 64 x) n a)
    (hn : x + n ≤ N) : Within E N a := by
  obtain ⟨i, hi, rfl⟩ := h
  exact ⟨x + i, by omega, by rw [BitVec.add_assoc, ← BitVec.ofNat_add]⟩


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

/-! ## Code in memory -/

/-- The words `ws` lie at `A`: they are in memory, executable, and no
address of them is a hooked entry point. -/
structure Code (prog : Program) (ws : List (BitVec 32)) (A : BitVec 64) (m : Memory) : Prop where
  aligned : A.toNat % 4 = 0
  fits : A.toNat + 4 * ws.length ≤ 2 ^ 64
  word : ∀ k (hk : k < ws.length), m.read32 (A + BitVec.ofNat 64 (4 * k)) = ws[k]
  exec : ∀ i, i < 4 * ws.length → (m.perm (A + BitVec.ofNat 64 i)).x = true
  nohook : ∀ k, k < ws.length → prog.externAt? (A + BitVec.ofNat 64 (4 * k)) = none

/-- The engine fetches instruction `k` of the code. -/
theorem Code.fetch {prog : Program} {ws : List (BitVec 32)} {A : BitVec 64} {m : Memory}
    (h : Code prog ws A m) {k : Nat} (hk : k < ws.length) :
    prog.fetchMem m (A + BitVec.ofNat 64 (4 * k)) = Arm64.decode ws[k] := by
  have hal := h.aligned
  have hfit := h.fits
  have hn : (A + BitVec.ofNat 64 (4 * k)).toNat = A.toNat + 4 * k := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hexec : m.canExec (A + BitVec.ofNat 64 (4 * k)) 4 = true := by
    refine (allPerm_iff m _ _ 4).mpr fun i hi => ?_
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact h.exec (4 * k + i) (by omega)
  have hmod : (A.toNat + 4 * k) % 4 = 0 := by omega
  simp only [Program.fetchMem, h.nohook k hk, Option.isSome_none, Bool.false_eq_true, ↓reduceIte,
    hn, hmod, ne_eq, not_true_eq_false, hexec, Bool.not_true, h.word k hk]

/-- The code is still there in a memory that has the same bytes, with their
permissions, at its addresses. -/
theorem Code.congr {prog : Program} {ws : List (BitVec 32)} {A : BitVec 64} {m m' : Memory}
    (h : Code prog ws A m)
    (hcells : ∀ i, i < 4 * ws.length →
      m'.cells (A + BitVec.ofNat 64 i) = m.cells (A + BitVec.ofNat 64 i)) :
    Code prog ws A m' := by
  refine ⟨h.aligned, h.fits, fun k hk => ?_,
    fun i hi => by rw [perm_of_cells (hcells i hi)]; exact h.exec i hi, h.nohook⟩
  rw [← h.word k hk]
  refine read32_congr fun i hi => ?_
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact hcells (4 * k + i) (by omega)

/-- A store that the machine lets through keeps the code. -/
theorem Code.store {prog : Program} {ws : List (BitVec 32)} {A : BitVec 64} {m : Memory}
    (h : Code prog ws A m) {ea : BitVec 64} (v : BitVec 64) (hw : m.canWrite ea 8 = true) :
    Code prog ws A (m.writeSized .X64 ea v) :=
  h.congr fun i hi =>
    store_cells (sz := .X64) v hw (Or.inr (h.exec i hi))

/-! ## The entry code and the stack in memory -/

/-- The proofs below read the handler's address 96 bytes from the start of
the entry code. The test that compares `EntryCode.lean` with the binary
checks `handlerOffset`. -/
theorem handlerOffset_eq : handlerOffset = 96 := rfl

/-- The entry code lies at `E`, and `handlerOffset` bytes further the address
`Hd` of the handler, on memory that can be read and executed but not
written. -/
structure CodeAt (prog : Program) (E Hd : BitVec 64) (m : Memory) : Prop where
  code : Code prog entryCode E m
  fits : E.toNat + 104 ≤ 2 ^ 64
  litPerm : ∀ i, i < 8 → m.perm (E + BitVec.ofNat 64 (96 + i)) = some Perm.rx
  litNoLazy : ∀ i, i < 8 → m.isLazyFree (E + BitVec.ofNat 64 (96 + i)) = false
  handler : m.read64 (E + 96#64) = Hd

/-- The 16 bytes at `F`, where `sp` points while sandboxed code runs:
readable and writable memory at an address that is a multiple of 16, as the
machine wants `sp` to be. -/
structure FrameAt (F : BitVec 64) (m : Memory) : Prop where
  aligned : F.toNat % 16 = 0
  fits : F.toNat + 16 ≤ 2 ^ 64
  rw : ∀ i, i < 16 → m.perm (F + BitVec.ofNat 64 i) = some Perm.rw
  noLazy : ∀ i, i < 16 → m.isLazyFree (F + BitVec.ofNat 64 i) = false

theorem FrameAt.canRead {F : BitVec 64} {m : Memory} (h : FrameAt F m) :
    m.canRead (F + 0#64) 8 = true := by
  simp only [Memory.canRead, Bool.and_eq_true]
  refine ⟨(allPerm_iff m _ _ 8).mpr fun i hi => ?_, (allNoLazyFree_iff m _ 8).mpr fun i hi => ?_⟩
  · rw [BitVec.add_zero, h.rw i (by omega)]; rfl
  · rw [BitVec.add_zero]; exact h.noLazy i (by omega)

theorem FrameAt.canWrite {F : BitVec 64} {m : Memory} (h : FrameAt F m) :
    m.canWrite (F + 0#64) 8 = true := by
  refine (allPerm_iff m _ _ 8).mpr fun i hi => ?_
  rw [BitVec.add_zero, h.rw i (by omega)]; rfl

/-- The machine accepts `F` as a stack pointer. -/
theorem FrameAt.spAligned {F : BitVec 64} {m : Memory} (h : FrameAt F m) {s : State}
    (hs : s.sp = F) : s.spAligned = true := by
  have := h.aligned
  simp only [State.spAligned, hs, beq_iff_eq]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_and, BitVec.toNat_ofNat]
  rw [show (0b1111 % 2 ^ 64 : Nat) = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  omega

/-- The same bytes and permissions: the same stack. -/
theorem FrameAt.congr {F : BitVec 64} {m m' : Memory} (h : FrameAt F m)
    (hcells : ∀ i, i < 16 → m'.cells (F + BitVec.ofNat 64 i) = m.cells (F + BitVec.ofNat 64 i)) :
    FrameAt F m' := by
  refine ⟨h.aligned, h.fits, fun i hi => by rw [perm_of_cells (hcells i hi)]; exact h.rw i hi,
    fun i hi => ?_⟩
  have := h.noLazy i hi
  unfold Memory.isLazyFree at *
  rwa [hcells i hi]

/-- A store keeps the stack. -/
theorem FrameAt.store {F : BitVec 64} {m : Memory} (h : FrameAt F m) (ea v : BitVec 64) :
    FrameAt F (m.writeSized .X64 ea v) :=
  ⟨h.aligned, h.fits, fun i hi => by rw [perm_writeSized]; exact h.rw i hi,
    fun i hi => isLazyFree_write64 m _ ea v (h.noLazy i hi)⟩

/-- The same bytes and permissions: the same entry code. -/
theorem CodeAt.congr {prog : Program} {E Hd : BitVec 64} {m m' : Memory} (h : CodeAt prog E Hd m)
    (hcells : ∀ i, i < 104 → m'.cells (E + BitVec.ofNat 64 i) = m.cells (E + BitVec.ofNat 64 i)) :
    CodeAt prog E Hd m' := by
  refine ⟨h.code.congr fun i hi => hcells i (by simp [entryCode] at hi; omega), h.fits,
    fun i hi => by rw [perm_of_cells (hcells (96 + i) (by omega))]; exact h.litPerm i hi,
    fun i hi => ?_, ?_⟩
  · have := h.litNoLazy i hi
    unfold Memory.isLazyFree at *
    rwa [hcells (96 + i) (by omega)]
  · rw [← h.handler]
    refine read64_congr fun i hi => ?_
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact hcells (96 + i) (by omega)

/-- A store that the machine lets through keeps the entry code and the
handler's address: both are on memory that cannot be written. -/
theorem CodeAt.store {prog : Program} {E Hd : BitVec 64} {m : Memory} (h : CodeAt prog E Hd m)
    {ea : BitVec 64} (v : BitVec 64) (hw : m.canWrite ea 8 = true) :
    CodeAt prog E Hd (m.writeSized .X64 ea v) := by
  refine ⟨h.code.store v hw, h.fits, fun i hi => by rw [perm_writeSized]; exact h.litPerm i hi,
    fun i hi => isLazyFree_write64 m _ ea v (h.litNoLazy i hi), ?_⟩
  rw [← h.handler]
  refine read64_congr fun i hi => store_cells (sz := .X64) v hw (Or.inr ?_)
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, h.litPerm i hi]; rfl

/-- The handler's address can be read. -/
theorem CodeAt.canRead {prog : Program} {E Hd : BitVec 64} {m : Memory} (h : CodeAt prog E Hd m) :
    m.canRead (E + 96#64) 8 = true := by
  simp only [Memory.canRead, Bool.and_eq_true]
  refine ⟨(allPerm_iff m _ _ 8).mpr fun i hi => ?_, (allNoLazyFree_iff m _ 8).mpr fun i hi => ?_⟩
  · rw [BitVec.add_assoc, ← BitVec.ofNat_add, h.litPerm i hi]; rfl
  · rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact h.litNoLazy i hi

/-! ## The instructions -/

theorem decode_slot : Arm64.decode slotWord = some (.b slotOffset) := by decide

theorem decode_e0 : Arm64.decode entryCode[0] = some (.sysReg true 0x5a10#15 (xreg 17)) := by
  decide
theorem decode_e1 :
    Arm64.decode entryCode[1] = some (.str .X64 (xreg 17) (.Offset .sp 0#64)) := by decide
theorem decode_e2 :
    Arm64.decode entryCode[2] = some (.ldrLit .W64 false (xreg 17) 88#64) := by decide
theorem decode_e3 : Arm64.decode entryCode[3] = some (.blr (xreg 17)) := by decide
theorem decode_e4 :
    Arm64.decode entryCode[4] = some (.ldr .W64 .X64 false (xreg 17) (.Offset .sp 0#64)) := by
  decide
theorem decode_e5 : Arm64.decode entryCode[5] = some (.sysReg false 0x5a10#15 (xreg 17)) := by
  decide
theorem decode_e6 : Arm64.decode entryCode[6] = some (.cbz .W64 false (xreg 0) 16#64) := by
  decide
theorem decode_e7 :
    Arm64.decode entryCode[7] = some (.logicalShift .W64 .ORR (xreg 24) .xzr (xreg 0) .LSL 0) := by
  decide
theorem decode_e8 :
    Arm64.decode entryCode[8] = some (.logicalShift .W64 .ORR (xreg 30) .xzr (xreg 0) .LSL 0) := by
  decide
theorem decode_e9 : Arm64.decode entryCode[9] = some (.br (xreg 24)) := by decide

theorem decode_s0 :
    Arm64.decode startCode[0] = some (.addSubImm .W64 .SUB .sp .sp 0x010#12 false) := by decide
theorem decode_s1 :
    Arm64.decode startCode[1] = some (.logicalShift .W64 .ORR (xreg 24) .xzr (xreg 0) .LSL 0) := by
  decide
theorem decode_s2 :
    Arm64.decode startCode[2] = some (.logicalShift .W64 .ORR (xreg 25) .xzr (xreg 1) .LSL 0) := by
  decide
theorem decode_s3 :
    Arm64.decode startCode[3] = some (.logicalShift .W64 .ORR (xreg 26) .xzr (xreg 2) .LSL 0) := by
  decide
theorem decode_s4 :
    Arm64.decode startCode[4] = some (.logicalShift .W64 .ORR (xreg 27) .xzr (xreg 3) .LSL 0) := by
  decide
theorem decode_s5 :
    Arm64.decode startCode[5] = some (.logicalShift .W64 .ORR (xreg 28) .xzr (xreg 4) .LSL 0) := by
  decide
theorem decode_s6 :
    Arm64.decode startCode[6] = some (.logicalShift .W64 .ORR (xreg 30) .xzr (xreg 0) .LSL 0) := by
  decide
theorem decode_s7 : Arm64.decode startCode[7] = some (.br (xreg 24)) := by decide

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

/-- A load of a word near the code from memory that can be read. -/
theorem execLdrLit_ok (s : State) (d : Nat) (off : BitVec 64)
    (hr : s.mem.canRead (s.pc + off) 8 = true) :
    Arm64.execLdrLit .W64 .X64 false (xreg d) off s =
      (s.writeReg64 (xreg d) (s.mem.read64 (s.pc + off))).advancePC := by
  simp [Arm64.execLdrLit, Arm64.MemWidth.bytes, State.writeReg, Memory.readSized, hr]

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
theorem eval_ldrLit (prog : Program) (s : State) (d : Nat) (off : BitVec 64) :
    prog.evalInst (.ldrLit .W64 false (xreg d) off) s =
      Arm64.execLdrLit .W64 .X64 false (xreg d) off s := rfl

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
/-- `mov xd, xn` -/
theorem eval_mov (prog : Program) (s : State) (d n : Nat) (hn : n < 31) :
    prog.evalInst (.logicalShift .W64 .ORR (xreg d) .xzr (xreg n) .LSL 0) s =
      (s.writeReg64 (xreg d) (greg s n)).advancePC := by
  rw [← readReg64_xreg s hn]
  simp [Program.evalInst, Arm64.execInstWithSvc, Arm64.execLogicalShift, State.writeReg,
    State.readReg, State.readReg64, evalLogical_orr_zero, shiftVal_lsl_zero]

set_option maxRecDepth 8192 in
theorem eval_br (prog : Program) (s : State) :
    prog.evalInst (.br (xreg 24)) s = s.setPC (s.readReg64 (xreg 24)) := rfl

/-- Subtracting 64-bit values is adding the complement with carry. -/
theorem evalAddSub_sub (x y : BitVec 64) : Arm64.evalAddSub .W64 .SUB x y none = (x - y, none) := by
  have : (Arm64.AddWithCarry64 x (~~~y) true).1 = x - y := by
    apply BitVec.eq_of_toNat_eq
    have hx := x.isLt
    have hy := y.isLt
    simp only [Arm64.AddWithCarry64, ↓reduceIte, BitVec.truncate_eq_setWidth,
      BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_not,
      BitVec.toNat_sub]
    omega
  simp only [Arm64.evalAddSub, ↓reduceIte, Bool.false_eq_true]
  rw [← this]

set_option maxRecDepth 8192 in
/-- `sub sp, sp, #16` -/
theorem eval_subsp (prog : Program) (s : State) :
    prog.evalInst (.addSubImm .W64 .SUB .sp .sp 0x010#12 false) s =
      (s.writeReg64 .sp (s.sp - 16#64)).advancePC := by
  simp [Program.evalInst, Arm64.execInstWithSvc, Arm64.execAddSubImm, State.writeReg,
    State.readReg, State.readReg64, evalAddSub_sub]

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
16 bytes of stack. -/
structure Mid (prog : Program) (E Hd F : BitVec 64) (k : Nat) (s : State) : Prop where
  run : s.status = .Running
  pc : s.pc = E + BitVec.ofNat 64 (4 * k)
  sp : s.sp = F
  code : CodeAt prog E Hd s.mem
  frame : FrameAt F s.mem

/-- The engine executes instruction `k`. -/
theorem Mid.step {prog : Program} {E Hd F : BitVec 64} {k : Nat} {s : State}
    (h : Mid prog E Hd F k s) (hk : k < entryCode.length) {i : Arm64.Instr}
    (hd : Arm64.decode entryCode[k] = some i) : Step prog s (prog.evalInst i s) :=
  Step.exec h.run (by rw [h.pc, h.code.code.fetch hk, hd])

/-- The pc is in the entry code. -/
theorem Mid.on {prog : Program} {E Hd F : BitVec 64} {k : Nat} {s : State}
    (h : Mid prog E Hd F k s) (hk : k < 10) : Within E 40 s.pc :=
  ⟨4 * k, by omega, h.pc⟩

theorem pc_next4 (E : BitVec 64) (k : Nat) :
    E + BitVec.ofNat 64 (4 * k) + 4#64 = E + BitVec.ofNat 64 (4 * (k + 1)) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.mul_succ]

/-- After an instruction that writes one register and goes on. -/
theorem Mid.reg {prog : Program} {E Hd F : BitVec 64} {k : Nat} {s : State}
    (h : Mid prog E Hd F k s) (d : Nat) (hd : d ≠ SP) (v : BitVec 64) :
    Mid prog E Hd F (k + 1) (s.writeReg64 (xreg d) v).advancePC :=
  ⟨h.run, by show s.pc + 4#64 = _; rw [h.pc, pc_next4], (sp_writeReg64 s v hd).trans h.sp,
    h.code, h.frame⟩

/-- After an instruction that writes the flags and goes on. -/
theorem Mid.flags {prog : Program} {E Hd F : BitVec 64} {k : Nat} {s : State}
    (h : Mid prog E Hd F k s) (p : Arm64.PState) :
    Mid prog E Hd F (k + 1) (s.setPState p).advancePC :=
  ⟨h.run, by show s.pc + 4#64 = _; rw [h.pc, pc_next4], h.sp, h.code, h.frame⟩

theorem greg_reg (s : State) (d k : Nat) (v : BitVec 64) (hk : k < 31) :
    greg (s.writeReg64 (xreg d) v).advancePC k = if d = k then v else greg s k :=
  greg_writeReg64 s d k v hk

/-- From the entry slot to the call of the handler. The machine arrives at
the handler's address, with the return address in `x30`. `sp` is where it
was. Of the registers, only `x17` and `x30` have changed, and of memory
only the eight bytes at `sp`. The entry code and the stack are still in
place. -/
theorem entry_call {prog : Program} {S E Hd F : BitVec 64} {s : State}
    (hrun : s.status = .Running) (hpc : s.pc = S) (hE : S + slotOffset = E)
    (hslot : SlotAt prog S s.mem) (hsp : s.sp = F) (hcode : CodeAt prog E Hd s.mem)
    (hframe : FrameAt F s.mem) :
    ∃ s1 c, Step prog s s1 ∧ StepsAt prog (Within E 40) s1 c ∧
      c.status = .Running ∧ c.pc = Hd ∧ c.sp = F ∧
      greg c 30 = E + 16#64 ∧
      (∀ k, k < 31 → k ≠ 17 → k ≠ 30 → greg c k = greg s k) ∧
      (∃ v, c.mem = s.mem.writeSized .X64 (F + 0#64) v) ∧
      CodeAt prog E Hd c.mem ∧ FrameAt F c.mem := by
  -- the slot: b
  have st0 : Step prog s (prog.evalInst (.b slotOffset) s) :=
    Step.exec hrun (by rw [hpc, hslot.fetch])
  rw [eval_slot, hpc, hE] at st0
  obtain ⟨s1, hs1⟩ : ∃ x, x = s.setPC E := ⟨_, rfl⟩
  rw [← hs1] at st0
  have m0 : Mid prog E Hd F 0 s1 := by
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
  have m1 : Mid prog E Hd F 1 s2 := hs2 ▸ m0.reg 17 (by decide) v1
  have r2 : ∀ k, k < 31 → greg s2 k = if 17 = k then v1 else greg s1 k :=
    fun k hk => hs2 ▸ greg_reg s1 17 k v1 hk
  have mem2 : s2.mem = s1.mem := by rw [hs2]; rfl
  -- str x17, [sp]
  have hw2 : s2.mem.canWrite (s2.sp + 0#64) 8 = true := by
    rw [m1.sp]; exact m1.frame.canWrite
  have st2 := m1.step (by decide) decode_e1
  rw [eval_str, execStr_sp s2 _ _ (m1.frame.spAligned m1.sp) hw2] at st2
  obtain ⟨s3, hs3⟩ : ∃ x, x = (s2.setMem (s2.mem.writeSized .X64 (s2.sp + 0#64)
      (s2.readReg64 (xreg 17)))).advancePC := ⟨_, rfl⟩
  rw [← hs3] at st2
  have m2 : Mid prog E Hd F 2 s3 := by
    subst hs3
    exact ⟨m1.run, by show s2.pc + 4#64 = _; rw [m1.pc, pc_next4], m1.sp, m1.code.store _ hw2,
      m1.frame.store _ _⟩
  have r3 : ∀ k, greg s3 k = greg s2 k := fun k => by rw [hs3]; rfl
  have mem3 : s3.mem = s2.mem.writeSized .X64 (F + 0#64) (s2.readReg64 (xreg 17)) := by
    rw [hs3, ← m1.sp]; rfl
  -- ldr x17, handler
  have hlit : s3.pc + 88#64 = E + 96#64 := by
    rw [m2.pc, BitVec.add_assoc]; rfl
  have hr3 : s3.mem.canRead (s3.pc + 88#64) 8 = true := by rw [hlit]; exact m2.code.canRead
  have st3 := m2.step (by decide) decode_e2
  rw [eval_ldrLit, execLdrLit_ok s3 _ _ hr3, hlit, m2.code.handler] at st3
  obtain ⟨s4, hs4⟩ : ∃ x, x = (s3.writeReg64 (xreg 17) Hd).advancePC := ⟨_, rfl⟩
  rw [← hs4] at st3
  have m3 : Mid prog E Hd F 3 s4 := hs4 ▸ m2.reg 17 (by decide) _
  have r4 : ∀ k, k < 31 → greg s4 k = if 17 = k then Hd else greg s3 k :=
    fun k hk => hs4 ▸ greg_reg s3 17 k _ hk
  have mem4 : s4.mem = s3.mem := by rw [hs4]; rfl
  -- blr x17
  have st4 := m3.step (by decide) decode_e3
  rw [eval_blr] at st4
  refine ⟨_, _, st0, StepsAt.step (m0.on (by decide)) st1 (StepsAt.step (m1.on (by decide)) st2
    (StepsAt.step (m2.on (by decide)) st3 (StepsAt.one (m3.on (by decide)) st4))),
    m3.run, ?_, ?_, ?_, ?_, ?_, m3.code, m3.frame⟩
  · show s4.readReg64 (xreg 17) = _
    rw [readReg64_xreg s4 (by decide), r4 17 (by decide)]
    simp only [↓reduceIte]
  · show (s4.writeReg64 (xreg 30) (s4.pc + 4#64)).sp = F
    exact (sp_writeReg64 s4 (d := 30) (s4.pc + 4#64) (by decide)).trans m3.sp
  · show greg (s4.writeReg64 (xreg 30) (s4.pc + 4#64)) 30 = _
    rw [greg_writeReg64 s4 30 30 _ (by decide)]
    simp only [↓reduceIte]
    rw [m3.pc, pc_next4]
  · intro k hk h17 h30
    show greg (s4.writeReg64 (xreg 30) (s4.pc + 4#64)) k = _
    rw [greg_writeReg64 s4 30 k _ hk, r4 k hk, r3, r2 k hk, r1]
    simp only [Ne.symm h30, Ne.symm h17, ↓reduceIte]
  · exact ⟨_, by show s4.mem = _; rw [mem4, mem3, mem2, mem1]⟩

/-- From the instruction after the call of the handler back into the
sandbox. If the handler returned an address other than 0 in `x0`, the
machine arrives at that address, with the address in `x24` and `x30`. `sp`
and memory are as they were, and of the other registers only `x17` has
changed. -/
theorem entry_return {prog : Program} {E Hd F : BitVec 64} {r : State}
    (h : Mid prog E Hd F 4 r) (ha : greg r 0 ≠ 0#64) :
    ∃ s', StepsAt prog (Within E 40) r s' ∧ s'.status = .Running ∧ s'.pc = greg r 0 ∧ s'.sp = F ∧
      greg s' 24 = greg r 0 ∧ greg s' 30 = greg r 0 ∧
      (∀ k, k < 31 → k ≠ 17 → k ≠ 24 → k ≠ 30 → greg s' k = greg r k) ∧ s'.mem = r.mem := by
  -- ldr x17, [sp]
  have hr0 : r.mem.canRead (r.sp + 0#64) 8 = true := by rw [h.sp]; exact h.frame.canRead
  have st0 := h.step (by decide) decode_e4
  rw [eval_ldr, execLdr_sp r _ _ (h.frame.spAligned h.sp) hr0] at st0
  obtain ⟨r1, hr1⟩ : ∃ x, x = (r.writeReg64 (xreg 17) (r.mem.read64 (r.sp + 0#64))).advancePC :=
    ⟨_, rfl⟩
  rw [← hr1] at st0
  have m1 : Mid prog E Hd F 5 r1 := hr1 ▸ h.reg 17 (by decide) _
  have g1 : ∀ k, k < 31 → greg r1 k = if 17 = k then _ else greg r k :=
    fun k hk => hr1 ▸ greg_reg r 17 k _ hk
  have mem1 : r1.mem = r.mem := by rw [hr1]; rfl
  -- msr nzcv, x17
  obtain ⟨p, e2⟩ := eval_msr prog r1
  have st1 := m1.step (by decide) decode_e5
  rw [e2] at st1
  obtain ⟨r2, hr2⟩ : ∃ x, x = (r1.setPState p).advancePC := ⟨_, rfl⟩
  rw [← hr2] at st1
  have m2 : Mid prog E Hd F 6 r2 := hr2 ▸ m1.flags p
  have g2 : ∀ k, greg r2 k = greg r1 k := fun k => by rw [hr2]; rfl
  have mem2 : r2.mem = r1.mem := by rw [hr2]; rfl
  have x0 : greg r2 0 = greg r 0 := by
    rw [g2, g1 0 (by decide)]; simp only [show ¬ (17 = 0) by decide, ↓reduceIte]
  -- cbz x0: not taken
  have st2 := m2.step (by decide) decode_e6
  have hne : (r2.readReg64 (xreg 0) == 0#64) = false := by
    rw [readReg64_xreg r2 (by decide), x0]; simpa using ha
  rw [eval_cbz, hne] at st2
  simp only [Bool.false_eq_true, ↓reduceIte] at st2
  obtain ⟨r3, hr3⟩ : ∃ x, x = r2.advancePC := ⟨_, rfl⟩
  rw [← hr3] at st2
  have m3 : Mid prog E Hd F 7 r3 := by
    subst hr3
    exact ⟨m2.run, by show r2.pc + 4#64 = _; rw [m2.pc, pc_next4], m2.sp, m2.code, m2.frame⟩
  have g3 : ∀ k, greg r3 k = greg r2 k := fun k => by rw [hr3]; rfl
  have mem3 : r3.mem = r2.mem := by rw [hr3]; rfl
  -- mov x24, x0
  have st3 := m3.step (by decide) decode_e7
  rw [eval_mov prog r3 24 0 (by decide)] at st3
  obtain ⟨r4, hr4⟩ : ∃ x, x = (r3.writeReg64 (xreg 24) (greg r3 0)).advancePC := ⟨_, rfl⟩
  rw [← hr4] at st3
  have m4 : Mid prog E Hd F 8 r4 := hr4 ▸ m3.reg 24 (by decide) _
  have g4 : ∀ k, k < 31 → greg r4 k = if 24 = k then _ else greg r3 k :=
    fun k hk => hr4 ▸ greg_reg r3 24 k _ hk
  have mem4 : r4.mem = r3.mem := by rw [hr4]; rfl
  -- mov x30, x0
  have st4 := m4.step (by decide) decode_e8
  rw [eval_mov prog r4 30 0 (by decide)] at st4
  obtain ⟨r5, hr5⟩ : ∃ x, x = (r4.writeReg64 (xreg 30) (greg r4 0)).advancePC := ⟨_, rfl⟩
  rw [← hr5] at st4
  have m5 : Mid prog E Hd F 9 r5 := hr5 ▸ m4.reg 30 (by decide) _
  have g5 : ∀ k, k < 31 → greg r5 k = if 30 = k then _ else greg r4 k :=
    fun k hk => hr5 ▸ greg_reg r4 30 k _ hk
  have mem5 : r5.mem = r4.mem := by rw [hr5]; rfl
  -- br x24
  have st5 := m5.step (by decide) decode_e9
  rw [eval_br] at st5
  -- what x0 holds along the way
  have x0_3 : greg r3 0 = greg r 0 := by rw [g3, x0]
  have x0_4 : greg r4 0 = greg r 0 := by
    rw [g4 0 (by decide)]
    simp only [show ¬ (24 = 0) by decide, ↓reduceIte]
    exact x0_3
  have x24 : greg r5 24 = greg r 0 := by
    rw [g5 24 (by decide)]
    simp only [show ¬ (30 = 24) by decide, ↓reduceIte]
    rw [g4 24 (by decide)]
    simp only [↓reduceIte]
    exact x0_3
  refine ⟨_, StepsAt.step (h.on (by decide)) st0 (StepsAt.step (m1.on (by decide)) st1
    (StepsAt.step (m2.on (by decide)) st2 (StepsAt.step (m3.on (by decide)) st3
    (StepsAt.step (m4.on (by decide)) st4 (StepsAt.one (m5.on (by decide)) st5))))),
    m5.run, ?_, m5.sp, x24, ?_, ?_, ?_⟩
  · show r5.readReg64 (xreg 24) = _
    rw [readReg64_xreg r5 (by decide), x24]
  · show greg r5 30 = _
    rw [g5 30 (by decide)]
    simp only [↓reduceIte]
    exact x0_4
  · intro k hk h17 h24 h30
    show greg r5 k = _
    rw [g5 k hk, g4 k hk]
    simp only [Ne.symm h30, Ne.symm h24, ↓reduceIte]
    rw [g3, g2, g1 k hk]
    simp only [Ne.symm h17, ↓reduceIte]
  · show r5.mem = _
    rw [mem5, mem4, mem3, mem2, mem1]

/-! ## An entry into the nucleus and back -/

/-- What the handler has to do between the call and its return, for the
entry code and the invariant. `c` is the machine at the call, `r` at the
return.

* It returns to the caller, with `sp` where it was, and with the four
  registers `x25` to `x28` as they were. The calling convention of the host
  makes every function do that.
* The entry code and the stack are still in place.
* `x0` holds an address of the code cache.
* Memory still has the layout's permissions, and the code cache holds only
  what may be there. -/
structure Returned (prog progS : Program) (L : Layout) (E Hd F : BitVec 64) (c r : State) :
    Prop where
  run : r.status = .Running
  pc : r.pc = greg c LR
  sp : r.sp = c.sp
  rs : greg r RS = greg c RS
  ra : greg r RA = greg c RA
  rc : greg r RC = greg c RC
  rb : greg r RB = greg c RB
  code : CodeAt prog E Hd r.mem
  frame : FrameAt F r.mem
  target : validPc L (greg r 0).toNat
  mem : MemOk L r.mem
  codeOk : CodeOk progS L r.mem

/-- Sandboxed code jumps to the entry slot in a state that satisfies the
invariant, with `sp` at the 16 bytes of stack. Then the machine runs the
entry code up to the call of the handler (`c`, at the handler's address),
and if the handler does what `Returned` says, the machine runs on into the
code cache and arrives in a state that satisfies the invariant again, with
`sp` where it was.

`progS` is the program of the sandbox theorem, in which the entry slot is
an entry point of the nucleus. `prog` is the program of the real machine,
in which the entry slot and the entry code are instructions like any other.
So this is `HooksKeep` of the sandbox theorem, proven of the machine code,
with the handler's part as the assumption `Returned`. -/
theorem entry_inv {prog progS : Program} {L : Layout} (hL : Fits L) {S E Hd F : BitVec 64}
    {s : State} (hinv : Inv progS L s) (hrun : s.status = .Running) (hpc : s.pc = S)
    (hE : S + slotOffset = E) (hslot : SlotAt prog S s.mem) (hsp : s.sp = F)
    (hcode : CodeAt prog E Hd s.mem) (hframe : FrameAt F s.mem) :
    ∃ s1 c, Step prog s s1 ∧ StepsAt prog (Within E 40) s1 c ∧
      c.status = .Running ∧ c.pc = Hd ∧ c.sp = F ∧ greg c 30 = E + 16#64 ∧
      (∃ v, c.mem = s.mem.writeSized .X64 (F + 0#64) v) ∧
      CodeAt prog E Hd c.mem ∧ FrameAt F c.mem ∧
      ∀ r, Returned prog progS L E Hd F c r →
        ∃ s', StepsAt prog (Within E 40) r s' ∧ s'.status = .Running ∧ s'.sp = F ∧
          s'.mem = r.mem ∧ Inv progS L s' := by
  obtain ⟨s1, c, hstep, hsteps, hcrun, hcpc, hcsp, hclr, hcregs, hcmem, hccode, hcframe⟩ :=
    entry_call hrun hpc hE hslot hsp hcode hframe
  refine ⟨s1, c, hstep, hsteps, hcrun, hcpc, hcsp, hclr, hcmem, hccode, hcframe, fun r hr => ?_⟩
  have mid : Mid prog E Hd F 4 r :=
    ⟨hr.run, by rw [hr.pc]; exact hclr, hr.sp.trans hcsp, hr.code, hr.frame⟩
  have hne : greg r 0 ≠ 0#64 := by
    intro h0
    have := hr.target.1
    rw [h0] at this
    have := hL.codePos
    simp at *
    omega
  obtain ⟨s', hst, hrun', hpc', hsp', h24, h30, hregs, hmem⟩ := entry_return mid hne
  refine ⟨s', hst, hrun', hsp', hmem, ?_⟩
  -- The registers the handler keeps are as they were when the sandbox left.
  have keep : ∀ k, k < 31 → k ≠ 17 → k ≠ 24 → k ≠ 30 → greg r k = greg c k →
      greg s' k = greg s k := by
    intro k hk h17 h24 h30 hrk
    rw [hregs k hk h17 h24 h30, hrk, hcregs k hk h17 h30]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, hmem ▸ hr.mem, hmem ▸ hr.codeOk⟩
  · rw [keep RB (by decide) (by decide) (by decide) (by decide) hr.rb]; exact hinv.rb
  · rw [keep RC (by decide) (by decide) (by decide) (by decide) hr.rc]; exact hinv.rc
  · rw [keep RA (by decide) (by decide) (by decide) (by decide) hr.ra]; exact hinv.ra
  · rw [keep RS (by decide) (by decide) (by decide) (by decide) hr.rs]; exact hinv.rs
  · show validPc L (greg s' 24).toNat
    rw [h24]; exact hr.target
  · show validPc L (greg s' 30).toNat
    rw [h30]; exact hr.target
  · rw [hpc']; exact hr.target

/-! ## The start code -/

/-- The machine runs at instruction `k` of the start code. -/
structure MidS (prog : Program) (A : BitVec 64) (k : Nat) (s : State) : Prop where
  run : s.status = .Running
  pc : s.pc = A + BitVec.ofNat 64 (4 * k)
  code : Code prog startCode A s.mem

theorem MidS.step {prog : Program} {A : BitVec 64} {k : Nat} {s : State} (h : MidS prog A k s)
    (hk : k < startCode.length) {i : Arm64.Instr} (hd : Arm64.decode startCode[k] = some i) :
    Step prog s (prog.evalInst i s) :=
  Step.exec h.run (by rw [h.pc, h.code.fetch hk, hd])

theorem MidS.on {prog : Program} {A : BitVec 64} {k : Nat} {s : State} (h : MidS prog A k s)
    (hk : k < 8) : Within A 32 s.pc :=
  ⟨4 * k, by omega, h.pc⟩

theorem MidS.next {prog : Program} {A : BitVec 64} {k : Nat} {s : State} (h : MidS prog A k s)
    (r : Arm64.Reg) (v : BitVec 64) : MidS prog A (k + 1) (s.writeReg64 r v).advancePC :=
  ⟨h.run, by show s.pc + 4#64 = _; rw [h.pc, pc_next4], h.code⟩

/-- The start code. It moves `sp` down by 16, puts `x0` to `x4` into `x24`
to `x28` and `x0` into `x30`, and jumps to the address in `x0`. Memory is as
it was. -/
theorem start_run {prog : Program} {A : BitVec 64} {s : State} (hrun : s.status = .Running)
    (hpc : s.pc = A) (hcode : Code prog startCode A s.mem) :
    ∃ s', StepsAt prog (Within A 32) s s' ∧ s'.status = .Running ∧ s'.pc = greg s 0 ∧
      s'.sp = s.sp - 16#64 ∧
      greg s' RT = greg s 0 ∧ greg s' RS = greg s 1 ∧ greg s' RA = greg s 2 ∧
      greg s' RC = greg s 3 ∧ greg s' RB = greg s 4 ∧ greg s' LR = greg s 0 ∧
      s'.mem = s.mem := by
  have m0 : MidS prog A 0 s := ⟨hrun, by rw [hpc]; simp, hcode⟩
  -- sub sp, sp, #16
  have st0 := m0.step (by decide) decode_s0
  rw [eval_subsp] at st0
  obtain ⟨s1, hs1⟩ : ∃ x, x = (s.writeReg64 .sp (s.sp - 16#64)).advancePC := ⟨_, rfl⟩
  rw [← hs1] at st0
  have m1 : MidS prog A 1 s1 := hs1 ▸ m0.next _ _
  have g1 : ∀ k, greg s1 k = greg s k := fun k => by rw [hs1]; rfl
  have sp1 : s1.sp = s.sp - 16#64 := by rw [hs1]; rfl
  have mem1 : s1.mem = s.mem := by rw [hs1]; rfl
  -- mov x24, x0
  have st1 := m1.step (by decide) decode_s1
  rw [eval_mov prog s1 24 0 (by decide)] at st1
  obtain ⟨s2, hs2⟩ : ∃ x, x = (s1.writeReg64 (xreg 24) (greg s1 0)).advancePC := ⟨_, rfl⟩
  rw [← hs2] at st1
  have m2 : MidS prog A 2 s2 := hs2 ▸ m1.next _ _
  have g2 : ∀ k, k < 31 → greg s2 k = if 24 = k then greg s1 0 else greg s1 k :=
    fun k hk => hs2 ▸ greg_reg s1 24 k _ hk
  have sp2 : s2.sp = s1.sp := by rw [hs2]; exact sp_writeReg64 s1 (d := 24) (greg s1 0) (by decide)
  have mem2 : s2.mem = s1.mem := by rw [hs2]; rfl
  -- mov x25, x1
  have st2 := m2.step (by decide) decode_s2
  rw [eval_mov prog s2 25 1 (by decide)] at st2
  obtain ⟨s3, hs3⟩ : ∃ x, x = (s2.writeReg64 (xreg 25) (greg s2 1)).advancePC := ⟨_, rfl⟩
  rw [← hs3] at st2
  have m3 : MidS prog A 3 s3 := hs3 ▸ m2.next _ _
  have g3 : ∀ k, k < 31 → greg s3 k = if 25 = k then greg s2 1 else greg s2 k :=
    fun k hk => hs3 ▸ greg_reg s2 25 k _ hk
  have sp3 : s3.sp = s2.sp := by rw [hs3]; exact sp_writeReg64 s2 (d := 25) (greg s2 1) (by decide)
  have mem3 : s3.mem = s2.mem := by rw [hs3]; rfl
  -- mov x26, x2
  have st3 := m3.step (by decide) decode_s3
  rw [eval_mov prog s3 26 2 (by decide)] at st3
  obtain ⟨s4, hs4⟩ : ∃ x, x = (s3.writeReg64 (xreg 26) (greg s3 2)).advancePC := ⟨_, rfl⟩
  rw [← hs4] at st3
  have m4 : MidS prog A 4 s4 := hs4 ▸ m3.next _ _
  have g4 : ∀ k, k < 31 → greg s4 k = if 26 = k then greg s3 2 else greg s3 k :=
    fun k hk => hs4 ▸ greg_reg s3 26 k _ hk
  have sp4 : s4.sp = s3.sp := by rw [hs4]; exact sp_writeReg64 s3 (d := 26) (greg s3 2) (by decide)
  have mem4 : s4.mem = s3.mem := by rw [hs4]; rfl
  -- mov x27, x3
  have st4 := m4.step (by decide) decode_s4
  rw [eval_mov prog s4 27 3 (by decide)] at st4
  obtain ⟨s5, hs5⟩ : ∃ x, x = (s4.writeReg64 (xreg 27) (greg s4 3)).advancePC := ⟨_, rfl⟩
  rw [← hs5] at st4
  have m5 : MidS prog A 5 s5 := hs5 ▸ m4.next _ _
  have g5 : ∀ k, k < 31 → greg s5 k = if 27 = k then greg s4 3 else greg s4 k :=
    fun k hk => hs5 ▸ greg_reg s4 27 k _ hk
  have sp5 : s5.sp = s4.sp := by rw [hs5]; exact sp_writeReg64 s4 (d := 27) (greg s4 3) (by decide)
  have mem5 : s5.mem = s4.mem := by rw [hs5]; rfl
  -- mov x28, x4
  have st5 := m5.step (by decide) decode_s5
  rw [eval_mov prog s5 28 4 (by decide)] at st5
  obtain ⟨s6, hs6⟩ : ∃ x, x = (s5.writeReg64 (xreg 28) (greg s5 4)).advancePC := ⟨_, rfl⟩
  rw [← hs6] at st5
  have m6 : MidS prog A 6 s6 := hs6 ▸ m5.next _ _
  have g6 : ∀ k, k < 31 → greg s6 k = if 28 = k then greg s5 4 else greg s5 k :=
    fun k hk => hs6 ▸ greg_reg s5 28 k _ hk
  have sp6 : s6.sp = s5.sp := by rw [hs6]; exact sp_writeReg64 s5 (d := 28) (greg s5 4) (by decide)
  have mem6 : s6.mem = s5.mem := by rw [hs6]; rfl
  -- mov x30, x0
  have st6 := m6.step (by decide) decode_s6
  rw [eval_mov prog s6 30 0 (by decide)] at st6
  obtain ⟨s7, hs7⟩ : ∃ x, x = (s6.writeReg64 (xreg 30) (greg s6 0)).advancePC := ⟨_, rfl⟩
  rw [← hs7] at st6
  have m7 : MidS prog A 7 s7 := hs7 ▸ m6.next _ _
  have g7 : ∀ k, k < 31 → greg s7 k = if 30 = k then greg s6 0 else greg s6 k :=
    fun k hk => hs7 ▸ greg_reg s6 30 k _ hk
  have sp7 : s7.sp = s6.sp := by rw [hs7]; exact sp_writeReg64 s6 (d := 30) (greg s6 0) (by decide)
  have mem7 : s7.mem = s6.mem := by rw [hs7]; rfl
  -- br x24
  have st7 := m7.step (by decide) decode_s7
  rw [eval_br] at st7
  -- The registers at the end, in terms of the registers at the start.
  have e : ∀ k, k < 31 → greg s7 k =
      if 30 = k then greg s 0 else if 28 = k then greg s 4 else if 27 = k then greg s 3
      else if 26 = k then greg s 2 else if 25 = k then greg s 1 else if 24 = k then greg s 0
      else greg s k := by
    intro k hk
    rw [g7 k hk, g6 k hk, g5 k hk, g4 k hk, g3 k hk, g2 k hk, g6 0 (by decide), g5 0 (by decide),
      g4 0 (by decide), g3 0 (by decide), g2 0 (by decide), g5 4 (by decide), g4 4 (by decide),
      g3 4 (by decide), g2 4 (by decide), g4 3 (by decide), g3 3 (by decide), g2 3 (by decide),
      g3 2 (by decide), g2 2 (by decide), g2 1 (by decide)]
    simp only [g1, show ¬ (28 = 0) by decide, show ¬ (27 = 0) by decide, show ¬ (26 = 0) by decide,
      show ¬ (25 = 0) by decide, show ¬ (24 = 0) by decide, show ¬ (27 = 4) by decide,
      show ¬ (26 = 4) by decide, show ¬ (25 = 4) by decide, show ¬ (24 = 4) by decide,
      show ¬ (26 = 3) by decide, show ¬ (25 = 3) by decide, show ¬ (24 = 3) by decide,
      show ¬ (25 = 2) by decide, show ¬ (24 = 2) by decide, show ¬ (24 = 1) by decide, ↓reduceIte]
  refine ⟨_, StepsAt.step (m0.on (by decide)) st0 (StepsAt.step (m1.on (by decide)) st1
    (StepsAt.step (m2.on (by decide)) st2 (StepsAt.step (m3.on (by decide)) st3
    (StepsAt.step (m4.on (by decide)) st4 (StepsAt.step (m5.on (by decide)) st5
    (StepsAt.step (m6.on (by decide)) st6 (StepsAt.one (m7.on (by decide)) st7))))))),
    m7.run, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · show s7.readReg64 (xreg 24) = _
    rw [readReg64_xreg s7 (by decide), e 24 (by decide)]
    simp only [show ¬ (30 = 24) by decide, show ¬ (28 = 24) by decide, show ¬ (27 = 24) by decide,
      show ¬ (26 = 24) by decide, show ¬ (25 = 24) by decide, ↓reduceIte]
  · show s7.sp = _
    rw [sp7, sp6, sp5, sp4, sp3, sp2, sp1]
  · show greg s7 24 = _
    rw [e 24 (by decide)]
    simp only [show ¬ (30 = 24) by decide, show ¬ (28 = 24) by decide, show ¬ (27 = 24) by decide,
      show ¬ (26 = 24) by decide, show ¬ (25 = 24) by decide, ↓reduceIte]
  · show greg s7 25 = _
    rw [e 25 (by decide)]
    simp only [show ¬ (30 = 25) by decide, show ¬ (28 = 25) by decide, show ¬ (27 = 25) by decide,
      show ¬ (26 = 25) by decide, ↓reduceIte]
  · show greg s7 26 = _
    rw [e 26 (by decide)]
    simp only [show ¬ (30 = 26) by decide, show ¬ (28 = 26) by decide, show ¬ (27 = 26) by decide,
      ↓reduceIte]
  · show greg s7 27 = _
    rw [e 27 (by decide)]
    simp only [show ¬ (30 = 27) by decide, show ¬ (28 = 27) by decide, ↓reduceIte]
  · show greg s7 28 = _
    rw [e 28 (by decide)]
    simp only [show ¬ (30 = 28) by decide, ↓reduceIte]
  · show greg s7 30 = _
    rw [e 30 (by decide)]
    simp only [↓reduceIte]
  · show s7.mem = _
    rw [mem7, mem6, mem5, mem4, mem3, mem2, mem1]

end SfiArm64
