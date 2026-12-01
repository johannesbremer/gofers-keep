/-
  One step of the engine's machine from a state that satisfies the
  invariant.
-/
import SfiArm64.Layout

open Sfi

namespace SfiArm64

open Arm64 (State Memory Perm Program Step)

variable {prog : Program}

/-! ## Registers -/

theorem reserved_false {d : Sfi.Reg} (h : reserved d = false) :
    d ≠ RT ∧ d ≠ RS ∧ d ≠ RA ∧ d ≠ RC ∧ d ≠ RB ∧ d ≠ LR ∧ d ≠ X18 ∧ d ≠ SP := by
  simp only [reserved, Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩

/-- Register numbers below 31 name different registers. -/
theorem ofNat5_ne31 {r : Nat} (h : r < 31) : (BitVec.ofNat 5 r == 31#5) = false := by
  apply Bool.eq_false_iff.mpr
  intro hc
  have h1 : r % 32 = 31 := by simpa using congrArg BitVec.toNat (beq_iff_eq.mp hc)
  omega

theorem ofNat5_inj {d k : Nat} (hd : d < 31) (hk : k < 31) :
    BitVec.ofNat 5 k = BitVec.ofNat 5 d ↔ d = k := by
  constructor
  · intro hc
    have h1 : k % 32 = d % 32 := by simpa using congrArg BitVec.toNat hc
    omega
  · intro hc; rw [hc]

/-- Reading a general-purpose register. -/
theorem readReg64_xreg (s : State) {r : Nat} (h : r < 31) :
    s.readReg64 (xreg r) = greg s r := by
  simp only [xreg, h, ↓reduceIte, State.readReg64, ofNat5_ne31 h, Bool.false_eq_true, greg]

/-- The engine's register for a number that is not below 31. -/
theorem xreg_ge {d : Nat} (h : ¬ d < 31) : xreg d = .sp ∨ xreg d = .xzr := by
  unfold xreg
  by_cases h31 : d = 31
  · left; subst h31; rfl
  · right; simp only [h, ↓reduceIte, h31]

/-- A general-purpose register after a write to register `d`. -/
theorem greg_writeReg64 (s : State) (d k : Nat) (v : BitVec 64) (hk : k < 31) :
    greg (s.writeReg64 (xreg d) v) k = if d = k then v else greg s k := by
  by_cases hd : d < 31
  · simp only [xreg, hd, ↓reduceIte, State.writeReg64, ofNat5_ne31 hd, Bool.false_eq_true, greg,
      Arm64.RegFile.write, Arm64.RegFile.read, ofNat5_inj hd hk]
  · have hne : d ≠ k := by omega
    rcases xreg_ge hd with h | h <;> simp only [h, State.writeReg64, greg, hne, ↓reduceIte]

/-- `sp` after a write to a register other than `sp`. -/
theorem sp_writeReg64 (s : State) {d : Nat} (v : BitVec 64) (hd : d ≠ SP) :
    (s.writeReg64 (xreg d) v).sp = s.sp := by
  unfold xreg
  by_cases h : d < 31
  · simp only [h, ↓reduceIte, State.writeReg64]
  · simp only [h, ↓reduceIte, hd, State.writeReg64]

/-! ## Steps that write one register -/

/-- `s'` is `s` after register `d` is set to `v` and the pc to `pc'`. Memory
is as it was. The flags and the status may differ. Writing `Sfi.XZR` writes
nothing. -/
structure RegStep (s s' : State) (d : Sfi.Reg) (v pc' : BitVec 64) : Prop where
  regs : s'.regs = (s.writeReg64 (xreg d) v).regs
  sp : s'.sp = (s.writeReg64 (xreg d) v).sp
  mem : s'.mem = s.mem
  pc : s'.pc = pc'

theorem greg_congr {s s' : State} (h : s'.regs = s.regs) (k : Sfi.Reg) : greg s' k = greg s k := by
  unfold greg; rw [h]

/-- When such a step keeps the invariant: the register is not reserved, or
it is a data-address register and gets an address in the region, or it is a
code-address register and gets the address of an instruction. -/
def WriteOk (L : Layout) (d : Sfi.Reg) (v : BitVec 64) : Prop :=
  reserved d = false ∨ ((d = RA ∨ d = RS) ∧ validAddr L v.toNat) ∨
    ((d = RT ∨ d = LR) ∧ validPc L v.toNat)

theorem regStep_safe {L : Layout} {s s' : State} {d : Sfi.Reg} {v pc' : BitVec 64}
    (h : Inv prog L s) (hs : RegStep s s' d v pc') (hpc : validPc L pc'.toNat) (hd : WriteOk L d v) :
    Inv prog L s' ∧ Confined L s s' := by
  obtain ⟨hr, hsp, hm, hp⟩ := hs
  have g : ∀ k, k < 31 → greg s' k = if d = k then v else greg s k := fun k hk => by
    rw [greg_congr hr, greg_writeReg64 s d k v hk]
  have hd18 : d ≠ X18 ∧ d ≠ SP := by
    rcases hd with hd | ⟨hd | hd, -⟩ | ⟨hd | hd, -⟩
    · obtain ⟨-, -, -, -, -, -, h7, h8⟩ := reserved_false hd
      exact ⟨h7, h8⟩
    all_goals subst hd; decide
  refine ⟨?_, ?_⟩
  · have hmem : MemOk L s'.mem := hm ▸ h.mem
    have hcode : CodeOk prog L s'.mem := hm ▸ h.code
    have hpc' : validPc L s'.pc.toNat := hp ▸ hpc
    rcases hd with hd | ⟨hd, hv⟩ | ⟨hd, hv⟩
    · obtain ⟨h1, h2, h3, h4, h5, h6, -, -⟩ := reserved_false hd
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, hpc', hmem, hcode⟩
      · rw [g RB (by decide)]; simp only [h5, ↓reduceIte]; exact h.rb
      · rw [g RC (by decide)]; simp only [h4, ↓reduceIte]; exact h.rc
      · rw [g RA (by decide)]; simp only [h3, ↓reduceIte]; exact h.ra
      · rw [g RS (by decide)]; simp only [h2, ↓reduceIte]; exact h.rs
      · rw [g RT (by decide)]; simp only [h1, ↓reduceIte]; exact h.rt
      · rw [g LR (by decide)]; simp only [h6, ↓reduceIte]; exact h.lr
    · rcases hd with hd | hd <;> subst hd
      · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, hpc', hmem, hcode⟩
        · rw [g RB (by decide)]; exact h.rb
        · rw [g RC (by decide)]; exact h.rc
        · rw [g RA (by decide)]; exact hv
        · rw [g RS (by decide)]; exact h.rs
        · rw [g RT (by decide)]; exact h.rt
        · rw [g LR (by decide)]; exact h.lr
      · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, hpc', hmem, hcode⟩
        · rw [g RB (by decide)]; exact h.rb
        · rw [g RC (by decide)]; exact h.rc
        · rw [g RA (by decide)]; exact h.ra
        · rw [g RS (by decide)]; exact hv
        · rw [g RT (by decide)]; exact h.rt
        · rw [g LR (by decide)]; exact h.lr
    · rcases hd with hd | hd <;> subst hd
      · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, hpc', hmem, hcode⟩
        · rw [g RB (by decide)]; exact h.rb
        · rw [g RC (by decide)]; exact h.rc
        · rw [g RA (by decide)]; exact h.ra
        · rw [g RS (by decide)]; exact h.rs
        · rw [g RT (by decide)]; exact hv
        · rw [g LR (by decide)]; exact h.lr
      · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, hpc', hmem, hcode⟩
        · rw [g RB (by decide)]; exact h.rb
        · rw [g RC (by decide)]; exact h.rc
        · rw [g RA (by decide)]; exact h.ra
        · rw [g RS (by decide)]; exact h.rs
        · rw [g RT (by decide)]; exact h.rt
        · rw [g LR (by decide)]; exact hv
  · refine ⟨fun a _ => by rw [hm], fun a => by rw [hm], ?_, ?_⟩
    · rw [g X18 (by decide)]; simp only [hd18.1, ↓reduceIte]
    · rw [hsp, sp_writeReg64 s v hd18.2]

/-- A step that writes no register. -/
theorem RegStep.none {s s' : State} {pc' : BitVec 64} (hr : s'.regs = s.regs) (hsp : s'.sp = s.sp)
    (hm : s'.mem = s.mem) (hp : s'.pc = pc') : RegStep s s' XZR 0#64 pc' :=
  ⟨hr, hsp, hm, hp⟩

theorem writeOk_xzr (L : Layout) (v : BitVec 64) : WriteOk L XZR v := Or.inl (by decide)

/-! ## Addresses -/

/-- The pc after an instruction that the checker lets fall through. -/
theorem pc_next {L : Layout} (hL : Fits L) {pc : BitVec 64} (h : validPc L (pc.toNat + 4)) :
    validPc L (pc + 4#64).toNat := by
  have h2 := hL.code
  have : (pc + 4#64).toNat = pc.toNat + 4 := by
    rw [BitVec.toNat_add]
    obtain ⟨-, h1, -⟩ := h
    simp only [codeSize] at h1 h2
    simp only [BitVec.toNat_ofNat]
    omega
  rw [this]; exact h

/-- The pc after a branch whose target the checker accepted. This is where
the code cache must not start at address 0. -/
theorem pc_target {L : Layout} (hL : Fits L) {pc : BitVec 64} {off : Int}
    (h : validPc L (target pc.toNat off)) : validPc L (pc + BitVec.ofInt 64 off).toNat := by
  have h2 := hL.code
  have h3 := hL.codePos
  have : (pc + BitVec.ofInt 64 off).toNat = target pc.toNat off := by
    obtain ⟨h0, h1, -⟩ := h
    simp only [codeSize] at h1 h2
    unfold target at h0 h1 ⊢
    rw [BitVec.toNat_add, BitVec.toNat_ofInt]
    have hp : ((2 ^ 64 : Nat) : Int) = 18446744073709551616 := by decide
    rw [hp]
    omega
  rw [this]; exact h

/-- Adding 64-bit values is adding with carry. -/
theorem evalAddSub_add (x y : BitVec 64) : Arm64.evalAddSub .W64 .ADD x y none = (x + y, none) := by
  have : (Arm64.AddWithCarry64 x y false).1 = x + y := by
    apply BitVec.eq_of_toNat_eq
    have hx := x.isLt
    have hy := y.isLt
    simp only [Arm64.AddWithCarry64, Bool.false_eq_true, ↓reduceIte, BitVec.truncate_eq_setWidth,
      BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  simp only [Arm64.evalAddSub, Bool.false_eq_true, ↓reduceIte]
  rw [← this]

/-- The low 32 bits of a register, shifted: the index of the guard
instruction. -/
theorem uxtw_toNat (x : BitVec 64) (sh : Nat) :
    (Arm64.extendVal .W64 x .UXTW sh).toNat = (x.toNat % 4294967296) * 2 ^ sh % 2 ^ 64 := by
  simp only [Arm64.extendVal, BitVec.truncate_eq_setWidth, BitVec.toNat_shiftLeft,
    BitVec.toNat_setWidth, Nat.shiftLeft_eq]
  have : x.toNat % 2 ^ 32 % 2 ^ 64 = x.toNat % 4294967296 := by omega
  rw [this]

/-- An access through an accepted addressing mode: `sp` is not the base,
nothing is written back, and the eight bytes from the address on lie in the
tenant's region and its guard zone. -/
theorem mode_ok {L : Layout} (hL : Fits L) {s : State} (h : Inv prog L s) {m : Mode}
    (hm : modeOk L m = true) :
    Arm64.checkAddrSPAligned s (xmode m) = true ∧ (Arm64.evalAddrMode s (xmode m)).2 = none ∧
    L.base ≤ (Arm64.evalAddrMode s (xmode m)).1.toNat ∧
    (Arm64.evalAddrMode s (xmode m)).1.toNat + 8 ≤ L.base + dataSize + L.guard := by
  have hd := hL.data
  have hg := L.guardMin
  have hra := h.ra
  have hrs := h.rs
  have hrb := h.rb
  simp only [validAddr, dataSize] at hra hrs hd
  cases m with
  | imm b off =>
    simp only [modeOk, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
    have key : ∀ r : Nat, r < 31 → r ≠ 31 → L.base ≤ (greg s r).toNat →
        (greg s r).toNat + off + 8 ≤ L.base + 4294967296 + L.guard →
        Arm64.checkAddrSPAligned s (xmode (.imm r off)) = true ∧
        (Arm64.evalAddrMode s (xmode (.imm r off))).2 = none ∧
        L.base ≤ (Arm64.evalAddrMode s (xmode (.imm r off))).1.toNat ∧
        (Arm64.evalAddrMode s (xmode (.imm r off))).1.toNat + 8 ≤
          L.base + dataSize + L.guard := by
      intro r hr hr' hlo hhi
      have he : (Arm64.evalAddrMode s (xmode (.imm r off))).1.toNat = (greg s r).toNat + off := by
        simp only [xmode, Arm64.evalAddrMode, readReg64_xreg s hr, BitVec.toNat_add,
          BitVec.toNat_ofNat]
        omega
      refine ⟨?_, rfl, ?_, ?_⟩
      · simp only [xmode, xreg, hr, ↓reduceIte, Arm64.checkAddrSPAligned, Arm64.AddrMode.baseReg,
          Arm64.checkRegSPAligned]
      · rw [he]; omega
      · rw [he]; simp only [dataSize]; omega
    rcases hm with ⟨hb | hb, hoff⟩ | ⟨hb, hoff⟩ <;> subst hb
    · exact key RA (by decide) (by decide) hra.1 (by omega)
    · exact key RS (by decide) (by decide) hrs.1 (by omega)
    · exact key RB (by decide) (by decide) (by omega) (by simp only [dataSize] at hoff; omega)
  | uxtw b n =>
    simp only [modeOk, beq_iff_eq] at hm
    subst hm
    have he : (Arm64.evalAddrMode s (xmode (.uxtw RB n))).1.toNat =
        L.base + (s.readReg64 (xreg n)).toNat % 4294967296 := by
      simp only [xmode, Arm64.evalAddrMode, readReg64_xreg s (by decide : RB < 31),
        BitVec.toNat_add, uxtw_toNat, hrb]
      omega
    refine ⟨rfl, rfl, ?_, ?_⟩
    · rw [he]; omega
    · rw [he]; simp only [dataSize]; omega

/-! ## What the engine does for each kind of instruction -/

/-- A load with a checked base and no write-back faults or writes its
target register. -/
theorem execLdr_cases (s : State) (rw : Arm64.RegWidth) (sz : Arm64.MemWidth) (sg : Bool)
    (rt : Arm64.Reg) (addr : Arm64.AddrMode) (h1 : Arm64.checkAddrSPAligned s addr = true)
    (h2 : (Arm64.evalAddrMode s addr).2 = none) :
    Arm64.execLdr rw sz sg rt addr s = s.setStatus (.Exception "permission fault") ∨
    ∃ v, Arm64.execLdr rw sz sg rt addr s = (s.writeReg64 rt v).advancePC := by
  unfold Arm64.execLdr
  simp only [h1, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  generalize Arm64.evalAddrMode s addr = r at h2
  obtain ⟨ea, wb⟩ := r
  simp only at h2
  subst h2
  simp only
  by_cases hc : s.mem.canRead ea sz.bytes = true
  · right
    simp only [hc, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    exact ⟨_, rfl⟩
  · left
    simp only [hc, Bool.not_false, ↓reduceIte, Bool.not_eq_true] at hc ⊢

/-- A store with a checked base and no write-back faults, or the machine
lets it through and it writes memory. -/
theorem execStr_cases (s : State) (sz : Arm64.MemWidth) (rt : Arm64.Reg) (addr : Arm64.AddrMode)
    (h1 : Arm64.checkAddrSPAligned s addr = true) (h2 : (Arm64.evalAddrMode s addr).2 = none) :
    Arm64.execStr sz rt addr s = s.setStatus (.Exception "permission fault") ∨
    (s.mem.canWrite (Arm64.evalAddrMode s addr).1 sz.bytes = true ∧
      Arm64.execStr sz rt addr s =
        (s.setMem (s.mem.writeSized sz (Arm64.evalAddrMode s addr).1 (s.readReg64 rt))).advancePC) := by
  unfold Arm64.execStr
  simp only [h1, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  generalize Arm64.evalAddrMode s addr = r at h2
  obtain ⟨ea, wb⟩ := r
  simp only at h2
  subst h2
  simp only
  by_cases hc : s.mem.canWrite ea sz.bytes = true
  · right
    simp only [hc, Bool.not_true, Bool.false_eq_true, ↓reduceIte, true_and]
  · left
    simp only [Bool.not_eq_true] at hc
    simp only [hc, Bool.not_false, ↓reduceIte]

theorem regFile_ext {a b : Arm64.RegFile} (h : ∀ k, a.read k = b.read k) : a = b := by
  cases a; cases b
  congr
  funext k
  exact h k

/-- A floating-point or vector step is a step that writes one register:
`d`, or none if it is `XZR`. -/
theorem frame_regStep {s s' : State} {d : Sfi.Reg} (hd : d ≠ SP) (h : VecFrame d s s') :
    ∃ v, RegStep s s' d v (s.pc + 4#64) := by
  obtain ⟨hr, hsp, hm, hp⟩ := h
  have hd' : d ≠ 31 := hd
  refine ⟨s'.regs.read (BitVec.ofNat 5 d), ?_, ?_, hm, hp⟩
  · apply regFile_ext
    intro k
    have hk32 : k.toNat < 32 := k.isLt
    by_cases hd31 : d < 31
    · simp only [xreg, hd31, ↓reduceIte, State.writeReg64, ofNat5_ne31 hd31, Bool.false_eq_true,
        Arm64.RegFile.write, Arm64.RegFile.read]
      by_cases hk : k = BitVec.ofNat 5 d
      · subst hk; simp
      · have hk' : k.toNat ≠ d := by
          intro hc; apply hk; apply BitVec.eq_of_toNat_eq; simp; omega
        simp only [hk, ↓reduceIte]
        exact hr k hk'
    · have h1 : (31 : Nat) ≤ d := Nat.le_of_not_lt hd31
      have h2 : (d : Nat) ≠ 31 := hd'
      have h3 : k.toNat < 32 := hk32
      have hk' : k.toNat ≠ d := by
        intro hc
        rw [← hc] at h1 h2
        exact h2 (Nat.le_antisymm (Nat.le_of_lt_succ h3) h1)
      rw [hr k hk']
      rcases xreg_ge hd31 with he | he <;> simp only [he, State.writeReg64]
  · rw [hsp, sp_writeReg64 s _ hd]

/-- An instruction that computes into a register and may set the flags. -/
theorem flags_regStep (s : State) (rw : Arm64.RegWidth) (d : Sfi.Reg) (v : BitVec 64)
    (o : Option Arm64.PState) :
    ∃ v', RegStep s ((match o with
      | some ps => (s.writeReg rw (xreg d) v).setPState ps
      | none => s.writeReg rw (xreg d) v).advancePC) d v' (s.pc + 4#64) := by
  cases o <;> exact ⟨_, rfl, rfl, rfl, rfl⟩

/-- Every arithmetic or logic instruction on the whitelist writes its
destination register and moves on. -/
theorem alu_regStep (prog : Program) (s : State) {c : Nat} {d a b : Sfi.Reg} {j : Arm64.Instr}
    (hd : d ≠ SP) (h : Rep (.alu c d a b) j) :
    ∃ v, RegStep s (prog.evalInst j s) d v (s.pc + 4#64) := by
  cases h with
  | logical rw _ op _ _ _ sh amt =>
    simp only [Program.evalInst, Arm64.execInstWithSvc, Arm64.execLogicalShift]
    generalize Arm64.evalLogical _ _ _ _ _ = r
    obtain ⟨res, o⟩ := r
    exact flags_regStep s rw d res o
  | addSubShift rw _ op _ _ _ sh amt =>
    simp only [Program.evalInst, Arm64.execInstWithSvc, Arm64.execAddSubShift]
    generalize Arm64.evalAddSub _ _ _ _ _ = r
    obtain ⟨res, o⟩ := r
    exact flags_regStep s rw d res o
  | addSubImm rw _ op _ _ imm sh =>
    simp only [Program.evalInst, Arm64.execInstWithSvc, Arm64.execAddSubImm]
    generalize Arm64.evalAddSub _ _ _ _ _ = r
    obtain ⟨res, o⟩ := r
    exact flags_regStep s rw d res o
  | moveWide rw _ op _ imm hw =>
    exact ⟨_, rfl, rfl, rfl, rfl⟩
  | logicalImm rw _ op _ _ mask =>
    simp only [Program.evalInst, Arm64.execInstWithSvc, Arm64.execLogicalImm]
    generalize Arm64.evalLogical _ _ _ _ _ = r
    obtain ⟨res, o⟩ := r
    exact flags_regStep s rw d res o
  | bitfield rw _ op _ _ immr imms =>
    exact ⟨_, rfl, rfl, rfl, rfl⟩
  | condSelect rw _ op _ _ _ cond =>
    exact ⟨_, rfl, rfl, rfl, rfl⟩
  | dataProc3 rw _ op _ _ _ ra =>
    exact ⟨_, rfl, rfl, rfl, rfl⟩
  | addSubExt rw _ op _ _ _ ext amt =>
    simp only [Program.evalInst, Arm64.execInstWithSvc, Arm64.execAddSubExt]
    generalize Arm64.evalAddSub _ _ _ _ _ = r
    obtain ⟨res, o⟩ := r
    exact flags_regStep s rw d res o
  | addSubCarry rw _ op _ _ _ =>
    simp only [Program.evalInst, Arm64.execInstWithSvc, Arm64.execAddSubCarry]
    generalize Arm64.evalAddSub _ _ _ _ _ = r
    obtain ⟨res, o⟩ := r
    exact flags_regStep s rw d res o
  | condCompareImm rw _ isSub _ imm nzcv cond =>
    simp only [Program.evalInst, Arm64.execInstWithSvc, Arm64.execCondCompare]
    split
    · generalize Arm64.evalAddSub _ _ _ _ _ = r
      obtain ⟨res, o⟩ := r
      cases o <;> exact ⟨0#64, rfl, rfl, rfl, rfl⟩
    · exact ⟨0#64, rfl, rfl, rfl, rfl⟩
  | condCompareReg rw _ isSub _ m nzcv cond =>
    simp only [Program.evalInst, Arm64.execInstWithSvc, Arm64.execCondCompare]
    split
    · generalize Arm64.evalAddSub _ _ _ _ _ = r
      obtain ⟨res, o⟩ := r
      cases o <;> exact ⟨0#64, rfl, rfl, rfl, rfl⟩
    · exact ⟨0#64, rfl, rfl, rfl, rfl⟩
  | extr rw _ _ _ _ lsb =>
    exact ⟨_, rfl, rfl, rfl, rfl⟩
  | dataProc1 rw _ op _ _ =>
    exact ⟨_, rfl, rfl, rfl, rfl⟩
  | dataProc2 rw _ op _ _ _ =>
    exact ⟨_, rfl, rfl, rfl, rfl⟩
  | mrsFlags _ _ =>
    exact ⟨_, rfl, rfl, rfl, rfl⟩
  | msrFlags _ _ =>
    exact ⟨0#64, rfl, rfl, rfl, rfl⟩
  | vec _ d _ _ j hf _ =>
    exact frame_regStep hd (hf prog s)

/-- A store that the machine lets through, at an address from an accepted
addressing mode. -/
theorem store_safe {L : Layout} (hL : Fits L) {s : State} (h : Inv prog L s) {sz : Arm64.MemWidth}
    {ea : BitVec 64} (v : BitVec 64) (hw : s.mem.canWrite ea sz.bytes = true)
    (hlo : L.base ≤ ea.toNat) (hhi : ea.toNat + 8 ≤ L.base + dataSize + L.guard)
    (hf : validPc L (s.pc.toNat + 4)) :
    Inv prog L (s.setMem (s.mem.writeSized sz ea v)).advancePC ∧
    Confined L s (s.setMem (s.mem.writeSized sz ea v)).advancePC := by
  have hperm : ∀ a, (s.mem.writeSized sz ea v).perm a = s.mem.perm a := perm_writeSized _ _ _ _
  refine ⟨⟨h.rb, h.rc, h.ra, h.rs, h.rt, h.lr, pc_next hL hf, h.mem.of_perm hperm, ?_⟩,
    ⟨?_, hperm, rfl, rfl⟩⟩
  · intro a ha hx
    have : (s.mem.writeSized sz ea v).read32 a = s.mem.read32 a :=
      read32_congr fun i hi =>
        store_cells v hw (Or.inr (by rw [h.mem.code _ (inCode_add hL ha hi)]; rfl))
    show WordOk L a.toNat ((s.mem.writeSized sz ea v).read32 a)
    rw [this]; exact h.code a ha hx
  · intro a ha
    show (s.mem.writeSized sz ea v).cells a = s.mem.cells a
    apply cells_writeSized
    intro i hi heq
    have hb : sz.bytes ≤ 8 := by cases sz <;> decide
    have hd := hL.data
    have hwi := (allPerm_iff s.mem _ ea sz.bytes).mp hw i hi
    rw [← heq] at hwi
    have hat : a.toNat = ea.toNat + i := by
      rw [heq, BitVec.toNat_add, BitVec.toNat_ofNat]
      simp only [dataSize] at hhi hd
      omega
    have hgz : inGuardZone L a.toNat := by
      simp only [validAddr, inGuardZone, dataSize] at ha hhi ⊢
      omega
    rw [(h.mem.guard a hgz).2.1] at hwi
    simp at hwi

/-- A load through an accepted addressing mode that the machine lets through
reads bytes of the tenant's region only. (The step theorems below speak
about what a step changes. What a step reads is in `Reads.lean`, which
rests on this lemma.) -/
theorem load_in_region {L : Layout} (hL : Fits L) {s : State} (h : Inv prog L s) {m : Mode}
    (hm : modeOk L m = true) (sz : Arm64.MemWidth)
    (hr : s.mem.canRead (Arm64.evalAddrMode s (xmode m)).1 sz.bytes = true) :
    ∀ i, i < sz.bytes →
      validAddr L ((Arm64.evalAddrMode s (xmode m)).1 + BitVec.ofNat 64 i).toNat := by
  obtain ⟨-, -, hlo, hhi⟩ := mode_ok hL h hm
  intro i hi
  generalize (Arm64.evalAddrMode s (xmode m)).1 = ea at hr hlo hhi ⊢
  have hb : sz.bytes ≤ 8 := by cases sz <;> decide
  have hd := hL.data
  simp only [Memory.canRead, Bool.and_eq_true] at hr
  have hri := (allPerm_iff s.mem _ ea sz.bytes).mp hr.1 i hi
  have hat : (ea + BitVec.ofNat 64 i).toNat = ea.toNat + i := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    simp only [dataSize] at hhi hd
    omega
  by_cases hv : validAddr L (ea + BitVec.ofNat 64 i).toNat
  · exact hv
  · have hgz : inGuardZone L (ea + BitVec.ofNat 64 i).toNat := by
      simp only [validAddr, inGuardZone, dataSize] at hv hhi ⊢
      omega
    rw [(h.mem.guard _ hgz).1] at hri
    cases hri

/-- A state that differs from `s` in its status only. -/
theorem status_safe {L : Layout} {s : State} (h : Inv prog L s) (st : Arm64.ExecStatus) :
    Inv prog L (s.setStatus st) ∧ Confined L s (s.setStatus st) :=
  ⟨⟨h.rb, h.rc, h.ra, h.rs, h.rt, h.lr, h.pc, h.mem, h.code⟩, fun _ _ => rfl, fun _ => rfl, rfl, rfl⟩

/-! ## One instruction -/

/-- Running an engine instruction that an accepted rule instruction stands
for keeps the invariant and is confined. -/
theorem exec_safe {L : Layout} (hL : Fits L) (prog : Program) {s : State} (h : Inv prog L s)
    {i : Sfi.Instr} {j : Arm64.Instr} (hacc : accepts L s.pc.toNat i = true) (hrep : Rep i j) :
    Inv prog L (prog.evalInst j s) ∧ Confined L s (prog.evalInst j s) := by
  cases hrep with
  | ldr rw sz t m =>
    simp only [accepts, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hacc
    obtain ⟨⟨ht, hm⟩, hf⟩ := hacc
    obtain ⟨h1, h2, -, -⟩ := mode_ok hL h hm
    have hev : prog.evalInst (.ldr rw sz false (xreg t) (xmode m)) s =
        Arm64.execLdr rw sz false (xreg t) (xmode m) s := rfl
    rw [hev]
    rcases execLdr_cases s rw sz false (xreg t) (xmode m) h1 h2 with he | ⟨v, he⟩ <;> rw [he]
    · exact status_safe h _
    · exact regStep_safe h (d := t) (v := v) ⟨rfl, rfl, rfl, rfl⟩ (pc_next hL hf) (Or.inl ht)
  | str sz t m =>
    simp only [accepts, Bool.and_eq_true, decide_eq_true_eq] at hacc
    obtain ⟨hm, hf⟩ := hacc
    obtain ⟨h1, h2, hlo, hhi⟩ := mode_ok hL h hm
    have hev : prog.evalInst (.str sz (xreg t) (xmode m)) s =
        Arm64.execStr sz (xreg t) (xmode m) s := rfl
    rw [hev]
    rcases execStr_cases s sz (xreg t) (xmode m) h1 h2 with he | ⟨hw, he⟩ <;> rw [he]
    · exact status_safe h _
    · exact store_safe hL h _ hw hlo hhi hf
  | addUxtw d b n sh =>
    simp only [accepts, Bool.and_eq_true, decide_eq_true_eq] at hacc
    obtain ⟨hf, hd⟩ := hacc
    have hstep : RegStep s (prog.evalInst (.addSubExt .W64 .ADD (xreg d) (xreg b) (xreg n) .UXTW sh) s)
        d (s.readReg64 (xreg b) + Arm64.extendVal .W64 (s.readReg64 (xreg n)) .UXTW sh)
        (s.pc + 4#64) := by
      simp only [Program.evalInst, Arm64.execInstWithSvc, Arm64.execAddSubExt, evalAddSub_add]
      exact ⟨rfl, rfl, rfl, rfl⟩
    refine regStep_safe h hstep (pc_next hL hf) ?_
    have hlt : (s.readReg64 (xreg n)).toNat % 4294967296 < 4294967296 := Nat.mod_lt _ (by decide)
    have hdata := hL.data
    have hcode := hL.code
    have hal := L.codeAligned
    have hg := L.guardMin
    simp only [dataSize, codeSize] at hdata hcode
    split at hd
    · next hdd =>
      simp only [Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true] at hdd hd
      obtain ⟨rfl, rfl⟩ := hd
      refine Or.inr (Or.inl ⟨hdd, ?_⟩)
      rw [BitVec.toNat_add, uxtw_toNat, readReg64_xreg s (by decide : RB < 31), h.rb]
      simp only [validAddr, dataSize]
      omega
    · split at hd
      · next hdd =>
        simp only [Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true] at hdd hd
        obtain ⟨rfl, rfl⟩ := hd
        refine Or.inr (Or.inr ⟨hdd, ?_⟩)
        rw [BitVec.toNat_add, uxtw_toNat, readReg64_xreg s (by decide : RC < 31), h.rc]
        simp only [validPc, codeSize]
        omega
      · simp only [Bool.not_eq_true'] at hd
        exact Or.inl hd
  | mov d n =>
    simp only [accepts, Bool.and_eq_true, decide_eq_true_eq] at hacc
    obtain ⟨hf, hd⟩ := hacc
    have hv : 0#64 ||| s.readReg64 (xreg n) <<< (0 % 64) = s.readReg64 (xreg n) := by simp
    have hstep : RegStep s (prog.evalInst (.logicalShift .W64 .ORR (xreg d) .xzr (xreg n) .LSL 0) s)
        d (s.readReg64 (xreg n)) (s.pc + 4#64) := by
      rw [← hv]
      exact ⟨rfl, rfl, rfl, rfl⟩
    refine regStep_safe h hstep (pc_next hL hf) ?_
    split at hd
    · next hdd =>
      simp only [Bool.or_eq_true, beq_iff_eq] at hdd hd
      refine Or.inr (Or.inl ⟨hdd, ?_⟩)
      rcases hd with rfl | rfl
      · rw [readReg64_xreg s (by decide)]; exact h.ra
      · rw [readReg64_xreg s (by decide)]; exact h.rs
    · split at hd
      · next hdd =>
        simp only [Bool.or_eq_true, beq_iff_eq] at hdd hd
        refine Or.inr (Or.inr ⟨hdd, ?_⟩)
        rcases hd with rfl | rfl
        · rw [readReg64_xreg s (by decide)]; exact h.rt
        · rw [readReg64_xreg s (by decide)]; exact h.lr
      · simp only [Bool.not_eq_true'] at hd
        exact Or.inl hd
  | logical rw c op d a b sh amt =>
    simp only [accepts, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hacc
    obtain ⟨v, hstep⟩ := alu_regStep prog s (reserved_false hacc.1).2.2.2.2.2.2.2 (.logical rw c op d a b sh amt)
    exact regStep_safe h hstep (pc_next hL hacc.2) (Or.inl hacc.1)
  | addSubShift rw c op d a b sh amt =>
    simp only [accepts, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hacc
    obtain ⟨v, hstep⟩ := alu_regStep prog s (reserved_false hacc.1).2.2.2.2.2.2.2 (.addSubShift rw c op d a b sh amt)
    exact regStep_safe h hstep (pc_next hL hacc.2) (Or.inl hacc.1)
  | addSubImm rw c op d n imm sh =>
    simp only [accepts, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hacc
    obtain ⟨v, hstep⟩ := alu_regStep prog s (reserved_false hacc.1).2.2.2.2.2.2.2 (.addSubImm rw c op d n imm sh)
    exact regStep_safe h hstep (pc_next hL hacc.2) (Or.inl hacc.1)
  | moveWide rw c op d imm hw =>
    simp only [accepts, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hacc
    obtain ⟨v, hstep⟩ := alu_regStep prog s (reserved_false hacc.1).2.2.2.2.2.2.2 (.moveWide rw c op d imm hw)
    exact regStep_safe h hstep (pc_next hL hacc.2) (Or.inl hacc.1)
  | logicalImm rw c op d n mask =>
    simp only [accepts, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hacc
    obtain ⟨v, hstep⟩ := alu_regStep prog s (reserved_false hacc.1).2.2.2.2.2.2.2 (.logicalImm rw c op d n mask)
    exact regStep_safe h hstep (pc_next hL hacc.2) (Or.inl hacc.1)
  | bitfield rw c op d n immr imms =>
    simp only [accepts, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hacc
    obtain ⟨v, hstep⟩ := alu_regStep prog s (reserved_false hacc.1).2.2.2.2.2.2.2 (.bitfield rw c op d n immr imms)
    exact regStep_safe h hstep (pc_next hL hacc.2) (Or.inl hacc.1)
  | condSelect rw c op d a b cond =>
    simp only [accepts, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hacc
    obtain ⟨v, hstep⟩ := alu_regStep prog s (reserved_false hacc.1).2.2.2.2.2.2.2 (.condSelect rw c op d a b cond)
    exact regStep_safe h hstep (pc_next hL hacc.2) (Or.inl hacc.1)
  | dataProc3 rw c op d a b ra =>
    simp only [accepts, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hacc
    obtain ⟨v, hstep⟩ := alu_regStep prog s (reserved_false hacc.1).2.2.2.2.2.2.2 (.dataProc3 rw c op d a b ra)
    exact regStep_safe h hstep (pc_next hL hacc.2) (Or.inl hacc.1)
  | addSubExt rw c op d n m ext amt =>
    simp only [accepts, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hacc
    obtain ⟨v, hstep⟩ := alu_regStep prog s (reserved_false hacc.1).2.2.2.2.2.2.2 (.addSubExt rw c op d n m ext amt)
    exact regStep_safe h hstep (pc_next hL hacc.2) (Or.inl hacc.1)
  | addSubCarry rw c op d a b =>
    simp only [accepts, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hacc
    obtain ⟨v, hstep⟩ := alu_regStep prog s (reserved_false hacc.1).2.2.2.2.2.2.2 (.addSubCarry rw c op d a b)
    exact regStep_safe h hstep (pc_next hL hacc.2) (Or.inl hacc.1)
  | condCompareImm rw c isSub n imm nzcv cond =>
    simp only [accepts, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hacc
    obtain ⟨v, hstep⟩ := alu_regStep prog s (reserved_false hacc.1).2.2.2.2.2.2.2 (.condCompareImm rw c isSub n imm nzcv cond)
    exact regStep_safe h hstep (pc_next hL hacc.2) (Or.inl hacc.1)
  | condCompareReg rw c isSub n m nzcv cond =>
    simp only [accepts, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hacc
    obtain ⟨v, hstep⟩ := alu_regStep prog s (reserved_false hacc.1).2.2.2.2.2.2.2 (.condCompareReg rw c isSub n m nzcv cond)
    exact regStep_safe h hstep (pc_next hL hacc.2) (Or.inl hacc.1)
  | extr rw c d a b lsb =>
    simp only [accepts, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hacc
    obtain ⟨v, hstep⟩ := alu_regStep prog s (reserved_false hacc.1).2.2.2.2.2.2.2 (.extr rw c d a b lsb)
    exact regStep_safe h hstep (pc_next hL hacc.2) (Or.inl hacc.1)
  | dataProc1 rw c op d n =>
    simp only [accepts, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hacc
    obtain ⟨v, hstep⟩ := alu_regStep prog s (reserved_false hacc.1).2.2.2.2.2.2.2 (.dataProc1 rw c op d n)
    exact regStep_safe h hstep (pc_next hL hacc.2) (Or.inl hacc.1)
  | dataProc2 rw c op d a b =>
    simp only [accepts, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hacc
    obtain ⟨v, hstep⟩ := alu_regStep prog s (reserved_false hacc.1).2.2.2.2.2.2.2 (.dataProc2 rw c op d a b)
    exact regStep_safe h hstep (pc_next hL hacc.2) (Or.inl hacc.1)
  | mrsFlags c d =>
    simp only [accepts, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hacc
    obtain ⟨v, hstep⟩ := alu_regStep prog s (reserved_false hacc.1).2.2.2.2.2.2.2 (.mrsFlags c d)
    exact regStep_safe h hstep (pc_next hL hacc.2) (Or.inl hacc.1)
  | msrFlags c n =>
    simp only [accepts, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hacc
    obtain ⟨v, hstep⟩ := alu_regStep prog s (reserved_false hacc.1).2.2.2.2.2.2.2 (.msrFlags c n)
    exact regStep_safe h hstep (pc_next hL hacc.2) (Or.inl hacc.1)
  | tbz rw c nz t bit off =>
    simp only [accepts, Bool.and_eq_true, decide_eq_true_eq] at hacc
    have hev : ∃ cond : Bool, prog.evalInst (.tbz rw nz (xreg t) bit (BitVec.ofInt 64 off)) s =
        if cond then s.setPC (s.pc + BitVec.ofInt 64 off) else s.advancePC := ⟨_, rfl⟩
    obtain ⟨cond, hev⟩ := hev
    rw [hev]
    split
    · exact regStep_safe h (RegStep.none rfl rfl rfl rfl) (pc_target hL hacc.1) (writeOk_xzr L _)
    · exact regStep_safe h (RegStep.none rfl rfl rfl rfl) (pc_next hL hacc.2) (writeOk_xzr L _)
  | b off =>
    simp only [accepts, decide_eq_true_eq] at hacc
    exact regStep_safe h (RegStep.none rfl rfl rfl rfl) (pc_target hL hacc) (writeOk_xzr L _)
  | bl off =>
    simp only [accepts, Bool.and_eq_true, decide_eq_true_eq] at hacc
    exact regStep_safe h (d := LR) (v := s.pc + 4#64) ⟨rfl, rfl, rfl, rfl⟩ (pc_target hL hacc.1)
      (Or.inr (Or.inr ⟨Or.inr rfl, pc_next hL hacc.2⟩))
  | bcond c cc off =>
    simp only [accepts, Bool.and_eq_true, decide_eq_true_eq] at hacc
    have hev : prog.evalInst (.bCond cc (BitVec.ofInt 64 off)) s =
        if Arm64.ConditionHolds cc s.pstate then s.setPC (s.pc + BitVec.ofInt 64 off)
        else s.advancePC := rfl
    rw [hev]
    split
    · exact regStep_safe h (RegStep.none rfl rfl rfl rfl) (pc_target hL hacc.1) (writeOk_xzr L _)
    · exact regStep_safe h (RegStep.none rfl rfl rfl rfl) (pc_next hL hacc.2) (writeOk_xzr L _)
  | cbz rw c nz t off =>
    simp only [accepts, Bool.and_eq_true, decide_eq_true_eq] at hacc
    have hev : ∃ cond : Bool, prog.evalInst (.cbz rw nz (xreg t) (BitVec.ofInt 64 off)) s =
        if cond then s.setPC (s.pc + BitVec.ofInt 64 off) else s.advancePC := ⟨_, rfl⟩
    obtain ⟨cond, hev⟩ := hev
    rw [hev]
    split
    · exact regStep_safe h (RegStep.none rfl rfl rfl rfl) (pc_target hL hacc.1) (writeOk_xzr L _)
    · exact regStep_safe h (RegStep.none rfl rfl rfl rfl) (pc_next hL hacc.2) (writeOk_xzr L _)
  | br r =>
    simp only [accepts, Bool.or_eq_true, beq_iff_eq] at hacc
    refine regStep_safe h (pc' := s.readReg64 (xreg r)) (RegStep.none rfl rfl rfl rfl) ?_
      (writeOk_xzr L _)
    rcases hacc with rfl | rfl
    · rw [readReg64_xreg s (by decide)]; exact h.rt
    · rw [readReg64_xreg s (by decide)]; exact h.lr
  | blr r =>
    simp only [accepts, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hacc
    refine regStep_safe h (d := LR) (v := s.pc + 4#64) (pc' := s.readReg64 (xreg r))
      ⟨rfl, rfl, rfl, rfl⟩ ?_ (Or.inr (Or.inr ⟨Or.inr rfl, pc_next hL hacc.2⟩))
    rcases hacc.1 with rfl | rfl
    · rw [readReg64_xreg s (by decide)]; exact h.rt
    · rw [readReg64_xreg s (by decide)]; exact h.lr
  | ret =>
    refine regStep_safe h (pc' := s.readReg64 (xreg LR)) (RegStep.none rfl rfl rfl rfl) ?_
      (writeOk_xzr L _)
    rw [readReg64_xreg s (by decide)]; exact h.lr
  | vec c d a b j hf hq =>
    simp only [accepts, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hacc
    obtain ⟨v, hstep⟩ := alu_regStep prog s (reserved_false hacc.1).2.2.2.2.2.2.2 (.vec c d a b j hf hq)
    exact regStep_safe h hstep (pc_next hL hacc.2) (Or.inl hacc.1)

/-! ## One step -/

/-- The engine does not decode the zero word. -/
theorem decode_zero : Arm64.decode 0#32 = none := by decide

/-- From a state that satisfies the invariant, at a pc that is not a hooked
entry point and where the word is an accepted one: the engine fetches an
instruction that an accepted rule instruction stands for, or it fetches
nothing, because it does not decode the word. -/
theorem fetch_ok {L : Layout} (hL : Fits L) (prog : Program) {s : State} (h : Inv prog L s)
    (hx : prog.externAt? s.pc = none)
    (hw : acceptsWord L s.pc.toNat (s.mem.read32 s.pc) = true) :
    prog.fetchMem s.mem s.pc = none ∨
      ∃ i j, accepts L s.pc.toNat i = true ∧ Rep i j ∧ prog.fetchMem s.mem s.pc = some j := by
  have hexec : s.mem.canExec s.pc 4 = true := by
    refine (allPerm_iff s.mem _ s.pc 4).mpr fun k hk => ?_
    rw [h.mem.code _ (inCode_add hL h.pc hk)]; rfl
  have hal : s.pc.toNat % 4 = 0 := h.pc.2.2
  have hfetch : prog.fetchMem s.mem s.pc = Arm64.decode (s.mem.read32 s.pc) := by
    simp only [Program.fetchMem, hx, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, hal,
      ne_eq, not_true_eq_false, hexec, Bool.not_true]
  rcases acceptsWord_agree hw with hn | ⟨i, j, -, hacc, hj, hr⟩
  · exact Or.inl (hfetch.trans hn)
  · exact Or.inr ⟨i, j, hacc, hr, hfetch.trans hj⟩

/-- Safety of one step of the tenant. From a state that satisfies the
invariant, at a pc that is not a hooked entry point, a step of the engine
keeps the invariant and is confined: memory and permissions outside the
tenant's region, `x18` and `sp` are as they were. The step may end the run
(a fault on the guard zone or on memory of the region that is not mapped
sets the status to an exception, and a word that the machine does not
decode, such as the zero word, halts it); the invariant does not mention
the status and holds in that state too. -/
theorem step_exec_safe {L : Layout} (hL : Fits L) {prog : Program} {s s' : State} (h : Inv prog L s)
    (hx : prog.externAt? s.pc = none) (hs : Step prog s s') : Inv prog L s' ∧ Confined L s s' := by
  cases hs with
  | exec h_run h_fetch =>
    rcases h.code s.pc h.pc hx with hw | hz
    · rcases fetch_ok hL prog h hx hw with hnone | ⟨i, j, hacc, hr, hj⟩
      · rw [hnone] at h_fetch
        cases h_fetch
      · rw [hj] at h_fetch
        cases h_fetch
        exact exec_safe hL prog h hacc hr
    · -- A zero word: there is nothing to execute.
      have hnone : prog.fetchMem s.mem s.pc = none := by
        simp only [Program.fetchMem, hz, decode_zero, ite_self]
      rw [hnone] at h_fetch
      cases h_fetch
  | halt_unmapped h_run h_fetch h_ext => exact status_safe h _
  | extern h_run h_ext h_keep h_symtab => rw [hx] at h_ext; cases h_ext
  | extern_fault h_run h_ext h_nkeep => rw [hx] at h_ext; cases h_ext

end SfiArm64
