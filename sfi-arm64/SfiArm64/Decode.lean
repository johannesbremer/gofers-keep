/-
  Decoder agreement: every word on the whitelist of `Sfi.decode` is decoded
  by the engine's `Arm64.decode` to the instruction the whitelist entry
  stands for.

  `Rep i j` says that the engine instruction `j` is one of those the rule
  instruction `i` stands for. There is one lemma per whitelist entry, with
  the exact engine instruction, and the combined theorem `decode_agree`.

  A floating-point or vector instruction stands for the engine instructions
  that are `VecFrame` steps (`Vector.lean`): it is known by what it does, not
  by its name.
-/
import SfiArm64.Vector

open Sfi

namespace SfiArm64

/-! ## What a rule instruction stands for -/

/-- The engine's register for a register of the rules: `x0` to `x30`, 31 for
`sp`, and `Sfi.XZR` (or anything above) for the zero register. -/
def xreg (r : Sfi.Reg) : Arm64.Reg :=
  if r < 31 then .gpr (BitVec.ofNat 5 r) else if r = 31 then .sp else .xzr

/-- The engine's addressing mode for an addressing mode of the rules. -/
def xmode : Sfi.Mode → Arm64.AddrMode
  | .imm b off => .Offset (xreg b) (BitVec.ofNat 64 off)
  | .uxtw b n => .RegOffset (xreg b) (xreg n) .UXTW 0

/-- The engine instructions that a rule instruction stands for. A rule
instruction forgets what the rules do not depend on (the size of a load, the
operation of an arithmetic instruction, the condition of a branch), so it
stands for several engine instructions. `svc`, `dc cvau`, `ic ivau` and `isb`
stand for none: `Sfi.decode` never produces them. -/
inductive Rep : Sfi.Instr → Arm64.Instr → Prop where
  | ldr (rw : Arm64.RegWidth) (sz : Arm64.MemWidth) (t : Sfi.Reg) (m : Sfi.Mode) :
      Rep (.ldr t m) (.ldr rw sz false (xreg t) (xmode m))
  | str (sz : Arm64.MemWidth) (t : Sfi.Reg) (m : Sfi.Mode) :
      Rep (.str t m) (.str sz (xreg t) (xmode m))
  | addUxtw (d b n : Sfi.Reg) (sh : Nat) :
      Rep (.addUxtw d b n sh) (.addSubExt .W64 .ADD (xreg d) (xreg b) (xreg n) .UXTW sh)
  | mov (d n : Sfi.Reg) :
      Rep (.mov d n) (.logicalShift .W64 .ORR (xreg d) .xzr (xreg n) .LSL 0)
  | logical (rw : Arm64.RegWidth) (c : Nat) (op : Arm64.LogicalOp) (d a b : Sfi.Reg)
      (sh : Arm64.ShiftType) (amt : Nat) :
      Rep (.alu c d a b) (.logicalShift rw op (xreg d) (xreg a) (xreg b) sh amt)
  | addSubShift (rw : Arm64.RegWidth) (c : Nat) (op : Arm64.AddSubOp) (d a b : Sfi.Reg)
      (sh : Arm64.ShiftType) (amt : Nat) :
      Rep (.alu c d a b) (.addSubShift rw op (xreg d) (xreg a) (xreg b) sh amt)
  | addSubImm (rw : Arm64.RegWidth) (c : Nat) (op : Arm64.AddSubOp) (d n : Sfi.Reg)
      (imm : BitVec 12) (sh : Bool) :
      Rep (.alu c d n n) (.addSubImm rw op (xreg d) (xreg n) imm sh)
  | moveWide (rw : Arm64.RegWidth) (c : Nat) (op : Arm64.MoveWideOp) (d : Sfi.Reg)
      (imm : BitVec 16) (hw : Nat) :
      Rep (.alu c d d d) (.moveWide rw op (xreg d) imm hw)
  | logicalImm (rw : Arm64.RegWidth) (c : Nat) (op : Arm64.LogicalOp) (d n : Sfi.Reg)
      (mask : BitVec 64) :
      Rep (.alu c d n n) (.logicalImm rw op (xreg d) (xreg n) mask)
  | bitfield (rw : Arm64.RegWidth) (c : Nat) (op : Arm64.BitfieldOp) (d n : Sfi.Reg)
      (immr imms : Nat) :
      Rep (.alu c d n n) (.bitfield rw op (xreg d) (xreg n) immr imms)
  | condSelect (rw : Arm64.RegWidth) (c : Nat) (op : Arm64.CondSelectOp) (d a b : Sfi.Reg)
      (cond : Arm64.CondCode) :
      Rep (.alu c d a b) (.condSelect rw op (xreg d) (xreg a) (xreg b) cond)
  | dataProc3 (rw : Arm64.RegWidth) (c : Nat) (op : Arm64.DataProc3Op) (d a b : Sfi.Reg)
      (ra : Arm64.Reg) :
      Rep (.alu c d a b) (.dataProc3 rw op (xreg d) (xreg a) (xreg b) ra)
  | addSubExt (rw : Arm64.RegWidth) (c : Nat) (op : Arm64.AddSubOp) (d n m : Sfi.Reg)
      (ext : Arm64.ExtendType) (amt : Nat) :
      Rep (.alu c d n m) (.addSubExt rw op (xreg d) (xreg n) (xreg m) ext amt)
  | addSubCarry (rw : Arm64.RegWidth) (c : Nat) (op : Arm64.AddSubOp) (d a b : Sfi.Reg) :
      Rep (.alu c d a b) (.addSubCarry rw op (xreg d) (xreg a) (xreg b))
  | condCompareImm (rw : Arm64.RegWidth) (c : Nat) (isSub : Bool) (n : Sfi.Reg)
      (imm : BitVec 5) (nzcv : BitVec 4) (cond : Arm64.CondCode) :
      Rep (.alu c XZR n n) (.condCompareImm rw isSub (xreg n) imm nzcv cond)
  | condCompareReg (rw : Arm64.RegWidth) (c : Nat) (isSub : Bool) (n : Sfi.Reg)
      (m : Arm64.Reg) (nzcv : BitVec 4) (cond : Arm64.CondCode) :
      Rep (.alu c XZR n n) (.condCompareReg rw isSub (xreg n) m nzcv cond)
  | extr (rw : Arm64.RegWidth) (c : Nat) (d a b : Sfi.Reg) (lsb : Nat) :
      Rep (.alu c d a b) (.extr rw (xreg d) (xreg a) (xreg b) lsb)
  | dataProc1 (rw : Arm64.RegWidth) (c : Nat) (op : Arm64.DataProc1Op) (d n : Sfi.Reg) :
      Rep (.alu c d n n) (.dataProc1 rw op (xreg d) (xreg n))
  | dataProc2 (rw : Arm64.RegWidth) (c : Nat) (op : Arm64.DataProc2Op) (d a b : Sfi.Reg) :
      Rep (.alu c d a b) (.dataProc2 rw op (xreg d) (xreg a) (xreg b))
  | mrsFlags (c : Nat) (d : Sfi.Reg) : Rep (.alu c d XZR XZR) (.sysReg true 0x5a10#15 (xreg d))
  | msrFlags (c : Nat) (n : Sfi.Reg) : Rep (.alu c XZR n n) (.sysReg false 0x5a10#15 (xreg n))
  | tbz (rw : Arm64.RegWidth) (c : Nat) (nz : Bool) (t : Sfi.Reg) (bit : Nat) (off : Int) :
      Rep (.bcond c off) (.tbz rw nz (xreg t) bit (BitVec.ofInt 64 off))
  | b (off : Int) : Rep (.b off) (.b (BitVec.ofInt 64 off))
  | bl (off : Int) : Rep (.bl off) (.bl (BitVec.ofInt 64 off))
  | bcond (c : Nat) (cc : Arm64.CondCode) (off : Int) :
      Rep (.bcond c off) (.bCond cc (BitVec.ofInt 64 off))
  | cbz (rw : Arm64.RegWidth) (c : Nat) (nz : Bool) (t : Sfi.Reg) (off : Int) :
      Rep (.bcond c off) (.cbz rw nz (xreg t) (BitVec.ofInt 64 off))
  | br (r : Sfi.Reg) : Rep (.br r) (.br (xreg r))
  | blr (r : Sfi.Reg) : Rep (.blr r) (.blr (xreg r))
  | ret : Rep .ret (.ret (xreg LR))
  /-- A floating-point or vector instruction: every step of the engine on
  it leaves the general-purpose registers but `d`, `sp` and memory as they
  were, and moves on; and what it does does not depend on memory
  (`Quiet`). -/
  | vec (c : Nat) (d a b : Sfi.Reg) (j : Arm64.Instr)
      (h : ∀ (prog : Arm64.Program) (s : Arm64.State), VecFrame d s (prog.evalInst j s))
      (hq : Quiet j) :
      Rep (.alu c d a b) j

/-! ## Fields -/

/-- The engine's two readings of a five-bit register field. -/
theorem reg5 (x : BitVec 5) :
    Arm64.Reg.fromZRBits x = xreg (if x.toNat = 31 then XZR else x.toNat) ∧
    (x.toNat ≠ 31 → Arm64.Reg.fromSPBits x = xreg x.toNat) := by
  have hlt : x.toNat < 32 := BitVec.isLt _
  unfold Arm64.Reg.fromZRBits Arm64.Reg.fromSPBits xreg
  by_cases h : x.toNat = 31
  · have : x = 31#5 := BitVec.eq_of_toNat_eq (by simpa using h)
    subst this
    simp [XZR]
  · have h1 : (x == 31#5) = false := by
      apply Bool.eq_false_iff.mpr
      intro hc
      exact h (by simpa using congrArg BitVec.toNat (beq_iff_eq.mp hc))
    have h2 : x.toNat < 31 := by omega
    simp only [h, h1, h2, ↓reduceIte, BitVec.ofNat_toNat, BitVec.setWidth_eq, Bool.false_eq_true,
      ne_eq, not_false_eq_true, forall_const, and_self]

/-- A register field in which 31 means the zero register. -/
theorem fromZR_eq (w : Word) (lo : Nat) :
    Arm64.Reg.fromZRBits (w.extractLsb' lo 5) = xreg (regZr w lo) :=
  (reg5 _).1

/-- A register field in which 31 means `sp`, when it is not 31. -/
theorem fromSP_eq {w : Word} {lo : Nat} {r : Sfi.Reg} (h : regSp w lo = some r) :
    Arm64.Reg.fromSPBits (w.extractLsb' lo 5) = xreg r := by
  unfold regSp fld at h
  by_cases h31 : (w.extractLsb' lo 5).toNat = 31
  · simp only [h31, ↓reduceIte] at h; cases h
  · simp only [h31, ↓reduceIte] at h
    cases h
    exact (reg5 _).2 h31

/-- A branch offset: the engine's sign-extended field, shifted, is the
integer offset in bytes. -/
theorem brOff_eq (w : Word) (lo len : Nat) :
    (w.extractLsb' lo len).signExtend 64 <<< 2 = BitVec.ofInt 64 (brOff w lo len) := by
  unfold brOff
  rw [BitVec.ofInt_mul, BitVec.shiftLeft_eq_mul_twoPow]
  rfl

/-- The offset of a load or store: the engine's zero-extended field, shifted
by the access size. -/
theorem immOff_eq (w : Word) (k : Nat) (hk : k < 4) :
    (w.extractLsb' 10 12).zeroExtend 64 <<< k = BitVec.ofNat 64 (fld w 10 12 * 2 ^ k) := by
  apply BitVec.eq_of_toNat_eq
  have hlt : (w.extractLsb' 10 12).toNat < 4096 := BitVec.isLt _
  unfold fld
  have hk' : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
  rcases hk' with rfl | rfl | rfl | rfl <;>
    simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq] <;> omega

/-! ## One lemma per whitelist entry

Each proof walks down the engine's decoder: the mask of the whitelist entry
refutes every earlier branch and confirms the one that is taken. -/

/-- Take the engine's decoder to the branch for a word that matches the
pattern in `h`, using the extra rewrite rules given. -/
syntax "decode_branch " ident (" with " Lean.Parser.Tactic.simpLemma,+)? : tactic
macro_rules
  | `(tactic| decode_branch $h:ident) => `(tactic| decode_branch $h with fromZR_eq)
  | `(tactic| decode_branch $h:ident with $ls,*) => `(tactic| (
      have kf := mask_ne $h
      have kt := mask_eq $h
      have kc := mask_ne_const $h
      have kb := mask_bit $h
      have kl := mask_fld $h
      unfold Arm64.decode
      simp (disch := decide) only [kf, kt, kc, kb, kl, $ls,*, Bool.false_eq_true, ↓reduceIte,
        Bool.false_and, Bool.not_true, Bool.not_false, Bool.or_false, Bool.false_or,
        fromZR_eq, brOff_eq]))

/-- The engine's operation enums and small matches, for closing a branch. -/
macro "decode_close" : tactic => `(tactic|
  simp +decide [fld, Arm64.RegWidth.ofBool, Arm64.AddSubOp.ofBits,
    Arm64.AddSubOp.setsFlags, Arm64.ExtendType.ofBits, Arm64.LogicalOp.ofBits,
    Arm64.ShiftType.ofBits, Arm64.MemWidth.ofBits, Arm64.mkLoadStoreInst,
    Arm64.Reg.fromZRBits, xreg, LR])

/-- `add xd, xn, wm, uxtw #sh` -/
theorem decode_addUxtw {w : Word} {d n : Sfi.Reg} (h : w &&& 0xFFE0E000#32 = 0x8B204000#32)
    (hd : regSp w 0 = some d) (hn : regSp w 5 = some n) (hsh : fld w 10 3 ≤ 4) :
    Arm64.decode w =
      some (.addSubExt .W64 .ADD (xreg d) (xreg n) (xreg (regZr w 16)) .UXTW (fld w 10 3)) := by
  decode_branch h with fromSP_eq hd, fromSP_eq hn
  have hsh' : ¬ (w.extractLsb' 10 3).toNat > 4 := by unfold fld at hsh; omega
  simp only [hsh', ↓reduceIte]
  decode_close

/-- The engine's access size for the size field of a load or store. -/
def memWidth (k : Nat) : Arm64.MemWidth :=
  if k = 0 then .B8 else if k = 1 then .H16 else if k = 2 then .W32 else .X64

/-- The engine's register width for a zero-extending load of that size. -/
def loadWidth (k : Nat) : Arm64.RegWidth := if k = 3 then .W64 else .W32

/-- `str (any size) xt, [xn, #off]` -/
theorem decode_strImm {w : Word} {b : Sfi.Reg} (h : w &&& 0x3F000000#32 = 0x39000000#32)
    (hb : regSp w 5 = some b) (hopc : fld w 22 2 = 0) :
    Arm64.decode w =
      some (.str (memWidth (fld w 30 2)) (xreg (regZr w 0))
        (xmode (.imm b (fld w 10 12 * 2 ^ fld w 30 2)))) := by
  have ho := fld_eq hopc
  have hsz : fld w 30 2 < 4 := BitVec.isLt _
  decode_branch h with fld_ne ho, fromSP_eq hb
  unfold fld at hopc hsz
  unfold xmode fld
  rw [hopc]
  generalize (w.extractLsb' 30 2).toNat = k at hsz ⊢
  rw [immOff_eq w k hsz]
  unfold fld
  have hk : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
  rcases hk with rfl | rfl | rfl | rfl <;> simp [Arm64.mkLoadStoreInst, memWidth]

/-- `ldr (any size, zero-extending) xt, [xn, #off]` -/
theorem decode_ldrImm {w : Word} {b : Sfi.Reg} (h : w &&& 0x3F000000#32 = 0x39000000#32)
    (hb : regSp w 5 = some b) (hopc : fld w 22 2 = 1) :
    Arm64.decode w =
      some (.ldr (loadWidth (fld w 30 2)) (memWidth (fld w 30 2)) false (xreg (regZr w 0))
        (xmode (.imm b (fld w 10 12 * 2 ^ fld w 30 2)))) := by
  have ho := fld_eq hopc
  have hsz : fld w 30 2 < 4 := BitVec.isLt _
  decode_branch h with fld_ne ho, fromSP_eq hb
  unfold fld at hopc hsz
  unfold xmode fld
  rw [hopc]
  generalize (w.extractLsb' 30 2).toNat = k at hsz ⊢
  rw [immOff_eq w k hsz]
  unfold fld
  have hk : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
  rcases hk with rfl | rfl | rfl | rfl <;>
    simp [Arm64.mkLoadStoreInst, memWidth, loadWidth]

/-- `str (any size) xt, [xn, wm, uxtw]` -/
theorem decode_strUxtw {w : Word} {b : Sfi.Reg} (h : w &&& 0x3F20FC00#32 = 0x38204800#32)
    (hb : regSp w 5 = some b) (hopc : fld w 22 2 = 0) :
    Arm64.decode w =
      some (.str (memWidth (fld w 30 2)) (xreg (regZr w 0)) (xmode (.uxtw b (regZr w 16)))) := by
  have ho := fld_eq hopc
  have hsz : fld w 30 2 < 4 := BitVec.isLt _
  decode_branch h with fld_ne ho, fromSP_eq hb
  unfold fld at hopc hsz
  unfold xmode fld
  rw [hopc]
  generalize (w.extractLsb' 30 2).toNat = k at hsz ⊢
  have hk : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
  rcases hk with rfl | rfl | rfl | rfl <;>
    simp +decide [Arm64.mkLoadStoreInst, memWidth, Arm64.ExtendType.ofBits]

/-- `ldr (any size, zero-extending) xt, [xn, wm, uxtw]` -/
theorem decode_ldrUxtw {w : Word} {b : Sfi.Reg} (h : w &&& 0x3F20FC00#32 = 0x38204800#32)
    (hb : regSp w 5 = some b) (hopc : fld w 22 2 = 1) :
    Arm64.decode w =
      some (.ldr (loadWidth (fld w 30 2)) (memWidth (fld w 30 2)) false (xreg (regZr w 0))
        (xmode (.uxtw b (regZr w 16)))) := by
  have ho := fld_eq hopc
  have hsz : fld w 30 2 < 4 := BitVec.isLt _
  decode_branch h with fld_ne ho, fromSP_eq hb
  unfold fld at hopc hsz
  unfold xmode fld
  rw [hopc]
  generalize (w.extractLsb' 30 2).toNat = k at hsz ⊢
  have hk : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
  rcases hk with rfl | rfl | rfl | rfl <;>
    simp +decide [Arm64.mkLoadStoreInst, memWidth, loadWidth, Arm64.ExtendType.ofBits]

/-- `mov xd, xm`, which is `orr xd, xzr, xm` -/
theorem decode_mov {w : Word} (h : w &&& 0xFFE0FFE0#32 = 0xAA0003E0#32) :
    Arm64.decode w =
      some (.logicalShift .W64 .ORR (xreg (regZr w 0)) .xzr (xreg (regZr w 16)) .LSL 0) := by
  decode_branch h
  decode_close

/-- `and/bic/orr/orn/eor/eon/ands/bics xd, xn, xm, shift #amount` -/
theorem decode_logical {w : Word} (h : w &&& 0x9F000000#32 = 0x8A000000#32) :
    Arm64.decode w =
      some (.logicalShift .W64 (Arm64.LogicalOp.ofBits (w.extractLsb' 29 2) (w.getLsbD 21))
        (xreg (regZr w 0)) (xreg (regZr w 5)) (xreg (regZr w 16))
        (Arm64.ShiftType.ofBits (w.extractLsb' 22 2)) (fld w 10 6)) := by
  decode_branch h
  decode_close

/-- `add/adds/sub/subs xd, xn, xm, shift #amount` -/
theorem decode_addSubShift {w : Word} (h : w &&& 0x9F200000#32 = 0x8B000000#32)
    (hsh : fld w 22 2 ≠ 3) :
    Arm64.decode w =
      some (.addSubShift .W64 (Arm64.AddSubOp.ofBits (w.getLsbD 30) (w.getLsbD 29))
        (xreg (regZr w 0)) (xreg (regZr w 5)) (xreg (regZr w 16))
        (Arm64.ShiftType.ofBits (w.extractLsb' 22 2)) (fld w 10 6)) := by
  decode_branch h
  have hsh' : (w.extractLsb' 22 2 == 3#2) = false := by
    apply Bool.eq_false_iff.mpr
    intro hc
    exact hsh (by rw [fld, beq_iff_eq.mp hc]; rfl)
  rw [hsh']
  decode_close

/-- `adds/subs xd, xn, #imm` -/
theorem decode_addSubImmS {w : Word} {n : Sfi.Reg} (h : w &&& 0x9F800000#32 = 0x91000000#32)
    (hn : regSp w 5 = some n) (hs : fld w 29 1 = 1) :
    Arm64.decode w =
      some (.addSubImm .W64 (Arm64.AddSubOp.ofBits (w.getLsbD 30) true) (xreg (regZr w 0)) (xreg n)
        (w.extractLsb' 10 12) (w.getLsbD 22)) := by
  have hb : w.getLsbD 29 = true := by rw [fld_bit, hs]; rfl
  decode_branch h with fromSP_eq hn, hb
  cases w.getLsbD 30 <;> decode_close

/-- `add/sub xd, xn, #imm` -/
theorem decode_addSubImm {w : Word} {d n : Sfi.Reg} (h : w &&& 0x9F800000#32 = 0x91000000#32)
    (hn : regSp w 5 = some n) (hs : fld w 29 1 ≠ 1) (hd : regSp w 0 = some d) :
    Arm64.decode w =
      some (.addSubImm .W64 (Arm64.AddSubOp.ofBits (w.getLsbD 30) false) (xreg d) (xreg n)
        (w.extractLsb' 10 12) (w.getLsbD 22)) := by
  have hb : w.getLsbD 29 = false := by rw [fld_bit]; exact decide_eq_false hs
  decode_branch h with fromSP_eq hn, fromSP_eq hd, hb
  cases w.getLsbD 30 <;> decode_close

/-- The engine's operation for the `opc` field of a move-wide instruction. -/
def moveWideOp (k : Nat) : Arm64.MoveWideOp :=
  if k = 0 then .MOVN else if k = 2 then .MOVZ else .MOVK

/-- `movn/movz/movk xd, #imm16, lsl #shift` -/
theorem decode_moveWide {w : Word} (h : w &&& 0x9F800000#32 = 0x92800000#32)
    (hopc : fld w 29 2 ≠ 1) :
    Arm64.decode w =
      some (.moveWide .W64 (moveWideOp (fld w 29 2)) (xreg (regZr w 0)) (w.extractLsb' 5 16)
        (fld w 21 2 * 16)) := by
  have hlt : fld w 29 2 < 4 := BitVec.isLt _
  decode_branch h
  unfold fld at hopc hlt ⊢
  generalize (w.extractLsb' 29 2).toNat = k at hopc hlt ⊢
  have hk : k = 0 ∨ k = 2 ∨ k = 3 := by omega
  rcases hk with rfl | rfl | rfl <;> simp [moveWideOp, Arm64.RegWidth.ofBool]

/-- `b` -/
theorem decode_b {w : Word} (h : w &&& 0xFC000000#32 = 0x14000000#32) :
    Arm64.decode w = some (.b (BitVec.ofInt 64 (brOff w 0 26))) := by
  decode_branch h
  decode_close

/-- `bl` -/
theorem decode_bl {w : Word} (h : w &&& 0xFC000000#32 = 0x94000000#32) :
    Arm64.decode w = some (.bl (BitVec.ofInt 64 (brOff w 0 26))) := by
  decode_branch h
  decode_close

/-- `b.cond` -/
theorem decode_bcond {w : Word} (h : w &&& 0xFF000010#32 = 0x54000000#32) :
    Arm64.decode w =
      some (.bCond (Arm64.CondCode.ofBits (w.extractLsb' 0 4)) (BitVec.ofInt 64 (brOff w 5 19))) := by
  decode_branch h

/-- `cbz/cbnz xt` -/
theorem decode_cbz {w : Word} (h : w &&& 0xFE000000#32 = 0xB4000000#32) :
    Arm64.decode w =
      some (.cbz .W64 (w.getLsbD 24) (xreg (regZr w 0)) (BitVec.ofInt 64 (brOff w 5 19))) := by
  decode_branch h
  decode_close

/-- `br xn` -/
theorem decode_br {w : Word} (h : w &&& 0xFFFFFC1F#32 = 0xD61F0000#32) :
    Arm64.decode w = some (.br (xreg (regZr w 5))) := by
  decode_branch h
  decode_close

/-- `blr xn` -/
theorem decode_blr {w : Word} (h : w &&& 0xFFFFFC1F#32 = 0xD63F0000#32) :
    Arm64.decode w = some (.blr (xreg (regZr w 5))) := by
  decode_branch h
  decode_close

/-- `ret`, through `x30` -/
theorem decode_ret : Arm64.decode 0xD65F03C0#32 = some (.ret (xreg LR)) := by
  decide

/-! ## The 32-bit forms -/

/-- `and/bic/orr/orn/eor/eon/ands/bics wd, wn, wm, shift #amount` -/
theorem decode_logical32 {w : Word} (h : w &&& 0x9F000000#32 = 0x0A000000#32)
    (hamt : fld w 10 6 < 32) :
    Arm64.decode w =
      some (.logicalShift .W32 (Arm64.LogicalOp.ofBits (w.extractLsb' 29 2) (w.getLsbD 21))
        (xreg (regZr w 0)) (xreg (regZr w 5)) (xreg (regZr w 16))
        (Arm64.ShiftType.ofBits (w.extractLsb' 22 2)) (fld w 10 6)) := by
  decode_branch h
  have hamt' : ¬ (w.extractLsb' 10 6).toNat ≥ 32 := by unfold fld at hamt; omega
  simp only [hamt', decide_false, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
  decode_close

/-- `add/adds/sub/subs wd, wn, wm, shift #amount` -/
theorem decode_addSubShift32 {w : Word} (h : w &&& 0x9F200000#32 = 0x0B000000#32)
    (hsh : fld w 22 2 ≠ 3) (hamt : fld w 10 6 < 32) :
    Arm64.decode w =
      some (.addSubShift .W32 (Arm64.AddSubOp.ofBits (w.getLsbD 30) (w.getLsbD 29))
        (xreg (regZr w 0)) (xreg (regZr w 5)) (xreg (regZr w 16))
        (Arm64.ShiftType.ofBits (w.extractLsb' 22 2)) (fld w 10 6)) := by
  decode_branch h
  have hsh' : (w.extractLsb' 22 2 == 3#2) = false := by
    apply Bool.eq_false_iff.mpr
    intro hc
    exact hsh (by rw [fld, beq_iff_eq.mp hc]; rfl)
  rw [hsh']
  have hamt' : ¬ (w.extractLsb' 10 6).toNat ≥ 32 := by unfold fld at hamt; omega
  simp only [hamt', decide_false, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
  decode_close

/-- `adds/subs wd, wn, #imm` -/
theorem decode_addSubImmS32 {w : Word} {n : Sfi.Reg} (h : w &&& 0x9F800000#32 = 0x11000000#32)
    (hn : regSp w 5 = some n) (hs : fld w 29 1 = 1) :
    Arm64.decode w =
      some (.addSubImm .W32 (Arm64.AddSubOp.ofBits (w.getLsbD 30) true) (xreg (regZr w 0)) (xreg n)
        (w.extractLsb' 10 12) (w.getLsbD 22)) := by
  have hb : w.getLsbD 29 = true := by rw [fld_bit, hs]; rfl
  decode_branch h with fromSP_eq hn, hb
  cases w.getLsbD 30 <;> decode_close

/-- `add/sub wd, wn, #imm` -/
theorem decode_addSubImm32 {w : Word} {d n : Sfi.Reg} (h : w &&& 0x9F800000#32 = 0x11000000#32)
    (hn : regSp w 5 = some n) (hs : fld w 29 1 ≠ 1) (hd : regSp w 0 = some d) :
    Arm64.decode w =
      some (.addSubImm .W32 (Arm64.AddSubOp.ofBits (w.getLsbD 30) false) (xreg d) (xreg n)
        (w.extractLsb' 10 12) (w.getLsbD 22)) := by
  have hb : w.getLsbD 29 = false := by rw [fld_bit]; exact decide_eq_false hs
  decode_branch h with fromSP_eq hn, fromSP_eq hd, hb
  cases w.getLsbD 30 <;> decode_close

/-- `movn/movz/movk wd, #imm16, lsl #shift` -/
theorem decode_moveWide32 {w : Word} (h : w &&& 0x9F800000#32 = 0x12800000#32)
    (hopc : fld w 29 2 ≠ 1) (hhw : fld w 21 2 < 2) :
    Arm64.decode w =
      some (.moveWide .W32 (moveWideOp (fld w 29 2)) (xreg (regZr w 0)) (w.extractLsb' 5 16)
        (fld w 21 2 * 16)) := by
  have hlt : fld w 29 2 < 4 := BitVec.isLt _
  decode_branch h
  have hhw' : ¬ (w.extractLsb' 21 2).toNat ≥ 2 := by unfold fld at hhw; omega
  simp only [hhw', decide_false, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
  unfold fld at hopc hlt ⊢
  generalize (w.extractLsb' 29 2).toNat = k at hopc hlt ⊢
  have hk : k = 0 ∨ k = 2 ∨ k = 3 := by omega
  rcases hk with rfl | rfl | rfl <;> simp [moveWideOp, Arm64.RegWidth.ofBool]

/-- `cbz/cbnz wt` -/
theorem decode_cbz32 {w : Word} (h : w &&& 0xFE000000#32 = 0x34000000#32) :
    Arm64.decode w =
      some (.cbz .W32 (w.getLsbD 24) (xreg (regZr w 0)) (BitVec.ofInt 64 (brOff w 5 19))) := by
  decode_branch h
  decode_close

/-! ## More arithmetic

For logical instructions with an immediate the checker does not repeat
every condition of the instruction set: it does not work out whether the
bit mask exists. So the engine may not decode such a word that the
checker's decoder reads. Then the machine cannot execute it and halts. -/

/-- Close a goal of the form `e = none ∨ ∃ .., e = some ..`, where `e` is a
nest of `if` and `match` whose leaves are `none` or the instruction. -/
macro "decode_leaves" : tactic => `(tactic| (
  repeat' split
  all_goals first
    | exact Or.inl rfl
    | exact Or.inr ⟨_, _, _, _, rfl⟩
    | exact Or.inr ⟨_, _, _, rfl⟩
    | exact Or.inr ⟨_, _, rfl⟩))

/-- `csel/csinc/csinv/csneg` -/
theorem decode_condSelect {w : Word} (h : w &&& 0x3FE00800#32 = 0x1A800000#32) :
    ∃ rw op cond, Arm64.decode w =
      some (.condSelect rw op (xreg (regZr w 0)) (xreg (regZr w 5)) (xreg (regZr w 16)) cond) := by
  refine ⟨Arm64.RegWidth.ofBool (w.getLsbD 31),
    Arm64.CondSelectOp.ofBits (w.getLsbD 30) (w.getLsbD 10),
    Arm64.CondCode.ofBits (w.extractLsb' 12 4), ?_⟩
  decode_branch h

/-- `sbfm/bfm/ubfm`: shifts by a constant, extensions, bit-field moves -/
theorem decode_bitfield {w : Word} (h : w &&& 0x1F800000#32 = 0x13000000#32)
    (hop : fld w 29 2 ≠ 3) (hn : fld w 31 1 = fld w 22 1)
    (h32 : fld w 31 1 = 0 → fld w 16 6 < 32 ∧ fld w 10 6 < 32) :
    ∃ rw op immr imms, Arm64.decode w =
      some (.bitfield rw op (xreg (regZr w 0)) (xreg (regZr w 5)) immr imms) := by
  decode_branch h
  rw [fld_bit w 31, fld_bit w 22]
  have l31 : fld w 31 1 < 2 := BitVec.isLt _
  have l22 : fld w 22 1 < 2 := BitVec.isLt _
  have l29 : fld w 29 2 < 4 := BitVec.isLt _
  unfold fld at *
  generalize (w.extractLsb' 31 1).toNat = s31 at *
  generalize (w.extractLsb' 22 1).toNat = s22 at *
  generalize (w.extractLsb' 29 2).toNat = opc at *
  generalize (w.extractLsb' 16 6).toNat = immr at *
  generalize (w.extractLsb' 10 6).toNat = imms at *
  have c31 : s31 = 0 ∨ s31 = 1 := by omega
  have copc : opc = 0 ∨ opc = 1 ∨ opc = 2 := by omega
  rcases c31 with rfl | rfl <;> rcases copc with rfl | rfl | rfl <;> subst hn
  all_goals first
    | (simp; done)
    | (obtain ⟨hr, hs⟩ := h32 rfl
       simp
       exact ⟨hr, hs⟩)

/-- `and/orr/eor xd, xn, #mask` -/
theorem decode_logicalImm {w : Word} {d : Sfi.Reg} (h : w &&& 0x1F800000#32 = 0x12000000#32)
    (hop : fld w 29 2 ≠ 3) (hd : regSp w 0 = some d) :
    Arm64.decode w = none ∨ ∃ rw op mask, Arm64.decode w =
      some (.logicalImm rw op (xreg d) (xreg (regZr w 5)) mask) := by
  have hop' : (w.extractLsb' 29 2 == 3#2) = false := by
    apply Bool.eq_false_iff.mpr
    intro hc
    exact hop (by rw [fld, beq_iff_eq.mp hc]; rfl)
  decode_branch h with fromSP_eq hd, hop'
  decode_leaves

/-- `ands xd, xn, #mask` -/
theorem decode_logicalImmS {w : Word} (h : w &&& 0x1F800000#32 = 0x12000000#32)
    (hop : fld w 29 2 = 3) :
    Arm64.decode w = none ∨ ∃ rw op mask, Arm64.decode w =
      some (.logicalImm rw op (xreg (regZr w 0)) (xreg (regZr w 5)) mask) := by
  have hop' : (w.extractLsb' 29 2 == 3#2) = true := by
    rw [beq_iff_eq, fld_eq hop]
  decode_branch h with hop'
  decode_leaves

/-- Which words the checker reads and the engine does not: a logical
instruction with an immediate is refused by the engine only when its bit
mask does not exist. -/
theorem decode_logicalImm_none {w : Word} (h : w &&& 0x1F800000#32 = 0x12000000#32)
    (hN : ¬ (fld w 31 1 = 0 ∧ fld w 22 1 = 1)) (hnone : Arm64.decode w = none) :
    Arm64.decodeBitMasks (w.getLsbD 22) (w.extractLsb' 10 6) (w.extractLsb' 16 6) = none := by
  have hb : (!w.getLsbD 31 && w.getLsbD 22) = false := by
    have l31 : fld w 31 1 < 2 := BitVec.isLt _
    have l22 : fld w 22 1 < 2 := BitVec.isLt _
    rw [fld_bit w 31, fld_bit w 22]
    by_cases c : fld w 31 1 = 1
    · simp [c]
    · have c22 : ¬ fld w 22 1 = 1 := by omega
      simp [c22]
  revert hnone
  decode_branch h
  rw [hb]
  simp only [Bool.false_eq_true, ↓reduceIte]
  split
  · intro _; assumption
  · intro hc; cases hc

/-- The rules' test for a bit mask is the engine's. -/
theorem maskOk_valid (n : Bool) (imms immr : BitVec 6) :
    maskOk (bn n) imms.toNat immr.toNat = Arm64.decodeBitMasksValid n imms immr := by
  revert n imms immr
  decide

/-- A word whose fields pass the rules' test has a bit mask in the
engine. -/
theorem mask_exists {w : Word} (h : maskOk (fld w 22 1) (fld w 10 6) (fld w 16 6) = true) :
    Arm64.decodeBitMasks (w.getLsbD 22) (w.extractLsb' 10 6) (w.extractLsb' 16 6) ≠ none := by
  have e : fld w 22 1 = bn (w.getLsbD 22) := fld_bn w 22
  rw [e] at h
  have hv : Arm64.decodeBitMasksValid (w.getLsbD 22) (w.extractLsb' 10 6)
      (w.extractLsb' 16 6) = true := by
    rw [← maskOk_valid]
    exact h
  simp only [Arm64.decodeBitMasks, hv, ↓reduceIte]
  exact fun hc => by cases hc

/-- `madd/msub/smaddl/smsubl/smulh/umaddl/umsubl/umulh` -/
theorem decode_dataProc3 {w : Word} (h : w &&& 0x7F000000#32 = 0x1B000000#32)
    (hv : fld w 21 3 = 0 ∨
      (fld w 31 1 = 1 ∧ (fld w 21 3 = 1 ∨ fld w 21 3 = 5 ∨
        ((fld w 21 3 = 2 ∨ fld w 21 3 = 6) ∧ fld w 15 1 = 0 ∧ fld w 10 5 = 31)))) :
    ∃ rw op ra, Arm64.decode w =
      some (.dataProc3 rw op (xreg (regZr w 0)) (xreg (regZr w 5)) (xreg (regZr w 16)) ra) := by
  decode_branch h
  rw [fld_bit w 31, fld_bit w 15]
  have l31 : fld w 31 1 < 2 := BitVec.isLt _
  have l15 : fld w 15 1 < 2 := BitVec.isLt _
  have l21 : fld w 21 3 < 8 := BitVec.isLt _
  have hra : fld w 10 5 = 31 → w.extractLsb' 10 5 = 31#5 := fun e => fld_eq e
  unfold fld at hv l31 l15 l21 hra ⊢
  generalize (w.extractLsb' 31 1).toNat = s31 at *
  generalize (w.extractLsb' 15 1).toNat = s15 at *
  generalize (w.extractLsb' 21 3).toNat = op at *
  generalize (w.extractLsb' 10 5).toNat = ra at *
  have c31 : s31 = 0 ∨ s31 = 1 := by omega
  have c15 : s15 = 0 ∨ s15 = 1 := by omega
  have cop : op = 0 ∨ op = 1 ∨ op = 2 ∨ op = 3 ∨ op = 4 ∨ op = 5 ∨ op = 6 ∨ op = 7 := by omega
  rcases c31 with rfl | rfl <;> rcases c15 with rfl | rfl <;>
    rcases cop with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first
    | (exfalso; omega)
    | (simp; done)
    | (have e := hra (by omega)
       simp [e]
       done)

/-! ## The rest of the integer arithmetic, and the test of one bit -/

/-- `tbz/tbnz xt, #bit, label` -/
theorem decode_tbz {w : Word} (h : w &&& 0x7E000000#32 = 0x36000000#32) :
    ∃ rw bit, Arm64.decode w =
      some (.tbz rw (w.getLsbD 24) (xreg (regZr w 0)) bit (BitVec.ofInt 64 (brOff w 5 14))) := by
  refine ⟨if w.getLsbD 31 then .W64 else .W32,
    (if w.getLsbD 31 then 32 else 0) + (w.extractLsb' 19 5).toNat, ?_⟩
  decode_branch h

/-- `adc/adcs/sbc/sbcs` -/
theorem decode_addSubCarry {w : Word} (h : w &&& 0x1FE0FC00#32 = 0x1A000000#32) :
    ∃ rw op, Arm64.decode w =
      some (.addSubCarry rw op (xreg (regZr w 0)) (xreg (regZr w 5)) (xreg (regZr w 16))) := by
  refine ⟨Arm64.RegWidth.ofBool (w.getLsbD 31),
    Arm64.AddSubOp.ofBits (w.getLsbD 30) (w.getLsbD 29), ?_⟩
  decode_branch h

/-- `mrs xt, nzcv` -/
theorem decode_mrsFlags {w : Word} (h : w &&& 0xFFFFFFE0#32 = 0xD53B4200#32) :
    Arm64.decode w = some (.sysReg true 0x5a10#15 (xreg (regZr w 0))) := by
  decode_branch h
  decode_close

/-- `msr nzcv, xt` -/
theorem decode_msrFlags {w : Word} (h : w &&& 0xFFFFFFE0#32 = 0xD51B4200#32) :
    Arm64.decode w = some (.sysReg false 0x5a10#15 (xreg (regZr w 0))) := by
  decode_branch h
  decode_close

/-- `ccmp/ccmn` with a register or an immediate -/
theorem decode_condCompare {w : Word} (h : w &&& 0x3FE00410#32 = 0x3A400000#32) :
    (∃ rw isSub imm nzcv cond, Arm64.decode w =
      some (.condCompareImm rw isSub (xreg (regZr w 5)) imm nzcv cond)) ∨
    (∃ rw isSub m nzcv cond, Arm64.decode w =
      some (.condCompareReg rw isSub (xreg (regZr w 5)) m nzcv cond)) := by
  decode_branch h
  split
  · exact Or.inl ⟨_, _, _, _, _, rfl⟩
  · exact Or.inr ⟨_, _, _, _, _, rfl⟩

/-- `adds/subs xd, xn|sp, wm|xm, extend #amount` -/
theorem decode_addSubExtS {w : Word} {n : Sfi.Reg} (h : w &&& 0x1FE00000#32 = 0x0B200000#32)
    (hamt : fld w 10 3 ≤ 4) (hn : regSp w 5 = some n) (hs : fld w 29 1 = 1) :
    ∃ rw op ext, Arm64.decode w =
      some (.addSubExt rw op (xreg (regZr w 0)) (xreg n) (xreg (regZr w 16)) ext (fld w 10 3)) := by
  have hb : w.getLsbD 29 = true := by rw [fld_bit, hs]; rfl
  refine ⟨Arm64.RegWidth.ofBool (w.getLsbD 31), Arm64.AddSubOp.ofBits (w.getLsbD 30) true,
    Arm64.ExtendType.ofBits (w.extractLsb' 13 3), ?_⟩
  decode_branch h with fromSP_eq hn, hb
  have hamt' : ¬ (w.extractLsb' 10 3).toNat > 4 := by unfold fld at hamt; omega
  simp only [hamt', ↓reduceIte]
  cases w.getLsbD 30 <;> decode_close

/-- `add/sub xd|sp, xn|sp, wm|xm, extend #amount` -/
theorem decode_addSubExt {w : Word} {d n : Sfi.Reg} (h : w &&& 0x1FE00000#32 = 0x0B200000#32)
    (hamt : fld w 10 3 ≤ 4) (hn : regSp w 5 = some n) (hs : fld w 29 1 ≠ 1)
    (hd : regSp w 0 = some d) :
    ∃ rw op ext, Arm64.decode w =
      some (.addSubExt rw op (xreg d) (xreg n) (xreg (regZr w 16)) ext (fld w 10 3)) := by
  have hb : w.getLsbD 29 = false := by rw [fld_bit]; exact decide_eq_false hs
  refine ⟨Arm64.RegWidth.ofBool (w.getLsbD 31), Arm64.AddSubOp.ofBits (w.getLsbD 30) false,
    Arm64.ExtendType.ofBits (w.extractLsb' 13 3), ?_⟩
  decode_branch h with fromSP_eq hn, fromSP_eq hd, hb
  have hamt' : ¬ (w.extractLsb' 10 3).toNat > 4 := by unfold fld at hamt; omega
  simp only [hamt', ↓reduceIte]
  cases w.getLsbD 30 <;> decode_close

/-- `extr xd, xn, xm, #lsb`, which includes rotation by a constant -/
theorem decode_extr {w : Word} (h : w &&& 0x7F800000#32 = 0x13800000#32)
    (hn : fld w 31 1 = fld w 22 1) (h21 : fld w 21 1 ≠ 1)
    (h32 : fld w 31 1 = 0 → fld w 10 6 < 32) :
    ∃ rw lsb, Arm64.decode w =
      some (.extr rw (xreg (regZr w 0)) (xreg (regZr w 5)) (xreg (regZr w 16)) lsb) := by
  decode_branch h
  rw [fld_bit w 31, fld_bit w 22, fld_bit w 21]
  have l31 : fld w 31 1 < 2 := BitVec.isLt _
  have l22 : fld w 22 1 < 2 := BitVec.isLt _
  unfold fld at *
  generalize (w.extractLsb' 31 1).toNat = s31 at *
  generalize (w.extractLsb' 22 1).toNat = s22 at *
  generalize (w.extractLsb' 21 1).toNat = s21 at *
  generalize (w.extractLsb' 10 6).toNat = imms at *
  have c31 : s31 = 0 ∨ s31 = 1 := by omega
  rcases c31 with rfl | rfl <;> subst hn
  · have hs := h32 rfl
    have hs' : ¬ imms ≥ 32 := by omega
    simp [h21, hs']
  · simp [h21]

/-- `rbit/rev16/rev32/rev/clz/cls` -/
theorem decode_dataProc1 {w : Word} (h : w &&& 0x7FFF0000#32 = 0x5AC00000#32)
    (hop : fld w 10 6 ≤ 2 ∨ (fld w 10 6 = 3 ∧ fld w 31 1 = 1) ∨ fld w 10 6 = 4 ∨ fld w 10 6 = 5) :
    ∃ rw op, Arm64.decode w = some (.dataProc1 rw op (xreg (regZr w 0)) (xreg (regZr w 5))) := by
  decode_branch h
  rw [fld_bit w 31]
  have l31 : fld w 31 1 < 2 := BitVec.isLt _
  unfold fld at *
  generalize (w.extractLsb' 31 1).toNat = s31 at *
  generalize (w.extractLsb' 10 6).toNat = op at *
  have c31 : s31 = 0 ∨ s31 = 1 := by omega
  have cop : op = 0 ∨ op = 1 ∨ op = 2 ∨ op = 3 ∨ op = 4 ∨ op = 5 := by omega
  rcases c31 with rfl | rfl <;> rcases cop with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first
    | (exfalso; omega)
    | (simp; done)

/-- The upper half of a six-bit field. -/
theorem fld_upper (w : Word) : fld w 13 3 = fld w 10 6 / 8 := by
  unfold fld
  simp only [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
  omega

/-- `udiv/sdiv/lslv/lsrv/asrv/rorv` -/
theorem decode_dataProc2 {w : Word} (h : w &&& 0x7FE00000#32 = 0x1AC00000#32)
    (hop : fld w 10 6 = 2 ∨ fld w 10 6 = 3 ∨ (8 ≤ fld w 10 6 ∧ fld w 10 6 ≤ 11)) :
    ∃ rw op, Arm64.decode w =
      some (.dataProc2 rw op (xreg (regZr w 0)) (xreg (regZr w 5)) (xreg (regZr w 16))) := by
  -- Not a checksum instruction, which the engine looks for first.
  have hu := fld_upper w
  have hcrc : (w &&& 0x7fe0e000#32 == 0x1ac04000#32) = false := by
    have hk : fld w 13 3 = 0 ∨ fld w 13 3 = 1 := by omega
    rcases hk with hk | hk
    · exact fld_ne (fld_eq hk) _ _ (by decide)
    · exact fld_ne (fld_eq hk) _ _ (by decide)
  decode_branch h with hcrc
  unfold fld at hop
  generalize (w.extractLsb' 10 6).toNat = op at *
  have cop : op = 2 ∨ op = 3 ∨ op = 8 ∨ op = 9 ∨ op = 10 ∨ op = 11 := by omega
  rcases cop with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

/-! ## Floating point and vectors

The engine's decoder reads each pattern of `decodeVec` and `decodeFp` as one
kind of instruction, with its fields taken from the word. -/

section
variable {w : Word}

set_option maxHeartbeats 1000000

theorem decode_crc (h : w &&& 0x7FE0E000#32 = 0x1AC04000#32)
    (hs : ((fld w 31 1 == 1) == (fld w 10 2 == 3)) = true) :
    Arm64.decode w = some (.crc32 (w.getLsbD 12) (Arm64.MemWidth.ofBits (w.extractLsb' 10 2))
      (xreg (regZr w 0)) (xreg (regZr w 5)) (xreg (regZr w 16))) := by
  decode_branch h
  have hb : w.getLsbD 31 = (w.extractLsb' 10 2 == 3#2) := by
    rw [fld_bit w 31]
    have l31 : fld w 31 1 < 2 := BitVec.isLt _
    unfold fld at hs l31 ⊢
    generalize (w.extractLsb' 31 1).toNat = b at hs l31 ⊢
    generalize w.extractLsb' 10 2 = z at hs ⊢
    have : b = 0 ∨ b = 1 := by omega
    rcases this with rfl | rfl <;> revert hs <;> revert z <;> decide
  simpa using hb

theorem decode_aes (h : w &&& 0xFFFFCC00#32 = 0x4E284800#32) :
    Arm64.decode w = some (.aes (Arm64.AesOp.ofBits (w.extractLsb' 12 2)) (w.extractLsb' 0 5)
      (w.extractLsb' 5 5)) := by
  decode_branch h

theorem decode_fmov (h : w &&& 0x7F20FC00#32 = 0x1E200000#32) :
    Arm64.decode w = some (.fmovGprVec (w.getLsbD 31) (w.extractLsb' 22 2) (w.extractLsb' 19 2)
      (w.extractLsb' 16 3) (w.extractLsb' 5 5) (w.extractLsb' 0 5)) := by
  decode_branch h

theorem decode_immShift (h : w &&& 0x9F800400#32 = 0x0F000400#32) :
    Arm64.decode w = some (.simdImmShift (w.getLsbD 30) (w.getLsbD 29) (w.extractLsb' 19 4)
      (w.extractLsb' 16 3) (w.extractLsb' 11 5) (w.extractLsb' 5 5) (w.extractLsb' 0 5)) := by
  decode_branch h

theorem decode_tbl (h : w &&& 0xBFE08C00#32 = 0x0E000000#32) :
    Arm64.decode w = some (.simdTbl (w.getLsbD 30) (w.extractLsb' 16 5) (w.extractLsb' 13 2)
      (w.getLsbD 12) (w.extractLsb' 5 5) (w.extractLsb' 0 5)) := by
  decode_branch h

theorem decode_addpScalar (h : w &&& 0xFFFFFC00#32 = 0x5EF1B800#32) :
    Arm64.decode w = some (.simdAddpScalar (w.extractLsb' 5 5) (w.extractLsb' 0 5)) := by
  decode_branch h

theorem decode_dupScalar (h : w &&& 0xFFE0FC00#32 = 0x5E000400#32) (hi : ¬ fld w 16 5 % 16 = 0) :
    Arm64.decode w = some (.simdDupScalar (w.extractLsb' 16 5) (w.extractLsb' 5 5)
      (w.extractLsb' 0 5)) := by
  decode_branch h
  have : (BitVec.extractLsb' 0 4 (w.extractLsb' 16 5) != 0#4) = true := by
    unfold fld at hi
    generalize w.extractLsb' 16 5 = x at hi ⊢
    revert hi; revert x; decide
  simp [this]

theorem decode_insDup (h : w &&& 0x9FE08400#32 = 0x0E000400#32) :
    Arm64.decode w = some (.simdInsDup (w.getLsbD 30) (w.getLsbD 29) (w.extractLsb' 16 5)
      (w.extractLsb' 11 4) (w.extractLsb' 5 5) (w.extractLsb' 0 5)) := by
  decode_branch h

theorem decode_threeSame (h : w &&& 0x9F200400#32 = 0x0E200400#32) :
    Arm64.decode w = some (.simdThreeSame (w.getLsbD 30) (w.getLsbD 29) (w.extractLsb' 22 2)
      (w.extractLsb' 16 5) (w.extractLsb' 11 5) (w.extractLsb' 5 5) (w.extractLsb' 0 5)) := by
  decode_branch h

theorem decode_twoMisc (h : w &&& 0x9F3E0C00#32 = 0x0E200800#32) :
    Arm64.decode w = some (.simdTwoRegMisc (w.getLsbD 30) (w.getLsbD 29) (w.extractLsb' 22 2)
      (w.extractLsb' 12 5) (w.extractLsb' 5 5) (w.extractLsb' 0 5)) := by
  decode_branch h

theorem decode_across (h : w &&& 0x9F3E0C00#32 = 0x0E300800#32) :
    Arm64.decode w = some (.simdAcrossLanes (w.getLsbD 30) (w.getLsbD 29) (w.extractLsb' 22 2)
      (w.extractLsb' 12 5) (w.extractLsb' 5 5) (w.extractLsb' 0 5)) := by
  decode_branch h

theorem decode_permute (h : w &&& 0xBF208C00#32 = 0x0E000800#32) :
    Arm64.decode w = some (.simdPermute (w.getLsbD 30) (w.extractLsb' 22 2) (w.extractLsb' 16 5)
      (w.extractLsb' 12 3) (w.extractLsb' 5 5) (w.extractLsb' 0 5)) := by
  decode_branch h

theorem decode_ext (h : w &&& 0xBFE08400#32 = 0x2E000000#32) :
    Arm64.decode w = some (.simdExt (w.getLsbD 30) (w.extractLsb' 16 5) (w.extractLsb' 11 4)
      (w.extractLsb' 5 5) (w.extractLsb' 0 5)) := by
  decode_branch h

theorem decode_pmull (h : w &&& 0xBF20FC00#32 = 0x0E20E000#32) (hs : fld w 22 2 = 0 ∨ fld w 22 2 = 3) :
    Arm64.decode w = some (.simdPmull (w.getLsbD 30) (w.extractLsb' 22 2 == 3#2) (w.extractLsb' 16 5)
      (w.extractLsb' 5 5) (w.extractLsb' 0 5)) := by
  decode_branch h
  have : (w.extractLsb' 22 2 == 0#2 || w.extractLsb' 22 2 == 3#2) = true := by
    unfold fld at hs
    generalize w.extractLsb' 22 2 = x at hs ⊢
    revert hs; revert x; decide
  simp [this]

theorem decode_threeDiff (h : w &&& 0x9F200C00#32 = 0x0E200000#32)
    (hv : fld w 22 2 ≠ 3 ∧ (fld w 12 4 ≤ 8 ∨ fld w 12 4 = 10 ∨ fld w 12 4 = 12)) :
    Arm64.decode w = some (.simdThreeDiff (w.getLsbD 30) (w.getLsbD 29) (w.extractLsb' 22 2)
      (w.extractLsb' 16 5) (w.extractLsb' 12 4) (w.extractLsb' 5 5) (w.extractLsb' 0 5)) := by
  -- Not `pmull`, which has the opcode 14.
  have hp : (w &&& 0xbf20fc00#32 == 0x0e20e000#32) = false := by
    have h14 : fld w 12 4 ≠ 14 := by omega
    apply Bool.eq_false_iff.mpr
    intro hc
    have := mask_fld (beq_iff_eq.mp hc) 12 4 (by decide)
    exact h14 (by unfold fld; rw [this]; rfl)
  decode_branch h with hp
  have : Arm64.validSimdThreeDiff (w.extractLsb' 22 2) (w.extractLsb' 12 4) = true := by
    unfold fld at hv
    generalize w.extractLsb' 22 2 = x at hv ⊢
    generalize w.extractLsb' 12 4 = y at hv ⊢
    revert hv; revert x y; decide
  simp [this]

theorem decode_sha2 (h : w &&& 0xFFFE0C00#32 = 0x5E280800#32) (ho : fld w 12 5 ≤ 2) :
    Arm64.decode w = some (.cryptoSha2Reg (w.extractLsb' 12 5) (w.extractLsb' 5 5)
      (w.extractLsb' 0 5)) := by
  decode_branch h
  have : (w.extractLsb' 12 5 == 0#5 || w.extractLsb' 12 5 == 1#5 || w.extractLsb' 12 5 == 2#5) = true := by
    unfold fld at ho
    generalize w.extractLsb' 12 5 = x at ho ⊢
    revert ho; revert x; decide
  simp [this]

theorem decode_sha3 (h : w &&& 0xFFE08C00#32 = 0x5E000000#32) (ho : ¬ fld w 12 3 = 7) :
    Arm64.decode w = some (.cryptoSha3Reg (w.extractLsb' 12 3) (w.extractLsb' 16 5) (w.extractLsb' 5 5)
      (w.extractLsb' 0 5)) := by
  decode_branch h
  have : (w.extractLsb' 12 3 != 7#3) = true := by
    unfold fld at ho
    generalize w.extractLsb' 12 3 = x at ho ⊢
    revert ho; revert x; decide
  simp [this]

theorem decode_sha512su0 (h : w &&& 0xFFFFFC00#32 = 0xCEC08000#32) :
    Arm64.decode w = some (.cryptoSha512Reg2 (w.extractLsb' 5 5) (w.extractLsb' 0 5)) := by
  decode_branch h

theorem decode_sha512 (h : w &&& 0xFFE0F000#32 = 0xCE608000#32) :
    Arm64.decode w = some (.cryptoSha512Reg3 (w.extractLsb' 10 2) (w.extractLsb' 16 5)
      (w.extractLsb' 5 5) (w.extractLsb' 0 5)) := by
  decode_branch h

theorem decode_eor3 (h : w &&& 0xFFC08000#32 = 0xCE000000#32) :
    Arm64.decode w = some (.cryptoSha3FourReg (w.getLsbD 21) (w.extractLsb' 16 5) (w.extractLsb' 10 5)
      (w.extractLsb' 5 5) (w.extractLsb' 0 5)) := by
  decode_branch h

theorem decode_xar (h : w &&& 0xFFE00000#32 = 0xCE800000#32) :
    Arm64.decode w = some (.cryptoXar (w.extractLsb' 16 5) (w.extractLsb' 10 6) (w.extractLsb' 5 5)
      (w.extractLsb' 0 5)) := by
  decode_branch h

theorem decode_fp1 (h : w &&& 0xFF207C00#32 = 0x1E204000#32) :
    Arm64.decode w = some (.fpDataProc1 (w.extractLsb' 22 2) (w.extractLsb' 15 6) (w.extractLsb' 5 5)
      (w.extractLsb' 0 5)) := by
  decode_branch h

theorem decode_fp2 (h : w &&& 0xFF200C00#32 = 0x1E200800#32) :
    Arm64.decode w = some (.fpDataProc2 (w.extractLsb' 22 2) (w.extractLsb' 16 5) (w.extractLsb' 12 4)
      (w.extractLsb' 5 5) (w.extractLsb' 0 5)) := by
  decode_branch h

theorem decode_fpCompare (h : w &&& 0xFF203C00#32 = 0x1E202000#32) :
    Arm64.decode w = some (.fpCompare (w.extractLsb' 22 2) (w.extractLsb' 16 5) (w.extractLsb' 14 2)
      (w.extractLsb' 5 5) (w.extractLsb' 0 5)) := by
  decode_branch h

theorem decode_fpImm (h : w &&& 0xFF201FE0#32 = 0x1E201000#32) :
    Arm64.decode w = some (.fpImm (w.extractLsb' 22 2) (w.extractLsb' 13 8) (w.extractLsb' 0 5)) := by
  decode_branch h

theorem decode_fpCondCompare (h : w &&& 0xFF200C00#32 = 0x1E200400#32) :
    Arm64.decode w = some (.fpCondCompare (w.extractLsb' 22 2) (w.extractLsb' 16 5) (w.extractLsb' 12 4)
      (w.extractLsb' 5 5) (w.getLsbD 4) (w.extractLsb' 0 4)) := by
  decode_branch h

theorem decode_fpCondSelect (h : w &&& 0xFF200C00#32 = 0x1E200C00#32) :
    Arm64.decode w = some (.fpCondSelect (w.extractLsb' 22 2) (w.extractLsb' 16 5) (w.extractLsb' 12 4)
      (w.extractLsb' 5 5) (w.extractLsb' 0 5)) := by
  decode_branch h

theorem decode_fp3 (h : w &&& 0xFF000000#32 = 0x1F000000#32) :
    Arm64.decode w = some (.fpDataProc3 (w.extractLsb' 22 2) (w.getLsbD 21) (w.extractLsb' 16 5)
      (w.getLsbD 15) (w.extractLsb' 10 5) (w.extractLsb' 5 5) (w.extractLsb' 0 5)) := by
  decode_branch h

theorem decode_fixed (h : w &&& 0x7F200000#32 = 0x1E000000#32) :
    Arm64.decode w = some (.fpFixedConv (w.getLsbD 31) (w.extractLsb' 22 2) (w.extractLsb' 19 2)
      (w.extractLsb' 16 3) (w.extractLsb' 10 6) (w.extractLsb' 5 5) (w.extractLsb' 0 5)) := by
  decode_branch h

end

/-- The fields of a word as the conditions of `decodeVec` take them, as the
frame theorems take them. -/
macro "fields" hc:ident : term => `(by first | exact $hc | simpa only [fld, extract_bn] using $hc)

set_option hygiene false in
/-- A pattern of `decodeVec` or `decodeFp` with one condition: the word is
read if it holds. -/
macro "vec_if" hk:ident dec:term "," frame:term : tactic => `(tactic| (
  simp only [$hk:ident, ↓reduceIte] at h
  split at h
  · next hc =>
    simp only [Option.some.injEq] at h
    subst h
    exact ⟨_, $dec, .vec _ _ _ _ _ (fun prog s => $frame prog s (h := fields hc) ..) (by vec_quiet)⟩
  · cases h))

set_option hygiene false in
/-- A pattern with one condition: the word is refused if it holds. -/
macro "vec_unless" hk:ident dec:term "," frame:term : tactic => `(tactic| (
  simp only [$hk:ident, ↓reduceIte] at h
  split at h
  · cases h
  · next hc =>
    simp only [Option.some.injEq] at h
    subst h
    exact ⟨_, $dec, .vec _ _ _ _ _ (fun prog s => $frame prog s (h := fields hc) ..) (by vec_quiet)⟩))

set_option hygiene false in
/-- A pattern without conditions. -/
macro "vec_always" hk:ident dec:term "," frame:term : tactic => `(tactic| (
  simp only [$hk:ident, ↓reduceIte, Option.some.injEq] at h
  subst h
  exact ⟨_, $dec, .vec _ _ _ _ _ (fun prog s => $frame) (by vec_quiet)⟩))

theorem decodeVec_agree {w : Word} {i : Sfi.Instr} (h : Sfi.decodeVec w = some i) :
    ∃ j, Arm64.decode w = some j ∧ Rep i j := by
  unfold Sfi.decodeVec at h
  by_cases h1 : w &&& 0xFFFFCC00#32 = 0x4E284800#32
  · vec_always h1 decode_aes h1, aes_frame prog s _ _ _
  simp only [h1, ↓reduceIte] at h
  by_cases h2 : w &&& 0x7F20FC00#32 = 0x1E200000#32
  · simp only [h2, ↓reduceIte] at h
    split at h
    · next hc =>
      simp only [Option.some.injEq] at h
      subst h
      exact ⟨_, decode_fmov h2, .vec _ _ _ _ _ (fun prog s => fmovTo_frame prog s (h := fields hc) ..) (by vec_quiet)⟩
    split at h
    · next hc =>
      simp only [Option.some.injEq] at h
      subst h
      exact ⟨_, decode_fmov h2, .vec _ _ _ _ _ (fun prog s => fmovFrom_frame prog s (h := fields hc) ..) (by vec_quiet)⟩
    · cases h
  simp only [h2, ↓reduceIte] at h
  by_cases h3 : w &&& 0x9F800400#32 = 0x0F000400#32
  · vec_if h3 decode_immShift h3, immShift_frame
  simp only [h3, ↓reduceIte] at h
  by_cases h4 : w &&& 0xBFE08C00#32 = 0x0E000000#32
  · vec_always h4 decode_tbl h4, tbl_frame prog s _ _ _ _ _ _
  simp only [h4, ↓reduceIte] at h
  by_cases h5 : w &&& 0xFFFFFC00#32 = 0x5EF1B800#32
  · vec_always h5 decode_addpScalar h5, addpScalar_frame prog s _ _
  simp only [h5, ↓reduceIte] at h
  by_cases h6 : w &&& 0xFFE0FC00#32 = 0x5E000400#32
  · simp only [h6, ↓reduceIte] at h
    split at h
    · cases h
    · next hc =>
      simp only [Option.some.injEq] at h
      subst h
      exact ⟨_, decode_dupScalar h6 hc, .vec _ _ _ _ _ (fun prog s => dupScalar_frame prog s (h := hc) ..) (by vec_quiet)⟩
  simp only [h6, ↓reduceIte] at h
  by_cases h7 : w &&& 0x9FE08400#32 = 0x0E000400#32
  · simp only [h7, ↓reduceIte] at h
    split at h
    · next hc =>
      simp only [Option.some.injEq] at h
      subst h
      exact ⟨_, decode_insDup h7, .vec _ _ _ _ _ (fun prog s => insTo_frame prog s (h := fields hc) ..) (by vec_quiet)⟩
    split at h
    · next hc =>
      simp only [Option.some.injEq] at h
      subst h
      exact ⟨_, decode_insDup h7, .vec _ _ _ _ _ (fun prog s => insFrom_frame prog s (h := fields hc) ..) (by vec_quiet)⟩
    split at h
    · next hc =>
      simp only [Option.some.injEq] at h
      subst h
      exact ⟨_, decode_insDup h7, .vec _ _ _ _ _ (fun prog s => insVec_frame prog s (h := fields hc) ..) (by vec_quiet)⟩
    · cases h
  simp only [h7, ↓reduceIte] at h
  by_cases h8 : w &&& 0x9F200400#32 = 0x0E200400#32
  · vec_if h8 decode_threeSame h8, threeSame_frame
  simp only [h8, ↓reduceIte] at h
  by_cases h9 : w &&& 0x9F3E0C00#32 = 0x0E200800#32
  · vec_if h9 decode_twoMisc h9, twoMisc_frame
  simp only [h9, ↓reduceIte] at h
  by_cases h10 : w &&& 0x9F3E0C00#32 = 0x0E300800#32
  · vec_if h10 decode_across h10, across_frame
  simp only [h10, ↓reduceIte] at h
  by_cases h11 : w &&& 0xBF208C00#32 = 0x0E000800#32
  · vec_unless h11 decode_permute h11, permute_frame
  simp only [h11, ↓reduceIte] at h
  by_cases h12 : w &&& 0xBFE08400#32 = 0x2E000000#32
  · vec_unless h12 decode_ext h12, ext_frame
  simp only [h12, ↓reduceIte] at h
  by_cases h13 : w &&& 0xBF20FC00#32 = 0x0E20E000#32
  · simp only [h13, ↓reduceIte] at h
    split at h
    · next hc =>
      simp only [Option.some.injEq] at h
      subst h
      exact ⟨_, decode_pmull h13 hc, .vec _ _ _ _ _ (fun prog s => pmull_frame prog s _ _ _ _ _) (by vec_quiet)⟩
    · cases h
  simp only [h13, ↓reduceIte] at h
  by_cases h14 : w &&& 0x9F200C00#32 = 0x0E200000#32
  · simp only [h14, ↓reduceIte] at h
    split at h
    · next hc =>
      simp only [Option.some.injEq] at h
      subst h
      have hv : Arm64.validSimdThreeDiff (w.extractLsb' 22 2) (w.extractLsb' 12 4) = true := by
        unfold fld at hc
        generalize w.extractLsb' 22 2 = x at hc ⊢
        generalize w.extractLsb' 12 4 = y at hc ⊢
        revert hc; revert x y; decide
      exact ⟨_, decode_threeDiff h14 hc, .vec _ _ _ _ _ (fun prog s => threeDiff_frame prog s (h := hv) ..) (by vec_quiet)⟩
    · cases h
  simp only [h14, ↓reduceIte] at h
  by_cases h15 : w &&& 0xFFFE0C00#32 = 0x5E280800#32
  · simp only [h15, ↓reduceIte] at h
    split at h
    · next hc =>
      simp only [Option.some.injEq] at h
      subst h
      exact ⟨_, decode_sha2 h15 hc, .vec _ _ _ _ _ (fun prog s => sha2_frame prog s (h := hc) ..) (by vec_quiet)⟩
    · cases h
  simp only [h15, ↓reduceIte] at h
  by_cases h16 : w &&& 0xFFE08C00#32 = 0x5E000000#32
  · simp only [h16, ↓reduceIte] at h
    split at h
    · cases h
    · next hc =>
      simp only [Option.some.injEq] at h
      subst h
      exact ⟨_, decode_sha3 h16 hc, .vec _ _ _ _ _ (fun prog s => sha3_frame prog s (h := hc) ..) (by vec_quiet)⟩
  simp only [h16, ↓reduceIte] at h
  by_cases h17 : w &&& 0xFFFFFC00#32 = 0xCEC08000#32
  · vec_always h17 decode_sha512su0 h17, sha512su0_frame prog s _ _
  simp only [h17, ↓reduceIte] at h
  by_cases h18 : w &&& 0xFFE0F000#32 = 0xCE608000#32
  · vec_always h18 decode_sha512 h18, sha512_frame prog s _ _ _ _
  simp only [h18, ↓reduceIte] at h
  by_cases h19 : w &&& 0xFFC08000#32 = 0xCE000000#32
  · vec_always h19 decode_eor3 h19, eor3_frame prog s _ _ _ _ _
  simp only [h19, ↓reduceIte] at h
  by_cases h20 : w &&& 0xFFE00000#32 = 0xCE800000#32
  · vec_always h20 decode_xar h20, xar_frame prog s _ _ _ _
  simp only [h20, ↓reduceIte] at h
  cases h

theorem decodeFp_agree {w : Word} {i : Sfi.Instr} (h : Sfi.decodeFp w = some i) :
    ∃ j, Arm64.decode w = some j ∧ Rep i j := by
  unfold Sfi.decodeFp at h
  by_cases h1 : w &&& 0xFF207C00#32 = 0x1E204000#32
  · vec_if h1 decode_fp1 h1, fp1_frame
  simp only [h1, ↓reduceIte] at h
  by_cases h2 : w &&& 0xFF200C00#32 = 0x1E200800#32
  · vec_if h2 decode_fp2 h2, fp2_frame
  simp only [h2, ↓reduceIte] at h
  by_cases h3 : w &&& 0xFF203C00#32 = 0x1E202000#32
  · vec_if h3 decode_fpCompare h3, fpCompare_frame
  simp only [h3, ↓reduceIte] at h
  by_cases h4 : w &&& 0xFF201FE0#32 = 0x1E201000#32
  · vec_if h4 decode_fpImm h4, fpImm_frame
  simp only [h4, ↓reduceIte] at h
  by_cases h5 : w &&& 0xFF200C00#32 = 0x1E200400#32
  · vec_if h5 decode_fpCondCompare h5, fpCondCompare_frame
  simp only [h5, ↓reduceIte] at h
  by_cases h6 : w &&& 0xFF200C00#32 = 0x1E200C00#32
  · vec_if h6 decode_fpCondSelect h6, fpCondSelect_frame
  simp only [h6, ↓reduceIte] at h
  by_cases h7 : w &&& 0xFF000000#32 = 0x1F000000#32
  · vec_if h7 decode_fp3 h7, fp3_frame
  simp only [h7, ↓reduceIte] at h
  by_cases h8 : w &&& 0x7F200000#32 = 0x1E000000#32
  · simp only [h8, ↓reduceIte] at h
    split at h
    · next hc =>
      simp only [Option.some.injEq] at h
      subst h
      exact ⟨_, decode_fixed h8, .vec _ _ _ _ _ (fun prog s => fixedTo_frame prog s (h := fields hc) ..) (by vec_quiet)⟩
    split at h
    · next hc =>
      simp only [Option.some.injEq] at h
      subst h
      exact ⟨_, decode_fixed h8, .vec _ _ _ _ _ (fun prog s => fixedFrom_frame prog s (h := fields hc) ..) (by vec_quiet)⟩
    · cases h
  simp only [h8, ↓reduceIte] at h
  exact decodeVec_agree h

/-! ## All entries together -/

/-- Decoder agreement. If the checker's decoder reads the word `w` as the
rule instruction `i`, the engine's decoder reads `w` too, as an instruction
that `i` stands for. There is no exception: until 2026-12-01 a logical
instruction with an immediate whose bit mask the engine does not know was
one, and such words are off the whitelist now (`Sfi.maskOk`). -/
theorem decode_agree {w : Word} {i : Sfi.Instr} (h : Sfi.decode w = some i) :
    ∃ j, Arm64.decode w = some j ∧ Rep i j := by
  unfold Sfi.decode at h
  by_cases h1 : w &&& 0xFFE0E000#32 = 0x8B204000#32
  · simp only [h1, ↓reduceIte] at h
    cases hd : regSp w 0 <;> cases hn : regSp w 5 <;> simp only [hd, hn] at h <;> try cases h
    by_cases hsh : fld w 10 3 ≤ 4
    · simp only [hsh, ↓reduceIte, Option.some.injEq] at h
      subst h
      exact ⟨_, decode_addUxtw h1 hd hn hsh, .addUxtw ..⟩
    · simp only [hsh, ↓reduceIte] at h; cases h
  simp only [h1, ↓reduceIte] at h
  by_cases h2 : w &&& 0x3F000000#32 = 0x39000000#32
  · simp only [h2, ↓reduceIte] at h
    cases hb : regSp w 5 <;> simp only [hb] at h <;> try cases h
    by_cases ho : fld w 22 2 = 0
    · simp only [ho, ↓reduceIte, Option.some.injEq] at h
      subst h
      exact ⟨_, decode_strImm h2 hb ho, .str ..⟩
    by_cases ho' : fld w 22 2 = 1
    · simp only [ho', ↓reduceIte, Option.some.injEq, Nat.succ_ne_self] at h
      subst h
      exact ⟨_, decode_ldrImm h2 hb ho', .ldr ..⟩
    · simp only [ho, ho', ↓reduceIte] at h; cases h
  simp only [h2, ↓reduceIte] at h
  by_cases h3 : w &&& 0x3F20FC00#32 = 0x38204800#32
  · simp only [h3, ↓reduceIte] at h
    cases hb : regSp w 5 <;> simp only [hb] at h <;> try cases h
    by_cases ho : fld w 22 2 = 0
    · simp only [ho, ↓reduceIte, Option.some.injEq] at h
      subst h
      exact ⟨_, decode_strUxtw h3 hb ho, .str ..⟩
    by_cases ho' : fld w 22 2 = 1
    · simp only [ho', ↓reduceIte, Option.some.injEq, Nat.succ_ne_self] at h
      subst h
      exact ⟨_, decode_ldrUxtw h3 hb ho', .ldr ..⟩
    · simp only [ho, ho', ↓reduceIte] at h; cases h
  simp only [h3, ↓reduceIte] at h
  by_cases h4 : w &&& 0xFFE0FFE0#32 = 0xAA0003E0#32
  · simp only [h4, ↓reduceIte, Option.some.injEq] at h
    subst h
    exact ⟨_, decode_mov h4, .mov ..⟩
  simp only [h4, ↓reduceIte] at h
  by_cases h5 : w &&& 0x9F000000#32 = 0x8A000000#32
  · simp only [h5, ↓reduceIte, Option.some.injEq] at h
    subst h
    exact ⟨_, decode_logical h5, .logical ..⟩
  simp only [h5, ↓reduceIte] at h
  by_cases h6 : w &&& 0x9F200000#32 = 0x8B000000#32
  · simp only [h6, ↓reduceIte] at h
    by_cases hsh : fld w 22 2 = 3
    · simp only [hsh, ↓reduceIte] at h; cases h
    · simp only [hsh, ↓reduceIte, Option.some.injEq] at h
      subst h
      exact ⟨_, decode_addSubShift h6 hsh, .addSubShift ..⟩
  simp only [h6, ↓reduceIte] at h
  by_cases h7 : w &&& 0x9F800000#32 = 0x91000000#32
  · simp only [h7, ↓reduceIte] at h
    cases hn : regSp w 5 <;> simp only [hn] at h <;> try cases h
    by_cases hs : fld w 29 1 = 1
    · simp only [hs, ↓reduceIte, Option.some.injEq] at h
      subst h
      exact ⟨_, decode_addSubImmS h7 hn hs, .addSubImm ..⟩
    · simp only [hs, ↓reduceIte] at h
      cases hd : regSp w 0 <;> simp only [hd] at h <;> try cases h
      exact ⟨_, decode_addSubImm h7 hn hs hd, .addSubImm ..⟩
  simp only [h7, ↓reduceIte] at h
  by_cases h8 : w &&& 0x9F800000#32 = 0x92800000#32
  · simp only [h8, ↓reduceIte] at h
    by_cases ho : fld w 29 2 = 1
    · simp only [ho, ↓reduceIte] at h; cases h
    · simp only [ho, ↓reduceIte, Option.some.injEq] at h
      subst h
      exact ⟨_, decode_moveWide h8 ho, .moveWide ..⟩
  simp only [h8, ↓reduceIte] at h
  by_cases h9 : w &&& 0xFC000000#32 = 0x14000000#32
  · simp only [h9, ↓reduceIte, Option.some.injEq] at h
    subst h
    exact ⟨_, decode_b h9, .b ..⟩
  simp only [h9, ↓reduceIte] at h
  by_cases h10 : w &&& 0xFC000000#32 = 0x94000000#32
  · simp only [h10, ↓reduceIte, Option.some.injEq] at h
    subst h
    exact ⟨_, decode_bl h10, .bl ..⟩
  simp only [h10, ↓reduceIte] at h
  by_cases h11 : w &&& 0xFF000010#32 = 0x54000000#32
  · simp only [h11, ↓reduceIte, Option.some.injEq] at h
    subst h
    exact ⟨_, decode_bcond h11, .bcond ..⟩
  simp only [h11, ↓reduceIte] at h
  by_cases h12 : w &&& 0xFE000000#32 = 0xB4000000#32
  · simp only [h12, ↓reduceIte, Option.some.injEq] at h
    subst h
    exact ⟨_, decode_cbz h12, .cbz ..⟩
  simp only [h12, ↓reduceIte] at h
  by_cases h13 : w &&& 0xFFFFFC1F#32 = 0xD61F0000#32
  · simp only [h13, ↓reduceIte, Option.some.injEq] at h
    subst h
    exact ⟨_, decode_br h13, .br ..⟩
  simp only [h13, ↓reduceIte] at h
  by_cases h14 : w &&& 0xFFFFFC1F#32 = 0xD63F0000#32
  · simp only [h14, ↓reduceIte, Option.some.injEq] at h
    subst h
    exact ⟨_, decode_blr h14, .blr ..⟩
  simp only [h14, ↓reduceIte] at h
  by_cases h15 : w = 0xD65F03C0#32
  · simp only [h15, ↓reduceIte, Option.some.injEq] at h
    subst h
    subst h15
    exact ⟨_, decode_ret, .ret⟩
  simp only [h15, ↓reduceIte] at h
  unfold Sfi.decodeMore at h
  by_cases h16 : w &&& 0x9F000000#32 = 0x0A000000#32
  · simp only [h16, ↓reduceIte] at h
    by_cases hamt : fld w 10 6 < 32
    · simp only [hamt, ↓reduceIte, Option.some.injEq] at h
      subst h
      exact ⟨_, decode_logical32 h16 hamt, .logical ..⟩
    · simp only [hamt, ↓reduceIte] at h; cases h
  simp only [h16, ↓reduceIte] at h
  by_cases h17 : w &&& 0x9F200000#32 = 0x0B000000#32
  · simp only [h17, ↓reduceIte] at h
    by_cases hsh : fld w 22 2 = 3
    · simp only [hsh, ↓reduceIte] at h; cases h
    · simp only [hsh, ↓reduceIte] at h
      by_cases hamt : fld w 10 6 < 32
      · simp only [hamt, ↓reduceIte, Option.some.injEq] at h
        subst h
        exact ⟨_, decode_addSubShift32 h17 hsh hamt, .addSubShift ..⟩
      · simp only [hamt, ↓reduceIte] at h; cases h
  simp only [h17, ↓reduceIte] at h
  by_cases h18 : w &&& 0x9F800000#32 = 0x11000000#32
  · simp only [h18, ↓reduceIte] at h
    cases hn : regSp w 5 <;> simp only [hn] at h <;> try cases h
    by_cases hs : fld w 29 1 = 1
    · simp only [hs, ↓reduceIte, Option.some.injEq] at h
      subst h
      exact ⟨_, decode_addSubImmS32 h18 hn hs, .addSubImm ..⟩
    · simp only [hs, ↓reduceIte] at h
      cases hd : regSp w 0 <;> simp only [hd] at h <;> try cases h
      exact ⟨_, decode_addSubImm32 h18 hn hs hd, .addSubImm ..⟩
  simp only [h18, ↓reduceIte] at h
  by_cases h19 : w &&& 0x9F800000#32 = 0x12800000#32
  · simp only [h19, ↓reduceIte] at h
    by_cases ho : fld w 29 2 = 1
    · simp only [ho, ↓reduceIte] at h; cases h
    · simp only [ho, ↓reduceIte] at h
      by_cases hhw : fld w 21 2 < 2
      · simp only [hhw, ↓reduceIte, Option.some.injEq] at h
        subst h
        exact ⟨_, decode_moveWide32 h19 ho hhw, .moveWide ..⟩
      · simp only [hhw, ↓reduceIte] at h; cases h
  simp only [h19, ↓reduceIte] at h
  by_cases h20 : w &&& 0xFE000000#32 = 0x34000000#32
  · simp only [h20, ↓reduceIte, Option.some.injEq] at h
    subst h
    exact ⟨_, decode_cbz32 h20, .cbz ..⟩
  simp only [h20, ↓reduceIte] at h
  by_cases h21 : w &&& 0x1F800000#32 = 0x12000000#32
  · simp only [h21, ↓reduceIte] at h
    split at h
    · cases h
    rename_i hN
    split at h
    · cases h
    rename_i hmask
    -- The engine reads the word: its bit mask exists.
    have hsome : ¬ Arm64.decode w = none := fun hn =>
      mask_exists (by simpa using hmask) (decode_logicalImm_none h21 hN hn)
    by_cases hop : fld w 29 2 = 3
    · simp only [hop, ↓reduceIte, Option.some.injEq] at h
      subst h
      rcases decode_logicalImmS h21 hop with hn | ⟨rw, op, mask, hj⟩
      · exact absurd hn hsome
      · exact ⟨_, hj, .logicalImm ..⟩
    · simp only [hop, ↓reduceIte] at h
      cases hd : regSp w 0 <;> simp only [hd] at h <;> try cases h
      rcases decode_logicalImm h21 hop hd with hn | ⟨rw, op, mask, hj⟩
      · exact absurd hn hsome
      · exact ⟨_, hj, .logicalImm ..⟩
  simp only [h21, ↓reduceIte] at h
  by_cases h22 : w &&& 0x1F800000#32 = 0x13000000#32
  · simp only [h22, ↓reduceIte] at h
    split at h
    · cases h
    rename_i c1
    split at h
    · cases h
    rename_i c2
    simp only [Option.some.injEq] at h
    subst h
    obtain ⟨rw, op, immr, imms, hj⟩ :=
      decode_bitfield h22 (by omega) (by omega) (by omega)
    exact ⟨_, hj, .bitfield ..⟩
  simp only [h22, ↓reduceIte] at h
  by_cases h23 : w &&& 0x3FE00800#32 = 0x1A800000#32
  · simp only [h23, ↓reduceIte, Option.some.injEq] at h
    subst h
    obtain ⟨rw, op, cond, hj⟩ := decode_condSelect h23
    exact ⟨_, hj, .condSelect ..⟩
  simp only [h23, ↓reduceIte] at h
  by_cases h24 : w &&& 0x7F000000#32 = 0x1B000000#32
  · simp only [h24, ↓reduceIte] at h
    split at h
    · next hv =>
      simp only [Option.some.injEq] at h
      subst h
      obtain ⟨rw, op, ra, hj⟩ := decode_dataProc3 h24 hv
      exact ⟨_, hj, .dataProc3 ..⟩
    · cases h
  simp only [h24, ↓reduceIte] at h
  unfold Sfi.decodeRest at h
  by_cases h25 : w &&& 0x7E000000#32 = 0x36000000#32
  · simp only [h25, ↓reduceIte, Option.some.injEq] at h
    subst h
    obtain ⟨rw, bit, hj⟩ := decode_tbz h25
    exact ⟨_, hj, .tbz ..⟩
  simp only [h25, ↓reduceIte] at h
  by_cases h26 : w &&& 0x1FE00000#32 = 0x0B200000#32
  · simp only [h26, ↓reduceIte] at h
    split at h
    · cases h
    rename_i hamt
    cases hn : regSp w 5 <;> simp only [hn] at h <;> try cases h
    by_cases hs : fld w 29 1 = 1
    · simp only [hs, ↓reduceIte, Option.some.injEq] at h
      subst h
      obtain ⟨rw, op, ext, hj⟩ := decode_addSubExtS h26 (by omega) hn hs
      exact ⟨_, hj, .addSubExt ..⟩
    · simp only [hs, ↓reduceIte] at h
      cases hd : regSp w 0 <;> simp only [hd] at h <;> try cases h
      obtain ⟨rw, op, ext, hj⟩ := decode_addSubExt h26 (by omega) hn hs hd
      exact ⟨_, hj, .addSubExt ..⟩
  simp only [h26, ↓reduceIte] at h
  by_cases h27 : w &&& 0x1FE0FC00#32 = 0x1A000000#32
  · simp only [h27, ↓reduceIte, Option.some.injEq] at h
    subst h
    obtain ⟨rw, op, hj⟩ := decode_addSubCarry h27
    exact ⟨_, hj, .addSubCarry ..⟩
  simp only [h27, ↓reduceIte] at h
  by_cases h28 : w &&& 0x3FE00410#32 = 0x3A400000#32
  · simp only [h28, ↓reduceIte, Option.some.injEq] at h
    subst h
    rcases decode_condCompare h28 with ⟨rw, isSub, imm, nzcv, cond, hj⟩ |
      ⟨rw, isSub, m, nzcv, cond, hj⟩
    · exact ⟨_, hj, .condCompareImm ..⟩
    · exact ⟨_, hj, .condCompareReg ..⟩
  simp only [h28, ↓reduceIte] at h
  by_cases h29 : w &&& 0x7F800000#32 = 0x13800000#32
  · simp only [h29, ↓reduceIte] at h
    split at h
    · cases h
    rename_i c1
    split at h
    · cases h
    rename_i c2
    simp only [Option.some.injEq] at h
    subst h
    obtain ⟨rw, lsb, hj⟩ := decode_extr h29 (by omega) (by omega) (by omega)
    exact ⟨_, hj, .extr ..⟩
  simp only [h29, ↓reduceIte] at h
  by_cases h30 : w &&& 0x7FFF0000#32 = 0x5AC00000#32
  · simp only [h30, ↓reduceIte] at h
    split at h
    · next hop =>
      simp only [Option.some.injEq] at h
      subst h
      obtain ⟨rw, op, hj⟩ := decode_dataProc1 h30 hop
      exact ⟨_, hj, .dataProc1 ..⟩
    · cases h
  simp only [h30, ↓reduceIte] at h
  by_cases hcrc : w &&& 0x7FE0E000#32 = 0x1AC04000#32
  · simp only [hcrc, ↓reduceIte] at h
    split at h
    · next hs =>
      simp only [Option.some.injEq] at h
      subst h
      have hj := decode_crc hcrc hs
      rw [← fromZR_eq w 0] at hj
      exact ⟨_, hj, .vec _ _ _ _ _ (fun prog s => crc_frame prog s _ _ _ _ _) (by vec_quiet)⟩
    · cases h
  simp only [hcrc, ↓reduceIte] at h
  by_cases h31 : w &&& 0x7FE00000#32 = 0x1AC00000#32
  · simp only [h31, ↓reduceIte] at h
    split at h
    · next hop =>
      simp only [Option.some.injEq] at h
      subst h
      obtain ⟨rw, op, hj⟩ := decode_dataProc2 h31 hop
      exact ⟨_, hj, .dataProc2 ..⟩
    · cases h
  simp only [h31, ↓reduceIte] at h
  by_cases h32 : w &&& 0xFFFFFFE0#32 = 0xD53B4200#32
  · simp only [h32, ↓reduceIte, Option.some.injEq] at h
    subst h
    exact ⟨_, decode_mrsFlags h32, .mrsFlags ..⟩
  simp only [h32, ↓reduceIte] at h
  by_cases h33 : w &&& 0xFFFFFFE0#32 = 0xD51B4200#32
  · simp only [h33, ↓reduceIte, Option.some.injEq] at h
    subst h
    exact ⟨_, decode_msrFlags h33, .msrFlags ..⟩
  · simp only [h33, ↓reduceIte] at h
    exact decodeFp_agree h

/-- The same for the checker: the engine decodes an accepted word, to an
instruction that an accepted rule instruction stands for. -/
theorem acceptsWord_agree {L : Layout} {a : Nat} {w : Word} (h : acceptsWord L a w = true) :
    ∃ i j, Sfi.decode w = some i ∧ accepts L a i = true ∧ Arm64.decode w = some j ∧ Rep i j := by
  unfold acceptsWord at h
  split at h
  · next i hi =>
    obtain ⟨j, hj, hr⟩ := decode_agree hi
    exact ⟨i, j, hi, h, hj, hr⟩
  · cases h

end SfiArm64
