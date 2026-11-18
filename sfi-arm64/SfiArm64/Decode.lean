/-
  Decoder agreement: every word on the whitelist of `Sfi.decode` is decoded
  by the engine's `Arm64.decode` to the instruction the whitelist entry
  stands for.

  `Rep i j` says that the engine instruction `j` is one of those the rule
  instruction `i` stands for. There is one lemma per whitelist entry, with
  the exact engine instruction, and the combined theorem `decode_agree`.
-/
import SfiArm64.Bits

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
  | b (off : Int) : Rep (.b off) (.b (BitVec.ofInt 64 off))
  | bl (off : Int) : Rep (.bl off) (.bl (BitVec.ofInt 64 off))
  | bcond (c : Nat) (cc : Arm64.CondCode) (off : Int) :
      Rep (.bcond c off) (.bCond cc (BitVec.ofInt 64 off))
  | cbz (rw : Arm64.RegWidth) (c : Nat) (nz : Bool) (t : Sfi.Reg) (off : Int) :
      Rep (.bcond c off) (.cbz rw nz (xreg t) (BitVec.ofInt 64 off))
  | br (r : Sfi.Reg) : Rep (.br r) (.br (xreg r))
  | blr (r : Sfi.Reg) : Rep (.blr r) (.blr (xreg r))
  | ret : Rep .ret (.ret (xreg LR))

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

/-! ## All entries together -/

/-- Decoder agreement. If the checker's decoder reads the word `w` as the
rule instruction `i`, the engine's decoder reads `w` as an instruction that
`i` stands for. -/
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
  · simp only [h20, ↓reduceIte] at h; cases h

/-- The same for the checker: an accepted word is one the engine decodes, to
an instruction that an accepted rule instruction stands for. -/
theorem acceptsWord_agree {L : Layout} {a : Nat} {w : Word} (h : acceptsWord L a w = true) :
    ∃ i j, Sfi.decode w = some i ∧ accepts L a i = true ∧ Arm64.decode w = some j ∧ Rep i j := by
  unfold acceptsWord at h
  split at h
  · next i hi =>
    obtain ⟨j, hj, hr⟩ := decode_agree hi
    exact ⟨i, j, hi, h, hj, hr⟩
  · cases h

end SfiArm64
