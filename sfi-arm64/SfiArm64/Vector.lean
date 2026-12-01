/-
  What the engine does for the floating-point and vector instructions on
  the whitelist (`decodeFp` and `decodeVec` in `sfi/Sfi/Word.lean`).

  `VecFrame d s s'`: the step from `s` to `s'` leaves every general-purpose
  register but `d`, `sp` and memory as they were, and moves on to the next
  instruction. The SIMD and floating-point registers, the flags and the
  floating-point status may change.

  There is one theorem per kind of instruction: under the checker's
  condition on its fields, every step of the engine on it is a `VecFrame`
  step. That includes that the engine executes the instruction: an
  instruction it does not model, or an encoding that is undefined, ends
  the run with an exception, which does not move on.

  The proofs go down the engine's semantics: every branch either writes
  registers that the frame allows, or is an exception, which is a branch
  that the checker's condition rules out. Which branch is taken depends on
  the fields only, so the last step is `decide` over all their values.
-/
import Arm64.Trusted.ISA.Semantics
import SfiArm64.Bits

open Sfi

namespace SfiArm64

open Arm64 (State Program)

/-- A field of one bit as a number. -/
def bn (b : Bool) : Nat := if b then 1 else 0

/-- The register of the rules for a five-bit field where 31 is the zero
register. -/
def zr (r : BitVec 5) : Nat := if r.toNat = 31 then XZR else r.toNat

theorem fld_bn (w : Word) (i : Nat) : fld w i 1 = bn (w.getLsbD i) := by
  rw [fld_bit w i]
  have : fld w i 1 < 2 := BitVec.isLt _
  unfold bn
  by_cases h : fld w i 1 = 1 <;> simp [h] <;> omega

theorem extract_bn (w : Word) (i : Nat) : (w.extractLsb' i 1).toNat = bn (w.getLsbD i) :=
  fld_bn w i

theorem regZr_zr (w : Word) (lo : Nat) : regZr w lo = zr (w.extractLsb' lo 5) := rfl

/-- A step that leaves every general-purpose register but `d`, `sp` and
memory as they were, and moves on to the next instruction. (The engine's
register file has a slot for each of the 32 values of a register field;
slot 31 is never written.) -/
def VecFrame (d : Nat) (s s' : State) : Prop :=
  (∀ k : BitVec 5, k.toNat ≠ d → s'.regs.read k = s.regs.read k) ∧
  s'.sp = s.sp ∧ s'.mem = s.mem ∧ s'.pc = s.pc + 4#64

/-! ## Going down the semantics -/

theorem frame_ite (d : Nat) (s : State) (c : Prop) [Decidable c] (a b : State) :
    VecFrame d s (if c then a else b) = if c then VecFrame d s a else VecFrame d s b := by
  split <;> rfl

theorem pc4_ne (x : BitVec 64) : (x = x + 4#64) = False := by
  apply propext
  constructor
  · intro h
    have := congrArg BitVec.toNat h
    simp [BitVec.toNat_add] at this
    omega
  · intro h; exact h.elim

/-- An exception does not move on. -/
@[simp] theorem frame_status (d : Nat) (s : State) (e : Arm64.ExecStatus) :
    VecFrame d s { s with status := e } = False := by
  simp only [VecFrame, pc4_ne, and_false]

theorem frame_adv (d : Nat) (s t : State) :
    VecFrame d s t.advancePC =
      ((∀ k : BitVec 5, k.toNat ≠ d → t.regs.read k = s.regs.read k) ∧
        t.sp = s.sp ∧ t.mem = s.mem ∧ t.pc = s.pc) := by
  unfold VecFrame Arm64.State.advancePC
  apply propext
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨h1, h2, h3, ?_⟩
    simpa using h4
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨h1, h2, h3, by simp [h4]⟩

section
variable (s : State)

@[simp] theorem v128_regs (r : BitVec 5) (v : BitVec 128) : (s.writeVReg128 r v).regs = s.regs := rfl
@[simp] theorem v128_sp (r : BitVec 5) (v : BitVec 128) : (s.writeVReg128 r v).sp = s.sp := rfl
@[simp] theorem v128_mem (r : BitVec 5) (v : BitVec 128) : (s.writeVReg128 r v).mem = s.mem := rfl
@[simp] theorem v128_pc (r : BitVec 5) (v : BitVec 128) : (s.writeVReg128 r v).pc = s.pc := rfl
@[simp] theorem fpsr_regs (f : BitVec 32) : (s.orFpsr f).regs = s.regs := rfl
@[simp] theorem fpsr_sp (f : BitVec 32) : (s.orFpsr f).sp = s.sp := rfl
@[simp] theorem fpsr_mem (f : BitVec 32) : (s.orFpsr f).mem = s.mem := rfl
@[simp] theorem fpsr_pc (f : BitVec 32) : (s.orFpsr f).pc = s.pc := rfl
@[simp] theorem ps_regs (p : Arm64.PState) : (s.setPState p).regs = s.regs := rfl
@[simp] theorem ps_sp (p : Arm64.PState) : (s.setPState p).sp = s.sp := rfl
@[simp] theorem ps_mem (p : Arm64.PState) : (s.setPState p).mem = s.mem := rfl
@[simp] theorem ps_pc (p : Arm64.PState) : (s.setPState p).pc = s.pc := rfl

/-- A write of a general-purpose register through a field where 31 is the
zero register: the other registers stay as they were. -/
theorem gpr_read (rd : BitVec 5) (v : BitVec 64) (k : BitVec 5) (hne : k.toNat ≠ zr rd) :
    (s.writeReg64 (Arm64.Reg.fromZRBits rd) v).regs.read k = s.regs.read k := by
  unfold Arm64.Reg.fromZRBits Arm64.State.writeReg64
  by_cases h31 : rd = 31#5
  · simp [h31]
  · have h31' : (rd == 31#5) = false := by simpa using h31
    have hz : zr rd = rd.toNat := by
      unfold zr
      have : rd.toNat ≠ 31 := fun e => h31 (BitVec.eq_of_toNat_eq (by simpa using e))
      simp [this]
    simp only [h31', Bool.false_eq_true, ↓reduceIte, Arm64.RegFile.write, Arm64.RegFile.read]
    have hne' : ¬ k = rd := by
      intro hc
      subst hc
      exact hne hz.symm
    simp [hne']

theorem gpr_sp (rd : BitVec 5) (v : BitVec 64) :
    (s.writeReg64 (Arm64.Reg.fromZRBits rd) v).sp = s.sp := by
  by_cases h31 : rd = 31#5 <;> simp [Arm64.Reg.fromZRBits, Arm64.State.writeReg64, h31]

@[simp] theorem gpr_regs (rd : BitVec 5) (v : BitVec 64) :
    (∀ k : BitVec 5, k.toNat ≠ zr rd → (s.writeReg64 (Arm64.Reg.fromZRBits rd) v).regs.read k =
      s.regs.read k) = True :=
  eq_true fun k hne => gpr_read s rd v k hne

@[simp] theorem gpr_mem (rd : BitVec 5) (v : BitVec 64) :
    (s.writeReg64 (Arm64.Reg.fromZRBits rd) v).mem = s.mem := rfl

@[simp] theorem gpr_pc (rd : BitVec 5) (v : BitVec 64) :
    (s.writeReg64 (Arm64.Reg.fromZRBits rd) v).pc = s.pc := rfl

@[simp] theorem frame_gpr (rd : BitVec 5) (v : BitVec 64) :
    VecFrame (zr rd) s (s.writeReg64 (Arm64.Reg.fromZRBits rd) v).advancePC = True := by
  rw [frame_adv]
  exact eq_true ⟨fun k hne => gpr_read s rd v k hne, gpr_sp s rd v, rfl, rfl⟩

@[simp] theorem frame_gpr_fpsr (rd : BitVec 5) (v : BitVec 64) (f : BitVec 32) :
    VecFrame (zr rd) s ((s.writeReg64 (Arm64.Reg.fromZRBits rd) v).orFpsr f).advancePC = True := by
  rw [frame_adv]
  exact eq_true ⟨fun k hne => gpr_read s rd v k hne, gpr_sp s rd v, rfl, rfl⟩

end

@[simp] theorem isOk_ok {α ε : Type} (x : α) : (Except.ok x : Except ε α).isOk = true := rfl
@[simp] theorem isOk_error {α ε : Type} (e : ε) : (Except.error e : Except ε α).isOk = false := rfl
@[simp] theorem isOk_pure {α ε : Type} (x : α) : (pure x : Except ε α).isOk = true := rfl
@[simp] theorem isOk_throw {α ε : Type} (e : ε) : (throw e : Except ε α).isOk = false := rfl

theorem isOk_ite {α ε : Type} (c : Prop) [Decidable c] (a b : Except ε α) :
    (if c then a else b).isOk = if c then a.isOk else b.isOk := by
  split <;> rfl

@[simp] theorem frame_simd (d : Nat) (s : State) (rd : BitVec 5) (r : Except String (BitVec 128)) :
    VecFrame d s (Arm64.applySimdResult s rd r) = (r.isOk = true) := by
  cases r <;> simp [Arm64.applySimdResult, frame_adv]

@[simp] theorem frame_sat (d : Nat) (s : State) (rd : BitVec 5) (r : Except String (BitVec 128))
    (f : Option (BitVec 32)) :
    VecFrame d s (Arm64.applySimdSatResult s rd r f) = (r.isOk = true) := by
  cases r <;> cases f <;> simp [Arm64.applySimdSatResult, frame_adv]

/-! ## Which encodings the helper functions of the engine know

Whether one of them gives a result or an error depends on the fields of
the instruction alone, not on the values in the registers. -/

/-- Whether `evalSimdThreeSameExt` knows these fields. -/
def knowsThreeSame (q u : Bool) (size : BitVec 2) (op : BitVec 5) : Bool :=
  (Arm64.evalSimdThreeSameExt q u size op 0 0 0).isOk

theorem threeSame_isOk (q u : Bool) (size : BitVec 2) (op : BitVec 5) (vd vn vm : BitVec 128) :
    (Arm64.evalSimdThreeSameExt q u size op vd vn vm).isOk = knowsThreeSame q u size op := by
  unfold knowsThreeSame Arm64.evalSimdThreeSameExt
  simp only [isOk_ite, isOk_ok]

/-- Whether `evalSimdTwoRegMiscExt` knows these fields. -/
def knowsTwoMisc (q u : Bool) (size : BitVec 2) (op : BitVec 5) : Bool :=
  (Arm64.evalSimdTwoRegMiscExt q u size op 0 0).isOk

theorem twoMisc_isOk (q u : Bool) (size : BitVec 2) (op : BitVec 5) (vd vn : BitVec 128) :
    (Arm64.evalSimdTwoRegMiscExt q u size op vd vn).isOk = knowsTwoMisc q u size op := by
  unfold knowsTwoMisc Arm64.evalSimdTwoRegMiscExt
  simp only [isOk_ite, isOk_ok]

/-- Whether `evalSimdModImmExt` knows these fields. -/
def knowsModImm (q op : Bool) (opc : BitVec 5) : Bool :=
  (Arm64.evalSimdModImmExt q op 0 opc 0 0).isOk

theorem modImm_isOk (q op : Bool) (immb : BitVec 3) (opc rn : BitVec 5) (vd : BitVec 128) :
    (Arm64.evalSimdModImmExt q op immb opc rn vd).isOk = knowsModImm q op opc := by
  unfold knowsModImm Arm64.evalSimdModImmExt
  simp only [isOk_ite, isOk_ok, isOk_error]

/-- Whether `evalSimdImmShiftNonZeroExt` knows these fields. -/
def knowsShift (q op : Bool) (immh : BitVec 4) (opc : BitVec 5) : Bool :=
  (Arm64.evalSimdImmShiftNonZeroExt q op immh 0 opc 0 0).isOk

theorem shift_isOk (q op : Bool) (immh : BitVec 4) (immb : BitVec 3) (opc : BitVec 5)
    (vd vn : BitVec 128) :
    (Arm64.evalSimdImmShiftNonZeroExt q op immh immb opc vd vn).isOk = knowsShift q op immh opc := by
  unfold knowsShift Arm64.evalSimdImmShiftNonZeroExt
  simp only [isOk_ite, isOk_ok, isOk_error]

/-- `evalCryptoSha2Reg` knows the opcodes that the engine's decoder
reads. -/
theorem sha2_isOk (op : BitVec 5) (vd vn : BitVec 128) (h : op.toNat ≤ 2) :
    (Arm64.evalCryptoSha2Reg op vd vn).isOk = true := by
  have : op = 0#5 ∨ op = 1#5 ∨ op = 2#5 := by
    revert h; revert op; decide
  rcases this with rfl | rfl | rfl <;> rfl

/-- `evalCryptoSha3Reg` knows the opcodes that the engine's decoder
reads. -/
theorem sha3_isOk (op : BitVec 3) (vd vn vm : BitVec 128) (h : ¬ op.toNat = 7) :
    (Arm64.evalCryptoSha3Reg op vd vn vm).isOk = true := by
  have : op = 0#3 ∨ op = 1#3 ∨ op = 2#3 ∨ op = 3#3 ∨ op = 4#3 ∨ op = 5#3 ∨ op = 6#3 := by
    revert h; revert op; decide
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

/-- The rewrite rules that take a step of a vector instruction down to a
condition on its fields. -/
syntax "frame_simp" (" [" Lean.Parser.Tactic.simpLemma,+ "]")? : tactic
macro_rules
  | `(tactic| frame_simp) => `(tactic| simp only [Program.evalInst, Arm64.execInstWithSvc, frame_ite, frame_adv, frame_status,
    frame_simd, frame_sat, gpr_regs, gpr_sp, gpr_mem, gpr_pc, threeSame_isOk, twoMisc_isOk,
    modImm_isOk, shift_isOk, isOk_pure, isOk_throw, Arm64.State.writeReg32, Arm64.State.writeReg,
    Arm64.State.writeVReg64, Arm64.State.writeVReg32, v128_regs, v128_sp, v128_mem, v128_pc,
    fpsr_regs, fpsr_sp, fpsr_mem, fpsr_pc, ps_regs, ps_sp, ps_mem, ps_pc, implies_true, and_self,
    true_and, and_true, Bool.false_and, Bool.and_false, Bool.false_eq_true, ↓reduceIte])
  | `(tactic| frame_simp [$ls,*]) => `(tactic| simp only [Program.evalInst, Arm64.execInstWithSvc, frame_ite, frame_adv, frame_status,
    frame_simd, frame_sat, gpr_regs, gpr_sp, gpr_mem, gpr_pc, threeSame_isOk, twoMisc_isOk,
    modImm_isOk, shift_isOk, isOk_pure, isOk_throw, Arm64.State.writeReg32, Arm64.State.writeReg,
    Arm64.State.writeVReg64, Arm64.State.writeVReg32, v128_regs, v128_sp, v128_mem, v128_pc,
    fpsr_regs, fpsr_sp, fpsr_mem, fpsr_pc, ps_regs, ps_sp, ps_mem, ps_pc, implies_true, and_self,
    true_and, and_true, Bool.false_and, Bool.and_false, Bool.false_eq_true, ↓reduceIte, $ls,*])

/-- `revert` each of the variables that is still there. -/
syntax "try_revert" (ppSpace colGt ident)* : tactic
macro_rules
  | `(tactic| try_revert) => `(tactic| skip)
  | `(tactic| try_revert $x $xs*) => `(tactic| ((try revert $x); try_revert $xs*))

/-- Close what `frame_simp` leaves: split it at every condition, and decide
each case over all values of the fields `xs`. A case is `True`, a
condition on the fields, or a step that the frame does not allow, which
the conditions of the case rule out. -/
syntax "frame_close" (ppSpace colGt ident)* : tactic
macro_rules
  | `(tactic| frame_close $xs*) => `(tactic| (
      repeat' (split <;> (try frame_simp))
      all_goals first
        | trivial
        | (try_revert $xs*; decide)
        | (exfalso; try_revert $xs*; decide)))

/-! ## Instructions that do not touch memory -/

/-- An instruction that neither reads nor writes memory: whatever memory
holds, the engine does the same, and leaves memory as it was. Every
floating-point, vector and checksum instruction on the whitelist is one,
and so is everything else on it but the loads and the stores
(`Reads.lean`). -/
def Quiet (j : Arm64.Instr) : Prop :=
  ∀ (prog : Program) (s : State) (m : Arm64.Memory),
    prog.evalInst j (s.setMem m) = (prog.evalInst j s).setMem m

/-- What `Quiet` says, for a state and a memory. -/
theorem Quiet.eq {j : Arm64.Instr} (h : Quiet j) (prog : Program) (s : State)
    (m : Arm64.Memory) : prog.evalInst j (s.setMem m) = (prog.evalInst j s).setMem m :=
  h prog s m

theorem Quiet.of {j : Arm64.Instr}
    (h : ∀ (prog : Program) (s : State) (m : Arm64.Memory),
      prog.evalInst j (s.setMem m) = (prog.evalInst j s).setMem m) : Quiet j := h

/-- A choice between two states, under a condition that does not look at
memory. -/
theorem quiet_ite {c c' : Prop} [Decidable c] [Decidable c'] {a b a' b' : State} {m : Arm64.Memory}
    (hc : c' = c) (h1 : a' = a.setMem m) (h2 : b' = b.setMem m) :
    (if c' then a' else b') = (if c then a else b).setMem m := by
  subst hc h1 h2
  split <;> rfl

theorem quiet_sat (s : State) (m : Arm64.Memory) (rd : BitVec 5) (r : Except String (BitVec 128))
    (f : Option (BitVec 32)) :
    Arm64.applySimdSatResult (s.setMem m) rd r f =
      (Arm64.applySimdSatResult s rd r f).setMem m := by
  cases r <;> cases f <;> rfl

theorem quiet_simd (s : State) (m : Arm64.Memory) (rd : BitVec 5) (r : Except String (BitVec 128)) :
    Arm64.applySimdResult (s.setMem m) rd r = (Arm64.applySimdResult s rd r).setMem m := by
  cases r <;> rfl

/-- Prove `Quiet j` for an instruction whose meaning does not mention
memory. The state with other memory gets a name, and what the engine reads
of it (registers, flags, the pc) is rewritten to what it reads of the
state itself, so that the two sides make the same choices. Then go down
the engine's definition, one choice after the other; at the end the two
sides are the same state but for the order in which memory and the rest
were set. -/
syntax "quiet" (" [" Lean.Parser.Tactic.simpLemma,+ "]")? : tactic
macro_rules
  | `(tactic| quiet) => `(tactic| quiet [Program.evalInst])
  | `(tactic| quiet [$ls,*]) => `(tactic| (
      refine Quiet.of ?_
      intro prog s m
      simp only [Program.evalInst, Arm64.execInstWithSvc, $ls,*]
      generalize hs' : Arm64.State.setMem s m = s'
      have e1 : ∀ r, Arm64.State.readVReg128 s' r = Arm64.State.readVReg128 s r := by
        subst hs'; intro r; rfl
      have e2 : ∀ r, Arm64.State.readVReg64 s' r = Arm64.State.readVReg64 s r := by
        subst hs'; intro r; rfl
      have e3 : ∀ r, Arm64.State.readVReg32 s' r = Arm64.State.readVReg32 s r := by
        subst hs'; intro r; rfl
      have e4 : ∀ r, Arm64.State.readReg64 s' r = Arm64.State.readReg64 s r := by
        subst hs'; intro r; rfl
      have e5 : ∀ r, Arm64.State.readReg32 s' r = Arm64.State.readReg32 s r := by
        subst hs'; intro r; rfl
      have e6 : ∀ w r, Arm64.State.readReg s' w r = Arm64.State.readReg s w r := by
        subst hs'; intro w r; rfl
      have e7 : Arm64.State.pstate s' = Arm64.State.pstate s := by subst hs'; rfl
      have e8 : Arm64.State.fpsr s' = Arm64.State.fpsr s := by subst hs'; rfl
      have e9 : Arm64.State.pc s' = Arm64.State.pc s := by subst hs'; rfl
      have e10 : Arm64.State.sp s' = Arm64.State.sp s := by subst hs'; rfl
      try simp only [e1, e2, e3, e4, e5, e6, e7, e8, e9, e10]
      clear e1 e2 e3 e4 e5 e6 e7 e8 e9 e10
      subst hs'
      repeat' first
        | exact quiet_sat _ _ _ _ _
        | exact quiet_simd _ _ _ _
        | apply quiet_ite rfl
        | rfl
        | split))

/-! Each kind of floating-point, vector and checksum instruction that the
checker's decoder reads does not touch memory, whatever its fields are:
also where the engine says that the encoding is none. -/

theorem quiet_crc32 (c : Bool) (sz : Arm64.MemWidth) (rd rn rm : Arm64.Reg) :
    Quiet (.crc32 c sz rd rn rm) := by quiet
theorem quiet_aes (op : Arm64.AesOp) (rd rn : BitVec 5) : Quiet (.aes op rd rn) := by quiet
theorem quiet_fmovGprVec (sf : Bool) (ftype rmode : BitVec 2) (op : BitVec 3) (rn rd : BitVec 5) :
    Quiet (.fmovGprVec sf ftype rmode op rn rd) := by quiet
theorem quiet_simdImmShift (q op : Bool) (immh : BitVec 4) (immb : BitVec 3) (opc rn rd : BitVec 5) :
    Quiet (.simdImmShift q op immh immb opc rn rd) := by quiet
theorem quiet_simdTbl (q : Bool) (rm : BitVec 5) (len : BitVec 2) (isTbx : Bool) (rn rd : BitVec 5) :
    Quiet (.simdTbl q rm len isTbx rn rd) := by quiet
theorem quiet_simdAddpScalar (rn rd : BitVec 5) : Quiet (.simdAddpScalar rn rd) := by quiet
theorem quiet_simdDupScalar (imm5 rn rd : BitVec 5) : Quiet (.simdDupScalar imm5 rn rd) := by quiet
theorem quiet_simdInsDup (q op : Bool) (imm5 : BitVec 5) (imm4 : BitVec 4) (rn rd : BitVec 5) :
    Quiet (.simdInsDup q op imm5 imm4 rn rd) := by quiet
theorem quiet_simdThreeSame (q u : Bool) (size : BitVec 2) (rm op rn rd : BitVec 5) :
    Quiet (.simdThreeSame q u size rm op rn rd) := by quiet
theorem quiet_simdTwoRegMisc (q u : Bool) (size : BitVec 2) (op rn rd : BitVec 5) :
    Quiet (.simdTwoRegMisc q u size op rn rd) := by quiet
theorem quiet_simdAcrossLanes (q u : Bool) (size : BitVec 2) (op rn rd : BitVec 5) :
    Quiet (.simdAcrossLanes q u size op rn rd) := by quiet
theorem quiet_simdPermute (q : Bool) (size : BitVec 2) (rm : BitVec 5) (op : BitVec 3) (rn rd : BitVec 5) :
    Quiet (.simdPermute q size rm op rn rd) := by quiet
theorem quiet_simdExt (q : Bool) (rm : BitVec 5) (imm4 : BitVec 4) (rn rd : BitVec 5) :
    Quiet (.simdExt q rm imm4 rn rd) := by quiet
theorem quiet_simdPmull (q is64 : Bool) (rm rn rd : BitVec 5) :
    Quiet (.simdPmull q is64 rm rn rd) := by quiet
theorem quiet_simdThreeDiff (q u : Bool) (size : BitVec 2) (rm : BitVec 5) (op : BitVec 4) (rn rd : BitVec 5) :
    Quiet (.simdThreeDiff q u size rm op rn rd) := by quiet
theorem quiet_cryptoSha2Reg (op rn rd : BitVec 5) : Quiet (.cryptoSha2Reg op rn rd) := by quiet
theorem quiet_cryptoSha3Reg (op : BitVec 3) (rm rn rd : BitVec 5) :
    Quiet (.cryptoSha3Reg op rm rn rd) := by quiet
theorem quiet_cryptoSha512Reg2 (rn rd : BitVec 5) : Quiet (.cryptoSha512Reg2 rn rd) := by quiet
theorem quiet_cryptoSha512Reg3 (op : BitVec 2) (rm rn rd : BitVec 5) :
    Quiet (.cryptoSha512Reg3 op rm rn rd) := by quiet
theorem quiet_cryptoSha3FourReg (isBcax : Bool) (rm ra rn rd : BitVec 5) :
    Quiet (.cryptoSha3FourReg isBcax rm ra rn rd) := by quiet
theorem quiet_cryptoXar (rm : BitVec 5) (imm6 : BitVec 6) (rn rd : BitVec 5) :
    Quiet (.cryptoXar rm imm6 rn rd) := by quiet
theorem quiet_fpDataProc1 (ftype : BitVec 2) (op : BitVec 6) (rn rd : BitVec 5) :
    Quiet (.fpDataProc1 ftype op rn rd) := by quiet
theorem quiet_fpDataProc2 (ftype : BitVec 2) (rm : BitVec 5) (op : BitVec 4) (rn rd : BitVec 5) :
    Quiet (.fpDataProc2 ftype rm op rn rd) := by quiet
theorem quiet_fpCompare (ftype : BitVec 2) (rm : BitVec 5) (op : BitVec 2) (rn op2 : BitVec 5) :
    Quiet (.fpCompare ftype rm op rn op2) := by quiet
theorem quiet_fpImm (ftype : BitVec 2) (imm8 : BitVec 8) (rd : BitVec 5) :
    Quiet (.fpImm ftype imm8 rd) := by quiet
theorem quiet_fpCondCompare (ftype : BitVec 2) (rm : BitVec 5) (cond : BitVec 4) (rn : BitVec 5)
    (op : Bool) (nzcv : BitVec 4) : Quiet (.fpCondCompare ftype rm cond rn op nzcv) := by quiet
theorem quiet_fpCondSelect (ftype : BitVec 2) (rm : BitVec 5) (cond : BitVec 4) (rn rd : BitVec 5) :
    Quiet (.fpCondSelect ftype rm cond rn rd) := by quiet
theorem quiet_fpDataProc3 (ftype : BitVec 2) (o1 : Bool) (rm : BitVec 5) (o0 : Bool) (ra rn rd : BitVec 5) :
    Quiet (.fpDataProc3 ftype o1 rm o0 ra rn rd) := by quiet
theorem quiet_fpFixedConv (sf : Bool) (ftype rmode : BitVec 2) (op : BitVec 3) (scale : BitVec 6)
    (rn rd : BitVec 5) : Quiet (.fpFixedConv sf ftype rmode op scale rn rd) := by quiet

/- From here on `Quiet` is not unfolded by itself: two instructions of
different kinds are told apart without looking at what the engine does. -/
attribute [irreducible] Quiet

/-- `Quiet` for the instruction at hand: it is of one of the kinds above. -/
syntax "vec_quiet" : tactic
macro_rules
  | `(tactic| vec_quiet) => `(tactic| first
      | exact quiet_crc32 _ _ _ _ _
      | exact quiet_aes _ _ _
      | exact quiet_fmovGprVec _ _ _ _ _ _
      | exact quiet_simdImmShift _ _ _ _ _ _ _
      | exact quiet_simdTbl _ _ _ _ _ _
      | exact quiet_simdAddpScalar _ _
      | exact quiet_simdDupScalar _ _ _
      | exact quiet_simdInsDup _ _ _ _ _ _
      | exact quiet_simdThreeSame _ _ _ _ _ _ _
      | exact quiet_simdTwoRegMisc _ _ _ _ _ _
      | exact quiet_simdAcrossLanes _ _ _ _ _ _
      | exact quiet_simdPermute _ _ _ _ _ _
      | exact quiet_simdExt _ _ _ _ _
      | exact quiet_simdPmull _ _ _ _ _
      | exact quiet_simdThreeDiff _ _ _ _ _ _ _
      | exact quiet_cryptoSha2Reg _ _ _
      | exact quiet_cryptoSha3Reg _ _ _ _
      | exact quiet_cryptoSha512Reg2 _ _
      | exact quiet_cryptoSha512Reg3 _ _ _ _
      | exact quiet_cryptoSha3FourReg _ _ _ _ _
      | exact quiet_cryptoXar _ _ _ _
      | exact quiet_fpDataProc1 _ _ _ _
      | exact quiet_fpDataProc2 _ _ _ _ _
      | exact quiet_fpCompare _ _ _ _ _
      | exact quiet_fpImm _ _ _
      | exact quiet_fpCondCompare _ _ _ _ _ _
      | exact quiet_fpCondSelect _ _ _ _ _
      | exact quiet_fpDataProc3 _ _ _ _ _ _ _
      | exact quiet_fpFixedConv _ _ _ _ _ _ _)

/-! ## One theorem per kind of instruction -/

set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 4096

section
variable (prog : Program) (s : State)

theorem crc_frame (c : Bool) (sz : Arm64.MemWidth) (rd : BitVec 5) (rn rm : Arm64.Reg) :
    VecFrame (zr rd) s (prog.evalInst (.crc32 c sz (Arm64.Reg.fromZRBits rd) rn rm) s) := by
  frame_simp

theorem aes_frame (op : Arm64.AesOp) (rd rn : BitVec 5) :
    VecFrame XZR s (prog.evalInst (.aes op rd rn) s) := by
  frame_simp

theorem fmovTo_frame (sf : Bool) (ftype rmode : BitVec 2) (op : BitVec 3) (rn rd : BitVec 5)
    (h : fmovToGpr (bn sf) ftype.toNat rmode.toNat op.toNat = true) :
    VecFrame (zr rd) s (prog.evalInst (.fmovGprVec sf ftype rmode op rn rd) s) := by
  frame_simp
  frame_close sf ftype rmode op

theorem fmovFrom_frame (sf : Bool) (ftype rmode : BitVec 2) (op : BitVec 3) (rn rd : BitVec 5)
    (h : fmovFromGpr (bn sf) ftype.toNat rmode.toNat op.toNat = true) :
    VecFrame XZR s (prog.evalInst (.fmovGprVec sf ftype rmode op rn rd) s) := by
  -- The branches that write a general-purpose register are not taken.
  have h6 : (op == 6#3) = false := by revert h; revert sf ftype rmode op; decide
  have h01 : (op == 0#3 || op == 1#3) = false := by revert h; revert sf ftype rmode op; decide
  have h45 : (rmode == 0#2 && (op == 4#3 || op == 5#3)) = false := by
    revert h; revert sf ftype rmode op; decide
  frame_simp [h6, h01, h45]
  frame_close sf ftype rmode op

theorem immShift_frame (q op : Bool) (immh : BitVec 4) (immb : BitVec 3) (opc rn rd : BitVec 5)
    (h : okImmShift (bn q) (bn op) immh.toNat opc.toNat = true) :
    VecFrame XZR s (prog.evalInst (.simdImmShift q op immh immb opc rn rd) s) := by
  frame_simp
  frame_close q op immh opc

theorem tbl_frame (q : Bool) (rm : BitVec 5) (len : BitVec 2) (isTbx : Bool) (rn rd : BitVec 5) :
    VecFrame XZR s (prog.evalInst (.simdTbl q rm len isTbx rn rd) s) := by
  frame_simp

theorem addpScalar_frame (rn rd : BitVec 5) :
    VecFrame XZR s (prog.evalInst (.simdAddpScalar rn rd) s) := by
  frame_simp

theorem dupScalar_frame (imm5 rn rd : BitVec 5) (h : ¬ imm5.toNat % 16 = 0) :
    VecFrame XZR s (prog.evalInst (.simdDupScalar imm5 rn rd) s) := by
  frame_simp
  frame_close imm5

theorem insTo_frame (q op : Bool) (imm5 : BitVec 5) (imm4 : BitVec 4) (rn rd : BitVec 5)
    (h : insToGpr (bn q) (bn op) imm5.toNat imm4.toNat = true) :
    VecFrame (zr rd) s (prog.evalInst (.simdInsDup q op imm5 imm4 rn rd) s) := by
  frame_simp
  frame_close q op imm5 imm4

theorem insFrom_frame (q op : Bool) (imm5 : BitVec 5) (imm4 : BitVec 4) (rn rd : BitVec 5)
    (h : insFromGpr (bn q) (bn op) imm5.toNat imm4.toNat = true) :
    VecFrame XZR s (prog.evalInst (.simdInsDup q op imm5 imm4 rn rd) s) := by
  -- `umov` and `smov`, which write a general-purpose register, are not.
  have h7 : (!op && imm4 == 7#4) = false := by revert h; revert q op imm5 imm4; decide
  have h5 : (!op && imm4 == 5#4) = false := by revert h; revert q op imm5 imm4; decide
  frame_simp [h7, h5]
  frame_close q op imm5 imm4

theorem insVec_frame (q op : Bool) (imm5 : BitVec 5) (imm4 : BitVec 4) (rn rd : BitVec 5)
    (h : insVec (bn q) (bn op) imm5.toNat imm4.toNat = true) :
    VecFrame XZR s (prog.evalInst (.simdInsDup q op imm5 imm4 rn rd) s) := by
  -- `umov` and `smov`, which write a general-purpose register, are not.
  have h7 : (!op && imm4 == 7#4) = false := by revert h; revert q op imm5 imm4; decide
  have h5 : (!op && imm4 == 5#4) = false := by revert h; revert q op imm5 imm4; decide
  frame_simp [h7, h5]
  frame_close q op imm5 imm4

theorem threeSame_frame (q u : Bool) (size : BitVec 2) (rm op rn rd : BitVec 5)
    (h : okThreeSame (bn q) (bn u) size.toNat op.toNat = true) :
    VecFrame XZR s (prog.evalInst (.simdThreeSame q u size rm op rn rd) s) := by
  frame_simp
  frame_close q u size op

theorem twoMisc_frame (q u : Bool) (size : BitVec 2) (op rn rd : BitVec 5)
    (h : okTwoMisc (bn q) (bn u) size.toNat op.toNat = true) :
    VecFrame XZR s (prog.evalInst (.simdTwoRegMisc q u size op rn rd) s) := by
  frame_simp
  frame_close q u size op

theorem across_frame (q u : Bool) (size : BitVec 2) (op rn rd : BitVec 5)
    (h : okAcross (bn q) (bn u) size.toNat op.toNat = true) :
    VecFrame XZR s (prog.evalInst (.simdAcrossLanes q u size op rn rd) s) := by
  frame_simp
  frame_close q u size op

theorem permute_frame (q : Bool) (size : BitVec 2) (rm : BitVec 5) (op : BitVec 3) (rn rd : BitVec 5)
    (h : ¬ ((op.toNat = 0 ∨ op.toNat = 4) ∨ (size.toNat = 3 ∧ bn q = 0))) :
    VecFrame XZR s (prog.evalInst (.simdPermute q size rm op rn rd) s) := by
  frame_simp
  frame_close q size op

theorem ext_frame (q : Bool) (rm : BitVec 5) (imm4 : BitVec 4) (rn rd : BitVec 5)
    (h : ¬ (bn q = 0 ∧ 8 ≤ imm4.toNat)) :
    VecFrame XZR s (prog.evalInst (.simdExt q rm imm4 rn rd) s) := by
  frame_simp
  frame_close q imm4

theorem pmull_frame (q is64 : Bool) (rm rn rd : BitVec 5) :
    VecFrame XZR s (prog.evalInst (.simdPmull q is64 rm rn rd) s) := by
  frame_simp

theorem threeDiff_frame (q u : Bool) (size : BitVec 2) (rm : BitVec 5) (op : BitVec 4) (rn rd : BitVec 5)
    (h : Arm64.validSimdThreeDiff size op = true) :
    VecFrame XZR s (prog.evalInst (.simdThreeDiff q u size rm op rn rd) s) := by
  frame_simp
  frame_close size op

theorem sha2_frame (op rn rd : BitVec 5) (h : op.toNat ≤ 2) :
    VecFrame XZR s (prog.evalInst (.cryptoSha2Reg op rn rd) s) := by
  frame_simp
  exact sha2_isOk op _ _ h

theorem sha3_frame (op : BitVec 3) (rm rn rd : BitVec 5) (h : ¬ op.toNat = 7) :
    VecFrame XZR s (prog.evalInst (.cryptoSha3Reg op rm rn rd) s) := by
  frame_simp
  exact sha3_isOk op _ _ _ h

theorem sha512su0_frame (rn rd : BitVec 5) :
    VecFrame XZR s (prog.evalInst (.cryptoSha512Reg2 rn rd) s) := by
  frame_simp

theorem sha512_frame (op : BitVec 2) (rm rn rd : BitVec 5) :
    VecFrame XZR s (prog.evalInst (.cryptoSha512Reg3 op rm rn rd) s) := by
  frame_simp

theorem eor3_frame (isBcax : Bool) (rm ra rn rd : BitVec 5) :
    VecFrame XZR s (prog.evalInst (.cryptoSha3FourReg isBcax rm ra rn rd) s) := by
  frame_simp

theorem xar_frame (rm : BitVec 5) (imm6 : BitVec 6) (rn rd : BitVec 5) :
    VecFrame XZR s (prog.evalInst (.cryptoXar rm imm6 rn rd) s) := by
  frame_simp

theorem fp1_frame (ftype : BitVec 2) (op : BitVec 6) (rn rd : BitVec 5)
    (h : okFp1 ftype.toNat op.toNat = true) :
    VecFrame XZR s (prog.evalInst (.fpDataProc1 ftype op rn rd) s) := by
  frame_simp
  frame_close ftype op

theorem fp2_frame (ftype : BitVec 2) (rm : BitVec 5) (op : BitVec 4) (rn rd : BitVec 5)
    (h : ftype.toNat < 2 ∧ op.toNat ≤ 8) :
    VecFrame XZR s (prog.evalInst (.fpDataProc2 ftype rm op rn rd) s) := by
  frame_simp
  frame_close ftype op

theorem fpCompare_frame (ftype : BitVec 2) (rm : BitVec 5) (op : BitVec 2) (rn op2 : BitVec 5)
    (h : ftype.toNat < 2 ∧ op.toNat = 0 ∧
      (op2.toNat = 0 ∨ op2.toNat = 8 ∨ op2.toNat = 16 ∨ op2.toNat = 24)) :
    VecFrame XZR s (prog.evalInst (.fpCompare ftype rm op rn op2) s) := by
  frame_simp
  frame_close ftype op op2

theorem fpImm_frame (ftype : BitVec 2) (imm8 : BitVec 8) (rd : BitVec 5) (h : ftype.toNat < 2) :
    VecFrame XZR s (prog.evalInst (.fpImm ftype imm8 rd) s) := by
  frame_simp
  frame_close ftype

theorem fpCondCompare_frame (ftype : BitVec 2) (rm : BitVec 5) (cond : BitVec 4) (rn : BitVec 5)
    (op : Bool) (nzcv : BitVec 4) (h : ftype.toNat < 2) :
    VecFrame XZR s (prog.evalInst (.fpCondCompare ftype rm cond rn op nzcv) s) := by
  frame_simp
  frame_close ftype

theorem fpCondSelect_frame (ftype : BitVec 2) (rm : BitVec 5) (cond : BitVec 4) (rn rd : BitVec 5)
    (h : ftype.toNat < 2) :
    VecFrame XZR s (prog.evalInst (.fpCondSelect ftype rm cond rn rd) s) := by
  frame_simp
  frame_close ftype

theorem fp3_frame (ftype : BitVec 2) (o1 : Bool) (rm : BitVec 5) (o0 : Bool) (ra rn rd : BitVec 5)
    (h : ftype.toNat < 2) :
    VecFrame XZR s (prog.evalInst (.fpDataProc3 ftype o1 rm o0 ra rn rd) s) := by
  frame_simp
  frame_close ftype

set_option maxHeartbeats 2000000 in
theorem fixedTo_frame (sf : Bool) (ftype rmode : BitVec 2) (op : BitVec 3) (scale : BitVec 6)
    (rn rd : BitVec 5) (h : okFixed true (bn sf) ftype.toNat rmode.toNat op.toNat scale.toNat = true) :
    VecFrame (zr rd) s (prog.evalInst (.fpFixedConv sf ftype rmode op scale rn rd) s) := by
  frame_simp
  frame_close sf ftype rmode op scale

set_option maxHeartbeats 2000000 in
theorem fixedFrom_frame (sf : Bool) (ftype rmode : BitVec 2) (op : BitVec 3) (scale : BitVec 6)
    (rn rd : BitVec 5) (h : okFixed false (bn sf) ftype.toNat rmode.toNat op.toNat scale.toNat = true) :
    VecFrame XZR s (prog.evalInst (.fpFixedConv sf ftype rmode op scale rn rd) s) := by
  -- The conversions into a general-purpose register are not taken.
  have h3 : (rmode == 3#2 && (op == 0#3 || op == 1#3)) = false := by
    revert h; revert sf ftype rmode op scale; decide
  frame_simp [h3]
  frame_close sf ftype rmode op scale

end

end SfiArm64
