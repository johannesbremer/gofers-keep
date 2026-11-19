/-
  The checker on real instruction words.

  `decode` reads a 32-bit arm64 instruction word and gives the instruction of
  `Sfi.Rules` it stands for, for a small whitelist of encodings. Every other
  word is refused. `acceptsWord` is the checker the nucleus has to implement.

  The whitelist is what the translator may emit, not what a compiler emits:
  the translator rewrites every guest instruction, so it can keep to these
  forms. In particular there is no `svc` and no cache-maintenance
  instruction: translated code enters the nucleus by jumping to a trampoline.

  Register field 31 means `sp` in some encodings and the zero register in
  others. Where it means `sp` the word is refused. Where it means the zero
  register it becomes `XZR`, one more register that no rule relies on.

  The decoder repeats the conditions under which an encoding exists, so
  that it reads no word that a CPU does not execute. One condition it leaves
  out: which bit masks a logical instruction with an immediate can have. A
  word with a mask that does not exist is read here and is undefined on a
  CPU.

  Definitions only, so that developments on other machines can import it.
-/
import Sfi.Rules

namespace Sfi

/-- The zero register, for encodings where register field 31 means it. -/
abbrev XZR : Reg := 32

abbrev Word := BitVec 32

/-- Bits `lo` to `lo + len - 1` of a word. -/
def fld (w : Word) (lo len : Nat) : Nat := (w.extractLsb' lo len).toNat

/-- A register field in which 31 means `sp`. -/
def regSp (w : Word) (lo : Nat) : Option Reg :=
  if fld w lo 5 = 31 then none else some (fld w lo 5)

/-- A register field in which 31 means the zero register. -/
def regZr (w : Word) (lo : Nat) : Reg :=
  if fld w lo 5 = 31 then XZR else fld w lo 5

/-- A branch offset in bytes: a signed field counting instructions. -/
def brOff (w : Word) (lo len : Nat) : Int := (w.extractLsb' lo len).toInt * 4

/-- The whitelist, third part. -/
def decodeRest (w : Word) : Option Instr :=
  -- tbz/tbnz xt, #bit, label
  if w &&& 0x7E000000#32 = 0x36000000#32 then
    some (.bcond w.toNat (brOff w 5 14))
  -- add/sub xd, xn, wm|xm, extend #amount   and   adds/subs, where the
  -- destination is none of the registers the guards are for
  else if w &&& 0x1FE00000#32 = 0x0B200000#32 then
    if 4 < fld w 10 3 then none
    else
      match regSp w 5 with
      | some n =>
        if fld w 29 1 = 1 then some (.alu w.toNat (regZr w 0) n (regZr w 16))
        else
          match regSp w 0 with
          | some d => some (.alu w.toNat d n (regZr w 16))
          | none => none
      | none => none
  -- adc/adcs/sbc/sbcs xd, xn, xm
  else if w &&& 0x1FE0FC00#32 = 0x1A000000#32 then
    some (.alu w.toNat (regZr w 0) (regZr w 5) (regZr w 16))
  -- ccmp/ccmn xn, xm|#imm, #nzcv, cond: writes the flags only
  else if w &&& 0x3FE00410#32 = 0x3A400000#32 then
    some (.alu w.toNat XZR (regZr w 5) (regZr w 5))
  -- extr xd, xn, xm, #lsb, which includes rotation by a constant
  else if w &&& 0x7F800000#32 = 0x13800000#32 then
    if fld w 31 1 ≠ fld w 22 1 ∨ fld w 21 1 = 1 then none
    else if fld w 31 1 = 0 ∧ 32 ≤ fld w 10 6 then none
    else some (.alu w.toNat (regZr w 0) (regZr w 5) (regZr w 16))
  -- rbit/rev16/rev32/rev/clz/cls xd, xn
  else if w &&& 0x7FFF0000#32 = 0x5AC00000#32 then
    if fld w 10 6 ≤ 2 ∨ (fld w 10 6 = 3 ∧ fld w 31 1 = 1) ∨ fld w 10 6 = 4 ∨ fld w 10 6 = 5 then
      some (.alu w.toNat (regZr w 0) (regZr w 5) (regZr w 5))
    else none
  -- udiv/sdiv/lslv/lsrv/asrv/rorv xd, xn, xm
  else if w &&& 0x7FE00000#32 = 0x1AC00000#32 then
    if fld w 10 6 = 2 ∨ fld w 10 6 = 3 ∨ (8 ≤ fld w 10 6 ∧ fld w 10 6 ≤ 11) then
      some (.alu w.toNat (regZr w 0) (regZr w 5) (regZr w 16))
    else none
  -- mrs xt, nzcv: the flags into a register. No other system register.
  else if w &&& 0xFFFFFFE0#32 = 0xD53B4200#32 then
    some (.alu w.toNat (regZr w 0) XZR XZR)
  -- msr nzcv, xt: a register into the flags
  else if w &&& 0xFFFFFFE0#32 = 0xD51B4200#32 then
    some (.alu w.toNat XZR (regZr w 0) (regZr w 0))
  else none

/-- The whitelist, second part. -/
def decodeMore (w : Word) : Option Instr :=
  -- The 32-bit forms of the arithmetic above. They write the low half of
  -- the destination and clear the upper half. An encoding with a field
  -- that no 32-bit form has (a shift by 32 or more, a move into the upper
  -- half) is refused.
  -- and/bic/orr/orn/eor/eon/ands/bics wd, wn, wm, shift #amount
  if w &&& 0x9F000000#32 = 0x0A000000#32 then
    if fld w 10 6 < 32 then some (.alu w.toNat (regZr w 0) (regZr w 5) (regZr w 16)) else none
  -- add/adds/sub/subs wd, wn, wm, shift #amount
  else if w &&& 0x9F200000#32 = 0x0B000000#32 then
    if fld w 22 2 = 3 then none
    else if fld w 10 6 < 32 then some (.alu w.toNat (regZr w 0) (regZr w 5) (regZr w 16))
    else none
  -- add/sub wd, wn, #imm   and   adds/subs wd, wn, #imm
  else if w &&& 0x9F800000#32 = 0x11000000#32 then
    match regSp w 5 with
    | some n =>
      if fld w 29 1 = 1 then some (.alu w.toNat (regZr w 0) n n)
      else
        match regSp w 0 with
        | some d => some (.alu w.toNat d n n)
        | none => none
    | none => none
  -- movn/movz/movk wd, #imm16, lsl #shift
  else if w &&& 0x9F800000#32 = 0x12800000#32 then
    if fld w 29 2 = 1 then none
    else if fld w 21 2 < 2 then some (.alu w.toNat (regZr w 0) (regZr w 0) (regZr w 0))
    else none
  -- cbz/cbnz wt
  else if w &&& 0xFE000000#32 = 0x34000000#32 then
    some (.bcond w.toNat (brOff w 5 19))
  -- More arithmetic, in 64-bit and 32-bit forms. All of it writes one
  -- register, or the flags.
  -- and/orr/eor xd, xn, #mask   and   ands xd, xn, #mask
  else if w &&& 0x1F800000#32 = 0x12000000#32 then
    if fld w 31 1 = 0 ∧ fld w 22 1 = 1 then none
    else if fld w 29 2 = 3 then some (.alu w.toNat (regZr w 0) (regZr w 5) (regZr w 5))
    else
      match regSp w 0 with
      | some d => some (.alu w.toNat d (regZr w 5) (regZr w 5))
      | none => none
  -- sbfm/bfm/ubfm xd, xn, #immr, #imms: shifts by a constant, sign and
  -- zero extension, moves of bit fields
  else if w &&& 0x1F800000#32 = 0x13000000#32 then
    if fld w 29 2 = 3 ∨ fld w 31 1 ≠ fld w 22 1 then none
    else if fld w 31 1 = 0 ∧ (32 ≤ fld w 16 6 ∨ 32 ≤ fld w 10 6) then none
    else some (.alu w.toNat (regZr w 0) (regZr w 5) (regZr w 5))
  -- csel/csinc/csinv/csneg xd, xn, xm, cond
  else if w &&& 0x3FE00800#32 = 0x1A800000#32 then
    some (.alu w.toNat (regZr w 0) (regZr w 5) (regZr w 16))
  -- madd/msub xd, xn, xm, xa   and the long and high multiplications
  else if w &&& 0x7F000000#32 = 0x1B000000#32 then
    if fld w 21 3 = 0 ∨
        (fld w 31 1 = 1 ∧ (fld w 21 3 = 1 ∨ fld w 21 3 = 5 ∨
          ((fld w 21 3 = 2 ∨ fld w 21 3 = 6) ∧ fld w 15 1 = 0 ∧ fld w 10 5 = 31))) then
      some (.alu w.toNat (regZr w 0) (regZr w 5) (regZr w 16))
    else none
  else decodeRest w

/-- The whitelist. The comment on each case gives the assembly it matches.
It is written in three parts, `decode`, `decodeMore` and `decodeRest`, each
continuing where the one before found no match. -/
def decode (w : Word) : Option Instr :=
  -- add xd, xn, wm, uxtw #sh
  if w &&& 0xFFE0E000#32 = 0x8B204000#32 then
    match regSp w 0, regSp w 5 with
    | some d, some n => if fld w 10 3 ≤ 4 then some (.addUxtw d n (regZr w 16) (fld w 10 3)) else none
    | _, _ => none
  -- ldr/str (any size, zero-extending) xt, [xn, #off]
  else if w &&& 0x3F000000#32 = 0x39000000#32 then
    match regSp w 5 with
    | some b =>
      let m := Mode.imm b (fld w 10 12 * 2 ^ fld w 30 2)
      if fld w 22 2 = 0 then some (.str (regZr w 0) m)
      else if fld w 22 2 = 1 then some (.ldr (regZr w 0) m)
      else none
    | none => none
  -- ldr/str (any size, zero-extending) xt, [xn, wm, uxtw]
  else if w &&& 0x3F20FC00#32 = 0x38204800#32 then
    match regSp w 5 with
    | some b =>
      let m := Mode.uxtw b (regZr w 16)
      if fld w 22 2 = 0 then some (.str (regZr w 0) m)
      else if fld w 22 2 = 1 then some (.ldr (regZr w 0) m)
      else none
    | none => none
  -- mov xd, xm
  else if w &&& 0xFFE0FFE0#32 = 0xAA0003E0#32 then
    some (.mov (regZr w 0) (regZr w 16))
  -- and/bic/orr/orn/eor/eon/ands/bics xd, xn, xm, shift #amount
  else if w &&& 0x9F000000#32 = 0x8A000000#32 then
    some (.alu w.toNat (regZr w 0) (regZr w 5) (regZr w 16))
  -- add/adds/sub/subs xd, xn, xm, shift #amount
  else if w &&& 0x9F200000#32 = 0x8B000000#32 then
    if fld w 22 2 = 3 then none
    else some (.alu w.toNat (regZr w 0) (regZr w 5) (regZr w 16))
  -- add/sub xd, xn, #imm   and   adds/subs xd, xn, #imm
  else if w &&& 0x9F800000#32 = 0x91000000#32 then
    match regSp w 5 with
    | some n =>
      if fld w 29 1 = 1 then some (.alu w.toNat (regZr w 0) n n)
      else
        match regSp w 0 with
        | some d => some (.alu w.toNat d n n)
        | none => none
    | none => none
  -- movn/movz/movk xd, #imm16, lsl #shift
  else if w &&& 0x9F800000#32 = 0x92800000#32 then
    if fld w 29 2 = 1 then none
    else some (.alu w.toNat (regZr w 0) (regZr w 0) (regZr w 0))
  -- b
  else if w &&& 0xFC000000#32 = 0x14000000#32 then
    some (.b (brOff w 0 26))
  -- bl
  else if w &&& 0xFC000000#32 = 0x94000000#32 then
    some (.bl (brOff w 0 26))
  -- b.cond
  else if w &&& 0xFF000010#32 = 0x54000000#32 then
    some (.bcond (fld w 0 4) (brOff w 5 19))
  -- cbz/cbnz xt
  else if w &&& 0xFE000000#32 = 0xB4000000#32 then
    some (.bcond w.toNat (brOff w 5 19))
  -- br xn
  else if w &&& 0xFFFFFC1F#32 = 0xD61F0000#32 then
    some (.br (regZr w 5))
  -- blr xn
  else if w &&& 0xFFFFFC1F#32 = 0xD63F0000#32 then
    some (.blr (regZr w 5))
  -- ret (through x30)
  else if w = 0xD65F03C0#32 then
    some .ret
  else decodeMore w

/-- May the instruction word `w` be placed at address `a` of the code cache? -/
def acceptsWord (L : Layout) (a : Nat) (w : Word) : Bool :=
  match decode w with
  | some i => accepts L a i
  | none => false

end Sfi
