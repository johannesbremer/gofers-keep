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

/-- The whitelist. The comment on each case gives the assembly it matches. -/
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
  -- The 32-bit forms of the arithmetic above. They write the low half of
  -- the destination and clear the upper half. An encoding with a field
  -- that no 32-bit form has (a shift by 32 or more, a move into the upper
  -- half) is refused.
  -- and/bic/orr/orn/eor/eon/ands/bics wd, wn, wm, shift #amount
  else if w &&& 0x9F000000#32 = 0x0A000000#32 then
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
  else none

/-- May the instruction word `w` be placed at address `a` of the code cache? -/
def acceptsWord (L : Layout) (a : Nat) (w : Word) : Bool :=
  match decode w with
  | some i => accepts L a i
  | none => false

end Sfi
