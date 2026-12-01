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
  that it reads no word that a CPU does not execute. For the bit mask of a
  logical instruction with an immediate it asks more than a CPU does
  (`maskOk`): the rotation has to be within the element, as in the model
  of the CPU that the proofs on arm64 are about.

  Definitions only, so that developments on other machines can import it.
-/
import Sfi.Rules

namespace Sfi

/-- The zero register, for encodings where register field 31 means it. -/
abbrev XZR : Reg := 32

abbrev Word := BitVec 32

/-- Bits `lo` to `lo + len - 1` of a word. -/
def fld (w : Word) (lo len : Nat) : Nat := (w.extractLsb' lo len).toNat

/-- The size of an element of a logical immediate's bit mask, less one:
the whole register with `N`, and otherwise what the leading ones of `imms`
say. 0 if they say none. -/
def maskLevels (n imms : Nat) : Nat :=
  if n = 1 then 63
  else if imms < 32 then 31
  else if imms < 48 then 15
  else if imms < 56 then 7
  else if imms < 60 then 3
  else if imms < 62 then 1
  else 0

/-- Is there a bit mask for the fields `N`, `imms` and `immr` of a logical
instruction with an immediate? The element may not be all ones: no CPU
has that word. And the rotation has to be within the element. A CPU does
execute a word whose rotation is beyond it, and ignores the bits that are
too many; but the model of the CPU that the proofs on arm64 are about
refuses such a word, and no assembler writes one. So it is not on the
whitelist, and the model and the machine do the same with every word that
is. (Found by running the whitelist on a CPU, `cpu/`.) -/
def maskOk (n imms immr : Nat) : Bool :=
  imms % (maskLevels n imms + 1) != maskLevels n imms && immr ≤ maskLevels n imms

/-- A register field in which 31 means `sp`. -/
def regSp (w : Word) (lo : Nat) : Option Reg :=
  if fld w lo 5 = 31 then none else some (fld w lo 5)

/-- A register field in which 31 means the zero register. -/
def regZr (w : Word) (lo : Nat) : Reg :=
  if fld w lo 5 = 31 then XZR else fld w lo 5

/-- A branch offset in bytes: a signed field counting instructions. -/
def brOff (w : Word) (lo len : Nat) : Int := (w.extractLsb' lo len).toInt * 4

/-! ## Floating point and vectors

The instructions of this part compute on the 32 SIMD and floating-point
registers. Some of them move a value between one of those and a
general-purpose register, or set the flags. None of them touches memory or
`sp`, so the rules know each as an `alu` instruction: it writes the
general-purpose register `d`, or `XZR` if it writes none. The SIMD and
floating-point registers are no concern of the rules.

The arm64 engine models only some of these instructions, and some only
for some values of their fields. The conditions below are those under
which the engine executes the word, or narrower: `sfi-arm64` proves of
every word accepted here that the engine executes it and moves on. An
instruction the engine does not model is not accepted, even if a CPU
executes it, so that what the proofs say about a word is about the
instruction a CPU runs.

Each condition takes the fields of the word as numbers. -/

/-- The fields of a vector instruction that has three registers of the
same arrangement (`and`, `add`, `cmeq`, `umaxp`, ...): `q` (bit 30), `u`
(bit 29), `size` (bits 22-23) and `opcode` (bits 11-15). Floating-point
vector arithmetic is not modelled. -/
def okThreeSame (q u size op : Nat) : Bool :=
  op == 3 ||
  (!(size == 3 && q == 0) &&
    (op == 1 || op == 5 || op == 6 || op == 7 || op == 8 || op == 9 || op == 10 || op == 11 ||
     op == 16 || op == 17 || (u == 0 && op == 23) ||
     (size != 3 && (op == 0 || op == 2 || op == 4 || op == 12 || op == 13 || op == 14 ||
       op == 15 || op == 18 || op == 20 || op == 21)) ||
     (op == 19 && ((u == 0 && size != 3) || (u == 1 && size == 0))) ||
     (op == 22 && (size == 1 || size == 2))))

/-- The fields of a vector instruction with two registers (`rev64`,
`cmeq #0`, `cnt`, `xtn`, `abs`, ...): `q`, `u`, `size` and `opcode` (bits
12-16). -/
def okTwoMisc (q u size op : Nat) : Bool :=
  (op == 0 && ((u == 0 && size != 3) || (u == 1 && size < 2))) ||
  (op == 1 && u == 0 && size == 0) ||
  ((op == 2 || op == 4 || op == 6 || op == 18 || op == 20) && size != 3) ||
  ((op == 3 || op == 7 || op == 8 || op == 9 || op == 11) && !(size == 3 && q == 0)) ||
  (op == 10 && u == 0 && !(size == 3 && q == 0)) ||
  (op == 5 && (size == 0 || (u == 1 && size == 1))) ||
  (op == 15 && 2 ≤ size && !(size == 3 && q == 0)) ||
  (op == 19 && u == 1 && size != 3) ||
  (op == 28 && size == 2)

/-- The fields of a vector instruction across the lanes of one register
(`addv`, `umaxv`, `uaddlv`, ...): `q`, `u`, `size` and `opcode` (bits
12-16). -/
def okAcross (q u size op : Nat) : Bool :=
  !((size == 2 && q == 0) || size == 3) && (op == 3 || (u == 0 && op == 27) || op == 10 || op == 26)

/-- The fields of a vector instruction with an immediate (`movi`, `mvni`,
`orr #imm`, `shl`, `ushr`, `shrn`, `ushll`, ...): `q`, `op` (bit 29),
`immh` (bits 19-22) and `opcode` (bits 11-15). -/
def okImmShift (q op immh opc : Nat) : Bool :=
  if immh == 0 then opc % 2 == 0 && !(op == 1 && opc == 30 && q == 0)
  else
    ((opc == 0 || opc == 2 || opc == 4 || opc == 6 || opc == 14) && !(8 ≤ immh && q == 0)) ||
    (op == 0 && opc == 10 && !(8 ≤ immh && q == 0)) ||
    (op == 1 && (opc == 8 || opc == 10 || opc == 12) && !(8 ≤ immh && q == 0)) ||
    ((opc == 16 || opc == 17 || opc == 18 || opc == 19 || opc == 20) && immh < 8)

/-- The size in bits of the elements that `imm5` of `dup`, `ins`, `umov`
and `smov` names: given by its lowest bit that is set. -/
def insSize (imm5 : Nat) : Nat :=
  if imm5 % 2 == 1 then 8 else if imm5 % 4 == 2 then 16 else if imm5 % 8 == 4 then 32 else 64

/-- `umov` and `smov`: an element of a vector into a general-purpose
register. The fields `q`, `op` (bit 29), `imm5` (bits 16-20) and `imm4`
(bits 11-14). -/
def insToGpr (q op imm5 imm4 : Nat) : Bool :=
  imm5 % 16 != 0 && op == 0 &&
    ((imm4 == 7 && ((q == 1 && insSize imm5 == 64) || (q == 0 && insSize imm5 < 64))) ||
     (imm4 == 5 && ((q == 1 && insSize imm5 < 64) || (q == 0 && insSize imm5 < 32))))

/-- `dup` and `ins` of a general-purpose register into a vector. -/
def insFromGpr (q op imm5 imm4 : Nat) : Bool :=
  imm5 % 16 != 0 && op == 0 &&
    ((imm4 == 1 && !(insSize imm5 == 64 && q == 0)) || (q == 1 && imm4 == 3))

/-- `dup` and `ins` of an element of a vector. -/
def insVec (q op imm5 imm4 : Nat) : Bool :=
  imm5 % 16 != 0 &&
    ((op == 0 && imm4 == 0 && !(insSize imm5 == 64 && q == 0)) || (q == 1 && op == 1))

/-- The forms of `fmov` between a general-purpose register and a SIMD
register that exist: 32 bits, 64 bits, and the upper half of a vector. -/
def fmovPair (sf ftype rmode : Nat) : Bool :=
  (sf == 0 && ftype == 0 && rmode == 0) || (sf == 1 && ftype == 1 && rmode == 0) ||
  (sf == 1 && ftype == 2 && rmode == 1)

/-- A conversion or move from a floating-point register into a
general-purpose register (`fmov xd, dn`, `fcvtzs`, `fcvtns`, `fcvtas`,
...). The fields `sf` (bit 31), `ftype` (bits 22-23), `rmode` (bits 19-20)
and `opcode` (bits 16-18). -/
def fmovToGpr (sf ftype rmode op : Nat) : Bool :=
  (op == 6 && fmovPair sf ftype rmode) || ((op == 0 || op == 1) && ftype < 2) ||
  ((op == 4 || op == 5) && rmode == 0 && ftype < 2)

/-- A conversion or move from a general-purpose register into a
floating-point register (`fmov dd, xn`, `scvtf`, `ucvtf`). -/
def fmovFromGpr (sf ftype rmode op : Nat) : Bool :=
  (op == 7 && fmovPair sf ftype rmode) || ((op == 2 || op == 3) && rmode == 0 && ftype < 2)

/-- A conversion between floating point and fixed point: `fcvtzs`,
`fcvtzu` into a general-purpose register (`toGpr`), `scvtf`, `ucvtf` from
one. The fields `sf`, `ftype`, `rmode`, `opcode` and `scale` (bits 10-15). -/
def okFixed (toGpr : Bool) (sf ftype rmode op scale : Nat) : Bool :=
  !(sf == 0 && scale < 32) && ftype < 2 &&
    ((toGpr && rmode == 3 && op < 2) || (!toGpr && rmode == 0 && (op == 2 || op == 3)))

/-- Floating point with one source (`fmov`, `fabs`, `fneg`, `fsqrt`,
`fcvt` between single and double, `frint*`): `ftype` and `opcode` (bits
15-20). Half precision is not modelled. -/
def okFp1 (ftype op : Nat) : Bool :=
  (ftype < 2 && (op < 4 || (8 ≤ op && op ≤ 15 && op != 13))) || (ftype == 0 && op == 5) ||
  (ftype == 1 && op == 4)

/-- Vector instructions: AES, SHA, polynomial multiplication, table
lookup, and the integer instructions on vectors that the engine models. -/
def decodeVec (w : Word) : Option Instr :=
  -- aese/aesd/aesmc/aesimc vd.16b, vn.16b
  if w &&& 0xFFFFCC00#32 = 0x4E284800#32 then some (.alu w.toNat XZR XZR XZR)
  -- fmov, fcvt*, scvtf, ucvtf between a general-purpose and a
  -- floating-point register
  else if w &&& 0x7F20FC00#32 = 0x1E200000#32 then
    if fmovToGpr (fld w 31 1) (fld w 22 2) (fld w 19 2) (fld w 16 3) then
      some (.alu w.toNat (regZr w 0) XZR XZR)
    else if fmovFromGpr (fld w 31 1) (fld w 22 2) (fld w 19 2) (fld w 16 3) then
      some (.alu w.toNat XZR (regZr w 5) (regZr w 5))
    else none
  -- movi, mvni, orr, bic vd, #imm; shl, ushr, sshr, sri, sli, shrn,
  -- ushll, sshll vd, vn, #shift and their rounding and saturating forms
  else if w &&& 0x9F800400#32 = 0x0F000400#32 then
    if okImmShift (fld w 30 1) (fld w 29 1) (fld w 19 4) (fld w 11 5) then
      some (.alu w.toNat XZR XZR XZR)
    else none
  -- tbl/tbx vd, {vn..}, vm
  else if w &&& 0xBFE08C00#32 = 0x0E000000#32 then some (.alu w.toNat XZR XZR XZR)
  -- addp dd, vn.2d
  else if w &&& 0xFFFFFC00#32 = 0x5EF1B800#32 then some (.alu w.toNat XZR XZR XZR)
  -- dup (mov) vd, vn.t[i] into a scalar
  else if w &&& 0xFFE0FC00#32 = 0x5E000400#32 then
    if fld w 16 5 % 16 = 0 then none else some (.alu w.toNat XZR XZR XZR)
  -- dup, ins, umov, smov
  else if w &&& 0x9FE08400#32 = 0x0E000400#32 then
    if insToGpr (fld w 30 1) (fld w 29 1) (fld w 16 5) (fld w 11 4) then
      some (.alu w.toNat (regZr w 0) XZR XZR)
    else if insFromGpr (fld w 30 1) (fld w 29 1) (fld w 16 5) (fld w 11 4) then
      some (.alu w.toNat XZR (regZr w 5) (regZr w 5))
    else if insVec (fld w 30 1) (fld w 29 1) (fld w 16 5) (fld w 11 4) then
      some (.alu w.toNat XZR XZR XZR)
    else none
  -- three registers of the same arrangement
  else if w &&& 0x9F200400#32 = 0x0E200400#32 then
    if okThreeSame (fld w 30 1) (fld w 29 1) (fld w 22 2) (fld w 11 5) then
      some (.alu w.toNat XZR XZR XZR)
    else none
  -- two registers
  else if w &&& 0x9F3E0C00#32 = 0x0E200800#32 then
    if okTwoMisc (fld w 30 1) (fld w 29 1) (fld w 22 2) (fld w 12 5) then
      some (.alu w.toNat XZR XZR XZR)
    else none
  -- across the lanes
  else if w &&& 0x9F3E0C00#32 = 0x0E300800#32 then
    if okAcross (fld w 30 1) (fld w 29 1) (fld w 22 2) (fld w 12 5) then
      some (.alu w.toNat XZR XZR XZR)
    else none
  -- uzp1/uzp2/zip1/zip2/trn1/trn2
  else if w &&& 0xBF208C00#32 = 0x0E000800#32 then
    if (fld w 12 3 = 0 ∨ fld w 12 3 = 4) ∨ (fld w 22 2 = 3 ∧ fld w 30 1 = 0) then none
    else some (.alu w.toNat XZR XZR XZR)
  -- ext
  else if w &&& 0xBFE08400#32 = 0x2E000000#32 then
    if fld w 30 1 = 0 ∧ 8 ≤ fld w 11 4 then none else some (.alu w.toNat XZR XZR XZR)
  -- pmull/pmull2
  else if w &&& 0xBF20FC00#32 = 0x0E20E000#32 then
    if fld w 22 2 = 0 ∨ fld w 22 2 = 3 then some (.alu w.toNat XZR XZR XZR) else none
  -- three registers, wider or narrower (saddl, umull, addhn, ...)
  else if w &&& 0x9F200C00#32 = 0x0E200000#32 then
    if fld w 22 2 ≠ 3 ∧ (fld w 12 4 ≤ 8 ∨ fld w 12 4 = 10 ∨ fld w 12 4 = 12) then
      some (.alu w.toNat XZR XZR XZR)
    else none
  -- sha1h, sha1su1, sha256su0
  else if w &&& 0xFFFE0C00#32 = 0x5E280800#32 then
    if fld w 12 5 ≤ 2 then some (.alu w.toNat XZR XZR XZR) else none
  -- sha1c, sha1p, sha1m, sha1su0, sha256h, sha256h2, sha256su1
  else if w &&& 0xFFE08C00#32 = 0x5E000000#32 then
    if fld w 12 3 = 7 then none else some (.alu w.toNat XZR XZR XZR)
  -- sha512su0
  else if w &&& 0xFFFFFC00#32 = 0xCEC08000#32 then some (.alu w.toNat XZR XZR XZR)
  -- sha512h, sha512h2, sha512su1, rax1
  else if w &&& 0xFFE0F000#32 = 0xCE608000#32 then some (.alu w.toNat XZR XZR XZR)
  -- eor3, bcax
  else if w &&& 0xFFC08000#32 = 0xCE000000#32 then some (.alu w.toNat XZR XZR XZR)
  -- xar
  else if w &&& 0xFFE00000#32 = 0xCE800000#32 then some (.alu w.toNat XZR XZR XZR)
  else none

/-- Scalar floating point, in single and double precision. -/
def decodeFp (w : Word) : Option Instr :=
  -- fmov, fabs, fneg, fsqrt, fcvt, frint* sd|dd, sn|dn
  if w &&& 0xFF207C00#32 = 0x1E204000#32 then
    if okFp1 (fld w 22 2) (fld w 15 6) then some (.alu w.toNat XZR XZR XZR) else none
  -- fmul, fdiv, fadd, fsub, fmax, fmin, fmaxnm, fminnm, fnmul
  else if w &&& 0xFF200C00#32 = 0x1E200800#32 then
    if fld w 22 2 < 2 ∧ fld w 12 4 ≤ 8 then some (.alu w.toNat XZR XZR XZR) else none
  -- fcmp, fcmpe: write the flags
  else if w &&& 0xFF203C00#32 = 0x1E202000#32 then
    if fld w 22 2 < 2 ∧ fld w 14 2 = 0 ∧
        (fld w 0 5 = 0 ∨ fld w 0 5 = 8 ∨ fld w 0 5 = 16 ∨ fld w 0 5 = 24) then
      some (.alu w.toNat XZR XZR XZR)
    else none
  -- fmov sd|dd, #imm
  else if w &&& 0xFF201FE0#32 = 0x1E201000#32 then
    if fld w 22 2 < 2 then some (.alu w.toNat XZR XZR XZR) else none
  -- fccmp, fccmpe: write the flags
  else if w &&& 0xFF200C00#32 = 0x1E200400#32 then
    if fld w 22 2 < 2 then some (.alu w.toNat XZR XZR XZR) else none
  -- fcsel
  else if w &&& 0xFF200C00#32 = 0x1E200C00#32 then
    if fld w 22 2 < 2 then some (.alu w.toNat XZR XZR XZR) else none
  -- fmadd, fmsub, fnmadd, fnmsub
  else if w &&& 0xFF000000#32 = 0x1F000000#32 then
    if fld w 22 2 < 2 then some (.alu w.toNat XZR XZR XZR) else none
  -- fcvtzs, fcvtzu, scvtf, ucvtf with a fixed point
  else if w &&& 0x7F200000#32 = 0x1E000000#32 then
    if okFixed true (fld w 31 1) (fld w 22 2) (fld w 19 2) (fld w 16 3) (fld w 10 6) then
      some (.alu w.toNat (regZr w 0) XZR XZR)
    else if okFixed false (fld w 31 1) (fld w 22 2) (fld w 19 2) (fld w 16 3) (fld w 10 6) then
      some (.alu w.toNat XZR (regZr w 5) (regZr w 5))
    else none
  else decodeVec w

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
  -- crc32b/h/w/x, crc32cb/ch/cw/cx wd, wn, wm|xm: a checksum into a
  -- general-purpose register. 64 bits of data exactly in the 64-bit form.
  else if w &&& 0x7FE0E000#32 = 0x1AC04000#32 then
    if ((fld w 31 1 == 1) == (fld w 10 2 == 3)) = true then
      some (.alu w.toNat (regZr w 0) (regZr w 5) (regZr w 16))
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
  else decodeFp w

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
    else if maskOk (fld w 22 1) (fld w 10 6) (fld w 16 6) = false then none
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
