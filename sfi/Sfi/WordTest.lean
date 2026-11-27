/-
  The decoder against words produced by a real assembler (`as -arch arm64`).
  Each example gives the assembly, the word, and what `decode` makes of it.
-/
import Sfi.Word

namespace Sfi

-- add x26, x28, w1, uxtw        the data guard
example : decode 0x8b21439a#32 = some (.addUxtw RA RB 1 0) := by decide
-- add x24, x27, w9, uxtw #2     the code guard
example : decode 0x8b294b78#32 = some (.addUxtw RT RC 9 2) := by decide
-- ldr x0, [x26, #16]
example : decode 0xf9400b40#32 = some (.ldr 0 (.imm RA 16)) := by decide
-- strb w1, [x25, #3]
example : decode 0x39000f21#32 = some (.str 1 (.imm RS 3)) := by decide
-- ldr w3, [x28, #4096]
example : decode 0xb9500383#32 = some (.ldr 3 (.imm RB 4096)) := by decide
-- ldr x2, [x28, w3, uxtw]
example : decode 0xf8634b82#32 = some (.ldr 2 (.uxtw RB 3)) := by decide
-- strb w2, [x28, w3, uxtw]
example : decode 0x38234b82#32 = some (.str 2 (.uxtw RB 3)) := by decide
-- mov x1, x2
example : decode 0xaa0203e1#32 = some (.mov 1 2) := by decide
-- mov x26, x25
example : decode 0xaa1903fa#32 = some (.mov RA RS) := by decide
-- orr x1, x2, x3
example : decode 0xaa030041#32 = some (.alu 0xaa030041 1 2 3) := by decide
-- movz x0, #1
example : decode 0xd2800020#32 = some (.alu 0xd2800020 0 0 0) := by decide
-- movk x0, #2, lsl #16
example : decode 0xf2a00040#32 = some (.alu 0xf2a00040 0 0 0) := by decide
-- movn x4, #0
example : decode 0x92800004#32 = some (.alu 0x92800004 4 4 4) := by decide
-- add x0, x1, #4
example : decode 0x91001020#32 = some (.alu 0x91001020 0 1 1) := by decide
-- subs x0, x1, #4
example : decode 0xf1001020#32 = some (.alu 0xf1001020 0 1 1) := by decide
-- cmp x1, #7
example : decode 0xf1001c3f#32 = some (.alu 0xf1001c3f XZR 1 1) := by decide
-- cmp x1, x2
example : decode 0xeb02003f#32 = some (.alu 0xeb02003f XZR 1 2) := by decide
-- add x0, x1, x2
example : decode 0x8b020020#32 = some (.alu 0x8b020020 0 1 2) := by decide
-- and x0, x1, x2
example : decode 0x8a020020#32 = some (.alu 0x8a020020 0 1 2) := by decide
-- b .+64
example : decode 0x14000010#32 = some (.b 64) := by decide
-- bl .-16
example : decode 0x97fffffc#32 = some (.bl (-16)) := by decide
-- b.eq .+8
example : decode 0x54000040#32 = some (.bcond 0 8) := by decide
-- cbz x3, .+12
example : decode 0xb4000063#32 = some (.bcond 0xb4000063 12) := by decide
-- cbnz x3, .-12
example : decode 0xb5ffffa3#32 = some (.bcond 0xb5ffffa3 (-12)) := by decide
-- br x24
example : decode 0xd61f0300#32 = some (.br RT) := by decide
-- blr x24
example : decode 0xd63f0300#32 = some (.blr RT) := by decide
-- ret
example : decode 0xd65f03c0#32 = some .ret := by decide

-- The 32-bit forms.
-- mov w0, w1
example : decode 0x2a0103e0#32 = some (.alu 0x2a0103e0 0 XZR 1) := by decide
-- add w0, w1, w2
example : decode 0x0b020020#32 = some (.alu 0x0b020020 0 1 2) := by decide
-- cmp w1, #7
example : decode 0x71001c3f#32 = some (.alu 0x71001c3f XZR 1 1) := by decide
-- mov w8, #64
example : decode 0x52800808#32 = some (.alu 0x52800808 8 8 8) := by decide
-- cbnz w3, .
example : decode 0x35000003#32 = some (.bcond 0x35000003 0) := by decide
-- and w4, w5, w6, lsl #3
example : decode 0x0a060ca4#32 = some (.alu 0x0a060ca4 4 5 6) := by decide
-- sub w9, w10, #1
example : decode 0x51000549#32 = some (.alu 0x51000549 9 10 10) := by decide
-- movk w0, #2, lsl #16
example : decode 0x72a00040#32 = some (.alu 0x72a00040 0 0 0) := by decide
-- Refused: a 32-bit `and` with a shift by 40, which no CPU has
example : decode 0x0a06a0a4#32 = none := by decide
-- Refused: a 32-bit `movz` into the upper half, which no CPU has
example : decode 0x52c00020#32 = none := by decide

-- More arithmetic.
-- orr w11, w11, #0x30
example : decode 0x321c056b#32 = some (.alu 0x321c056b 11 11 11) := by decide
-- and x0, x1, #0xff
example : decode 0x92401c20#32 = some (.alu 0x92401c20 0 1 1) := by decide
-- tst x0, #1
example : decode 0xf240001f#32 = some (.alu 0xf240001f XZR 0 0) := by decide
-- lsr x10, x10, #3
example : decode 0xd343fd4a#32 = some (.alu 0xd343fd4a 10 10 10) := by decide
-- sxtw x0, w1
example : decode 0x93407c20#32 = some (.alu 0x93407c20 0 1 1) := by decide
-- cset w0, eq
example : decode 0x1a9f17e0#32 = some (.alu 0x1a9f17e0 0 XZR XZR) := by decide
-- csel x0, x1, x2, ne
example : decode 0x9a821020#32 = some (.alu 0x9a821020 0 1 2) := by decide
-- msub w11, w10, w19, w0
example : decode 0x1b13814b#32 = some (.alu 0x1b13814b 11 10 19) := by decide
-- umulh x10, x0, x9
example : decode 0x9bc97c0a#32 = some (.alu 0x9bc97c0a 10 0 9) := by decide
-- mul x0, x1, x2
example : decode 0x9b027c20#32 = some (.alu 0x9b027c20 0 1 2) := by decide
-- Refused: and sp, x0, #0xff
example : decode 0x92401c1f#32 = none := by decide
-- Refused: a 32-bit `orr` with a 64-bit mask, which no CPU has
example : decode 0x325c056b#32 = none := by decide
-- Refused: a bit-field move with an operation that does not exist
example : decode 0xf343fd4a#32 = none := by decide
-- Refused: a high multiplication with a fourth register, which no CPU has
example : decode 0x9b420020#32 = none := by decide

-- The rest of the integer arithmetic, and the test of one bit.
-- tbz w0, #31, .
example : decode 0x36f80000#32 = some (.bcond 0x36f80000 0) := by decide
-- tbnz x3, #40, .-4
example : decode 0xb747ffe3#32 = some (.bcond 0xb747ffe3 (-4)) := by decide
-- add x0, x2, w1, sxtw #3
example : decode 0x8b21cc40#32 = some (.alu 0x8b21cc40 0 2 1) := by decide
-- cmp x24, w3, sxtw
example : decode 0xeb23c31f#32 = some (.alu 0xeb23c31f XZR 24 3) := by decide
-- adc x1, x1, x6
example : decode 0x9a060021#32 = some (.alu 0x9a060021 1 1 6) := by decide
-- ccmp w1, #0, #4, ne
example : decode 0x7a401824#32 = some (.alu 0x7a401824 XZR 1 1) := by decide
-- ccmn x1, x2, #1, gt
example : decode 0xba42c021#32 = some (.alu 0xba42c021 XZR 1 1) := by decide
-- extr x1, x1, x2, #61
example : decode 0x93c2f421#32 = some (.alu 0x93c2f421 1 1 2) := by decide
-- clz x5, x5
example : decode 0xdac010a5#32 = some (.alu 0xdac010a5 5 5 5) := by decide
-- rev w0, w1
example : decode 0x5ac00820#32 = some (.alu 0x5ac00820 0 1 1) := by decide
-- udiv w14, w12, w3
example : decode 0x1ac3098e#32 = some (.alu 0x1ac3098e 14 12 3) := by decide
-- lsl w0, w9, w0
example : decode 0x1ac02120#32 = some (.alu 0x1ac02120 0 9 0) := by decide
-- mrs x16, nzcv
example : decode 0xd53b4210#32 = some (.alu 0xd53b4210 16 XZR XZR) := by decide
-- msr nzcv, x16
example : decode 0xd51b4210#32 = some (.alu 0xd51b4210 XZR 16 16) := by decide
-- mrs x0, tpidr_el0; mrs x0, fpcr; msr fpcr, x0: other system registers
example : decode 0xd53bd040#32 = none := by decide
example : decode 0xd53b4400#32 = none := by decide
example : decode 0xd51b4400#32 = none := by decide
-- asr x16, x17, x14
example : decode 0x9ace2a30#32 = some (.alu 0x9ace2a30 16 17 14) := by decide
-- Refused: sub sp, sp, x0
example : decode 0xcb2063ff#32 = none := by decide
-- Refused: an add with an extended register shifted by 5, which no CPU has
example : decode 0x8b21d440#32 = none := by decide
-- crc32b w0, w1, w2
example : decode 0x1ac24020#32 = some (.alu 0x1ac24020 0 1 2) := by decide
-- Refused: crc32x with 32 bits of data, which no CPU has
example : decode 0x1ac24c20#32 = none := by decide
-- Refused: a 32-bit `rev` of 64 bits, which no CPU has
example : decode 0x5ac00c20#32 = none := by decide
-- Refused: an `extr` whose two width bits disagree
example : decode 0x9382f421#32 = none := by decide

-- Refused: svc #0
example : decode 0xd4000001#32 = none := by decide
-- Refused: add x0, sp, #8
example : decode 0x910023e0#32 = none := by decide
-- Refused: mov sp, x0
example : decode 0x9100001f#32 = none := by decide
-- Refused: ldr x0, [sp, #8]
example : decode 0xf94007e0#32 = none := by decide
-- Refused: stp x29, x30, [sp, #-16]!
example : decode 0xa9bf7bfd#32 = none := by decide
-- Refused: ldrsw x0, [x26]
example : decode 0xb9800340#32 = none := by decide
-- Refused: ret x1
example : decode 0xd65f0020#32 = none := by decide

end Sfi
