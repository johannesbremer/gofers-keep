/-
  The nucleus's entry code and start code, as the assembler emits them.

  These are the words of `keep/src/tramp.rs`. Tests of `keep/`
  (`tests/entry_code.rs`) read this file and compare the words with the
  bytes in the binary and in the code cache, so that the proofs about them
  are about the code that runs.

  Sandboxed code reaches the first word of the entry code through the entry
  slot. `sp` points at 16 bytes of the nucleus's stack, where the entry code
  keeps the flags during the call of the handler. The handler's address is
  a word on the same page as the entry code, `handlerOffset` bytes from its
  start.
-/
import Arm64.Trusted.ISA.Decode

namespace SfiArm64

/-- From `keep_blob_start` up to the jump back into the sandbox. One word
per line: the test that compares them with the binary reads the lines
between the brackets. -/
def entryCode : List (BitVec 32) := [
  0xD53B4211#32, -- mrs  x17, nzcv
  0xF90003F1#32, -- str  x17, [sp]
  0x580002D1#32, -- ldr  x17, handler
  0xD63F0220#32, -- blr  x17
  0xF94003F1#32, -- ldr  x17, [sp]
  0xD51B4211#32, -- msr  nzcv, x17
  0xB4000080#32, -- cbz  x0, exit
  0xAA0003F8#32, -- mov  x24, x0
  0xAA0003FE#32, -- mov  x30, x0
  0xD61F0300#32  -- br   x24
]

/-- Where the handler's address lies, in bytes from the start of the entry
code. -/
def handlerOffset : Nat := 96

/-- The start code: the last instructions of `keep_enter`, from
`keep_start`. They put the five arguments into the registers the sandbox
relies on and jump to the first. -/
def startCode : List (BitVec 32) := [
  0xD10043FF#32, -- sub  sp, sp, #16
  0xAA0003F8#32, -- mov  x24, x0
  0xAA0103F9#32, -- mov  x25, x1
  0xAA0203FA#32, -- mov  x26, x2
  0xAA0303FB#32, -- mov  x27, x3
  0xAA0403FC#32, -- mov  x28, x4
  0xAA0003FE#32, -- mov  x30, x0
  0xD61F0300#32  -- br   x24
]

/-- The entry slot, the first word of the code cache: `b` to the entry
code, which starts one page (16384 bytes) before the code cache. -/
def slotWord : BitVec 32 := 0x17FFF000#32

/-- How far the entry slot jumps: 16384 bytes back. -/
def slotOffset : BitVec 64 := 0xFFFFFFFFFFFFC000#64

end SfiArm64
