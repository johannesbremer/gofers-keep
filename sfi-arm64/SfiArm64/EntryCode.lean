/-
  The nucleus's entry code, as the assembler emits it.

  These are the words of `keep/src/tramp.rs` from `keep_blob_start` up to
  the jump back into the sandbox. A test of `keep/` (`tests/entry_code.rs`)
  reads this file and compares the words with the bytes in the binary, so
  that the proofs about `entryCode` are about the code that runs.

  Sandboxed code reaches the first word through the entry slot. `sp` points
  at the frame: the handler's address at `[sp]`, its argument at `[sp, #8]`,
  room for the flags at `[sp, #16]`.
-/
import Arm64.Trusted.ISA.Decode

namespace SfiArm64

/-- One word per line: the tool that compares them with the binary reads
the lines between the brackets. -/
def entryCode : List (BitVec 32) := [
  0xD53B4211#32, -- mrs  x17, nzcv
  0xF9000BF1#32, -- str  x17, [sp, #16]
  0xF94007E0#32, -- ldr  x0, [sp, #8]
  0xF94003F1#32, -- ldr  x17, [sp]
  0xD63F0220#32, -- blr  x17
  0xF9400BF1#32, -- ldr  x17, [sp, #16]
  0xD51B4211#32, -- msr  nzcv, x17
  0xB4000080#32, -- cbz  x0, exit
  0xAA0003F8#32, -- mov  x24, x0
  0xAA0003FE#32, -- mov  x30, x0
  0xD61F0300#32  -- br   x24
]

/-- The entry slot, the first word of the code cache: `b` to the entry
code, which starts one page (16384 bytes) before the code cache. -/
def slotWord : BitVec 32 := 0x17FFF000#32

/-- How far the entry slot jumps: 16384 bytes back. -/
def slotOffset : BitVec 64 := 0xFFFFFFFFFFFFC000#64

end SfiArm64
