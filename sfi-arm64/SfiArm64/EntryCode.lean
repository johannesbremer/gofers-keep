/-
  The nucleus's own machine code: the entry code, the way out, the prologue
  and the start code.

  These are the 45 words of the Rust constant `PAGE` in
  `checker/src/gate.rs`, which the memory setup writes onto the page before
  the code cache. `refinement/CheckerProof/Setup.lean` proves that the Rust
  constant and the lists here hold the same words (`page_words`), so the
  proofs about them are about the code that runs.

  Sandboxed code reaches the first word of the entry code through the entry
  slot. `sp` points at 16 bytes of the nucleus's stack, where the entry code
  keeps the flags during the call of the handler; the host's registers are
  saved in the 160 bytes above. The handler's address is a word on the same
  page, `handlerOffset` bytes from its start.
-/
import Arm64.Trusted.ISA.Decode

namespace SfiArm64

/-- The entry code, at the start of the page: from the entry slot's branch
to the jump back into the sandbox. -/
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

/-- The start code, right behind the prologue. It puts the five arguments
into the registers the sandbox relies on and jumps to the first. -/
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

/-- The way out of the sandbox, right behind the entry code. It takes `sp`
back over the 16 bytes for the flags, loads the host's registers that
`prologueCode` saved, and returns to the caller of the prologue. The entry
code jumps here when the handler returns 0, and a thread that faulted in
sandboxed code continues here. -/
def exitCode : List (BitVec 32) := [
  0x910043FF#32, -- add  sp, sp, #16
  0xA94053F3#32, -- ldp  x19, x20, [sp]
  0xA9415BF5#32, -- ldp  x21, x22, [sp, #16]
  0xA94263F7#32, -- ldp  x23, x24, [sp, #32]
  0xA9436BF9#32, -- ldp  x25, x26, [sp, #48]
  0xA94473FB#32, -- ldp  x27, x28, [sp, #64]
  0xA9457BFD#32, -- ldp  x29, x30, [sp, #80]
  0x6D4627E8#32, -- ldp  d8, d9, [sp, #96]
  0x6D472FEA#32, -- ldp  d10, d11, [sp, #112]
  0x6D4837EC#32, -- ldp  d12, d13, [sp, #128]
  0x6D493FEE#32, -- ldp  d14, d15, [sp, #144]
  0x910283FF#32, -- add  sp, sp, #160
  0xD65F03C0#32  -- ret
]

/-- The prologue: what the host calls to run sandboxed code. It saves the
registers that the host's calling convention wants kept, 160 bytes of them,
and runs on into the start code. -/
def prologueCode : List (BitVec 32) := [
  0xD10283FF#32, -- sub  sp, sp, #160
  0xA90053F3#32, -- stp  x19, x20, [sp]
  0xA9015BF5#32, -- stp  x21, x22, [sp, #16]
  0xA90263F7#32, -- stp  x23, x24, [sp, #32]
  0xA9036BF9#32, -- stp  x25, x26, [sp, #48]
  0xA90473FB#32, -- stp  x27, x28, [sp, #64]
  0xA9057BFD#32, -- stp  x29, x30, [sp, #80]
  0x6D0627E8#32, -- stp  d8, d9, [sp, #96]
  0x6D072FEA#32, -- stp  d10, d11, [sp, #112]
  0x6D0837EC#32, -- stp  d12, d13, [sp, #128]
  0x6D093FEE#32  -- stp  d14, d15, [sp, #144]
]

/-- The nucleus's page of code, as words from its start: the entry code,
the way out, a word of padding, two words that the handler's address is
written over, the prologue and the start code. The page lies right before
the code cache. -/
def pageWords : List (BitVec 32) :=
  entryCode ++ exitCode ++ [0#32, 0#32, 0#32] ++ prologueCode ++ startCode

/-- Where the way out starts, in bytes from the start of the page. -/
def exitOffset : Nat := 40

/-- Where the prologue starts. -/
def enterOffset : Nat := 104

/-- Where the start code starts. -/
def startOffset : Nat := 148

/-- The size of the code on the page, in bytes. -/
def pageSize : Nat := 180

/-- The entry slot, the first word of the code cache: `b` to the entry
code, which starts one page (16384 bytes) before the code cache. -/
def slotWord : BitVec 32 := 0x17FFF000#32

/-- How far the entry slot jumps: 16384 bytes back. -/
def slotOffset : BitVec 64 := 0xFFFFFFFFFFFFC000#64

end SfiArm64
