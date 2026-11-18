/-
  The sandbox rules: registers, memory layout, instructions, and the checker.
  See `Sfi.lean` for the overview. This file has definitions only, so that
  other developments can import the rules without the toy machine.
-/
namespace Sfi


/-! ## Registers -/

/-- `x0` to `x30`, and 31 for `sp`. -/
abbrev Reg := Nat

/-- The platform's register on macOS and Windows. The host may change it at
any time; tenant code must not. -/
abbrev X18 : Reg := 18
/-- Code target: always the address of an instruction in the code cache. -/
abbrev RT : Reg := 24
/-- The guest's stack pointer: always an address in the tenant's region. -/
abbrev RS : Reg := 25
/-- Data address: always an address in the tenant's region. -/
abbrev RA : Reg := 26
/-- Base of the code cache. Never written. -/
abbrev RC : Reg := 27
/-- Base of the tenant's region. Never written. -/
abbrev RB : Reg := 28
/-- Link register: always the address of an instruction in the code cache. -/
abbrev LR : Reg := 30
/-- The hardware stack pointer. It stays on a stack of the nucleus. -/
abbrev SP : Reg := 31

/-- The registers tenant code cannot write freely: those the sandbox relies
on, and the two that belong to the host. -/
def reserved (r : Reg) : Bool :=
  r == RT || r == RS || r == RA || r == RC || r == RB || r == LR || r == X18 || r == SP

/-! ## Memory layout -/

/-- Size of the tenant's region: what a 32-bit offset can reach. -/
abbrev dataSize : Nat := 4294967296

/-- Size of the code cache: what a 32-bit instruction index can reach. -/
abbrev codeSize : Nat := 17179869184

structure Layout where
  /-- Start of the tenant's region. -/
  base : Nat
  /-- Size of the unmapped guard zone that follows the region. -/
  guard : Nat
  /-- An access that starts on the region's last byte ends inside the guard
  zone. -/
  guardMin : 8 ≤ guard
  /-- Start of the code cache. -/
  codeBase : Nat
  codeAligned : codeBase % 4 = 0

/-- `a` is an address in the tenant's region. -/
def validAddr (L : Layout) (a : Nat) : Prop :=
  L.base ≤ a ∧ a < L.base + dataSize

/-- `a` is the address of an instruction in the code cache. -/
def validPc (L : Layout) (a : Nat) : Prop :=
  L.codeBase ≤ a ∧ a < L.codeBase + codeSize ∧ a % 4 = 0

/-- An eight-byte access at `a` lies inside the tenant's region. -/
def inRegion (L : Layout) (a : Nat) : Prop :=
  L.base ≤ a ∧ a + 8 ≤ L.base + dataSize

/-- An eight-byte access at `a` touches the guard zone and ends inside it, so
it faults before it reaches anything else. An access that runs past the end
of the guard zone is not covered: on arm64 a faulting store may still have
written its bytes on the far side. -/
def inGuard (L : Layout) (a : Nat) : Prop :=
  L.base + dataSize < a + 8 ∧ a + 8 ≤ L.base + dataSize + L.guard

instance (L : Layout) (a : Nat) : Decidable (validPc L a) := by
  unfold validPc; infer_instance

instance (L : Layout) (a : Nat) : Decidable (inGuard L a) := by
  unfold inGuard; infer_instance

/-! ## Instructions -/

/-- The two addressing modes for loads and stores. -/
inductive Mode where
  /-- `[xb, #off]` -/
  | imm (b : Reg) (off : Nat)
  /-- `[xb, wn, uxtw]`: base plus the low 32 bits of `xn`. -/
  | uxtw (b : Reg) (n : Reg)
deriving DecidableEq

inductive Instr where
  /-- `ldr xt, mode` -/
  | ldr (t : Reg) (m : Mode)
  /-- `str xt, mode` -/
  | str (t : Reg) (m : Mode)
  /-- `add xd, xb, wn, uxtw #sh`: base plus the low 32 bits of `xn`, shifted.
  With the right base this is the guard instruction. -/
  | addUxtw (d b n : Reg) (sh : Nat)
  /-- `mov xd, xn` -/
  | mov (d n : Reg)
  /-- Any other arithmetic or logic instruction with two sources. -/
  | alu (op : Nat) (d a b : Reg)
  /-- `b`, with the offset in bytes. -/
  | b (off : Int)
  /-- `b.cond` -/
  | bcond (c : Nat) (off : Int)
  /-- `bl` -/
  | bl (off : Int)
  /-- `br xr` -/
  | br (r : Reg)
  /-- `blr xr` -/
  | blr (r : Reg)
  /-- `ret`, through `x30`. -/
  | ret
  /-- `svc #imm`. Here it stands for the call into the nucleus that the
  translator emits in place of a system call. -/
  | svc (imm : Nat)
  /-- `dc cvau, xr` -/
  | dcCvau (r : Reg)
  /-- `ic ivau, xr` -/
  | icIvau (r : Reg)
  /-- `isb` -/
  | isb
deriving DecidableEq

/-- The target of a branch at address `a`. -/
def target (a : Nat) (off : Int) : Nat := ((a : Int) + off).toNat

/-! ## The checker -/

/-- A load or store may only go through a data-address register with a small
offset, through the region base with an offset that stays in the region, or
through the region base with a 32-bit index. -/
def modeOk (L : Layout) : Mode → Bool
  | .imm b off =>
    ((b == RA || b == RS) && decide (off + 8 ≤ L.guard)) ||
    (b == RB && decide (off + 8 ≤ dataSize))
  | .uxtw b _ => b == RB

/-- May instruction `i` be placed at address `a` of the code cache?
Each instruction is judged on its own. -/
def accepts (L : Layout) (a : Nat) (i : Instr) : Bool :=
  let fall := decide (validPc L (a + 4))
  match i with
  | .ldr t m => !reserved t && modeOk L m && fall
  | .str _ m => modeOk L m && fall
  | .addUxtw d b _ sh =>
    fall &&
    (if d == RA || d == RS then b == RB && sh == 0
     else if d == RT || d == LR then b == RC && sh == 2
     else !reserved d)
  | .mov d n =>
    fall &&
    (if d == RA || d == RS then n == RA || n == RS
     else if d == RT || d == LR then n == RT || n == LR
     else !reserved d)
  | .alu _ d _ _ => !reserved d && fall
  | .b off => decide (validPc L (target a off))
  | .bcond _ off => decide (validPc L (target a off)) && fall
  | .bl off => decide (validPc L (target a off)) && fall
  | .br r => r == RT || r == LR
  | .blr r => (r == RT || r == LR) && fall
  | .ret => true
  | .svc _ => fall
  | .dcCvau _ => fall
  | .icIvau _ => fall
  | .isb => fall

end Sfi
