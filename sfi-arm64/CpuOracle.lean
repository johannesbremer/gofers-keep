/-
  The engine's model of the CPU as a program, to compare with a CPU.

  The proofs in this package are about the Arm64 verification engine's
  model of the CPU: its decoder and what it says each instruction does.
  That a real CPU does the same is assumed. `cpu_oracle` is the model as
  an executable, so that the assumption can be tried: `cpu/` runs single
  instructions of the whitelist on the machine it is on, with registers
  and memory it chose, and writes down what the machine did. This program
  reads those lines, runs the model's `Arm64.decode` and `Arm64.execInst`
  on the same word and state, and compares.

  A line is tokens `key=value` separated by spaces:

    k      a label for the kind of instruction (free text without spaces)
    w      the instruction word
    pc     the address the word was at
    sp     the stack pointer
    nzcv   the flags before, as four bits
    x      x0 to x30 before, 16 hex digits each
    v      v0 to v31 before, 32 hex digits each, or `-` for all zero
    mb ms  the address of 64 KiB of memory and the seed of its bytes,
           or `mb=0` for no memory
    r      `ok`, or `ill` if the machine refused the word
    land   the address at which the machine went on
    osp onzcv ofpsr   the stack pointer, the flags and FPSR afterwards
    ox ov  the registers that changed, `i:value,i:value` or `-`
    om     the bytes of the memory that changed, `offset:byte,...` or `-`

  All numbers are hexadecimal. FPSR is 0 before every instruction, and
  FPCR is 0, which is the only value the model knows.

  The result for each line is one of: the model and the machine agree;
  they differ (printed, and the program fails); the machine refused a word
  that the model executes (this CPU does not have the instruction: counted
  by label and reported); or both refuse it.
-/
import Arm64.Trusted.ISA.Semantics

open Arm64

def hexDigit (c : Char) : Nat :=
  if '0' ≤ c ∧ c ≤ '9' then c.toNat - 48
  else if 'a' ≤ c ∧ c ≤ 'f' then c.toNat - 87
  else if 'A' ≤ c ∧ c ≤ 'F' then c.toNat - 55
  else 0

def hexOf (cs : Array Char) (lo hi : Nat) : Nat := Id.run do
  let mut n := 0
  for i in [lo:hi] do
    n := n * 16 + hexDigit (cs.getD i '0')
  return n

def hex (s : String) : Nat :=
  let cs := s.toList.toArray
  hexOf cs 0 cs.size

/-- `n` numbers of `width` hex digits each, one after the other. -/
def hexArray (s : String) (n width : Nat) : Array Nat :=
  let cs := s.toList.toArray
  (Array.range n).map fun i => hexOf cs (i * width) ((i + 1) * width)

/-- `i:value,i:value` as pairs; `-` or nothing as none. -/
def pairs (s : String) : List (Nat × Nat) :=
  if s == "-" || s == "" then []
  else (s.splitOn ",").filterMap fun p =>
    match p.splitOn ":" with
    | [a, b] => some (hex a, hex b)
    | _ => none

def field (toks : List (String × String)) (k : String) : String :=
  (toks.lookup k).getD ""

def mix (z : UInt64) : UInt64 :=
  let z := (z ^^^ (z >>> 30)) * 0xBF58476D1CE4E5B9
  let z := (z ^^^ (z >>> 27)) * 0x94D049BB133111EB
  z ^^^ (z >>> 31)

/-- Byte `i` of the memory with the seed `seed`. `cpu/src/lib.rs` has the
same function. -/
def memByte (seed : UInt64) (i : Nat) : BitVec 8 :=
  BitVec.ofNat 8 (mix (seed + UInt64.ofNat i * 0x9E3779B97F4A7C15)).toNat

def memSize : Nat := 65536

def mkState (x : Array Nat) (sp pc nzcv : Nat) (v : Array Nat) (mb : Nat) (ms : UInt64) : State :=
  { regs := ⟨fun i => BitVec.ofNat 64 (x.getD i.toNat 0)⟩
    vregs := ⟨fun i => BitVec.ofNat 128 (v.getD i.toNat 0)⟩
    sp := BitVec.ofNat 64 sp
    pc := BitVec.ofNat 64 pc
    pstate := PState.ofBits4 (BitVec.ofNat 4 nzcv)
    mem := ⟨fun a =>
      if mb ≠ 0 ∧ mb ≤ a.toNat ∧ a.toNat < mb + memSize then
        some (some Perm.rw, memByte ms (a.toNat - mb))
      else none⟩ }

def nzcvOf (p : PState) : Nat :=
  (if p.n then 8 else 0) + (if p.z then 4 else 0) + (if p.c then 2 else 0) + (if p.v then 1 else 0)

def toHex (n : Nat) : String := String.ofList (Nat.toDigits 16 n)

/-- What the model says differs from what the machine did, or nothing. -/
def differences (toks : List (String × String)) (s' : State) (x v : Array Nat) (mb : Nat)
    (ms : UInt64) (isStore : Option Nat) : List String := Id.run do
  let mut d : List String := []
  let land := hex (field toks "land")
  if s'.pc.toNat ≠ land then
    d := s!"pc: model {toHex s'.pc.toNat}, machine {toHex land}" :: d
  let osp := hex (field toks "osp")
  if s'.sp.toNat ≠ osp then
    d := s!"sp: model {toHex s'.sp.toNat}, machine {toHex osp}" :: d
  let onzcv := hex (field toks "onzcv")
  if nzcvOf s'.pstate ≠ onzcv then
    d := s!"nzcv: model {toHex (nzcvOf s'.pstate)}, machine {toHex onzcv}" :: d
  let ofpsr := hex (field toks "ofpsr")
  if s'.fpsr.toNat ≠ ofpsr then
    d := s!"fpsr: model {toHex s'.fpsr.toNat}, machine {toHex ofpsr}" :: d
  let ox := pairs (field toks "ox")
  for i in [0:31] do
    let machine := (ox.lookup i).getD (x.getD i 0)
    let model := (s'.regs.read (BitVec.ofNat 5 i)).toNat
    if model ≠ machine then
      d := s!"x{i}: model {toHex model}, machine {toHex machine}" :: d
  let ov := pairs (field toks "ov")
  for i in [0:32] do
    let machine := (ov.lookup i).getD (v.getD i 0)
    let model := (s'.vregs.read (BitVec.ofNat 5 i)).toNat
    if model ≠ machine then
      d := s!"v{i}: model {toHex model}, machine {toHex machine}" :: d
  if mb ≠ 0 then
    let om := pairs (field toks "om")
    let machineByte := fun (off : Nat) => (om.lookup off).getD (memByte ms off).toNat
    -- The bytes the machine changed, and the bytes around the place the
    -- model stored to.
    let mut offs := om.map (·.1)
    if let some ea := isStore then
      for k in [0:24] do
        let a := ea + k
        if mb + 8 ≤ a ∧ a < mb + memSize + 8 then offs := (a - 8 - mb) :: offs
    for off in offs do
      if off < memSize then
        let model := (s'.mem.read8 (BitVec.ofNat 64 (mb + off))).toNat
        if model ≠ machineByte off then
          d := s!"memory +{toHex off}: model {toHex model}, machine {toHex (machineByte off)}" :: d
  return d.reverse

structure Counts where
  agree : Nat := 0
  differ : Nat := 0
  refusedBoth : Nat := 0
  missing : List (String × Nat) := []

def bump (l : List (String × Nat)) (k : String) : List (String × Nat) :=
  match l.lookup k with
  | some n => (k, n + 1) :: l.filter (·.1 != k)
  | none => (k, 1) :: l

def main (args : List String) : IO UInt32 := do
  if args.isEmpty then
    IO.eprintln "usage: cpu_oracle FILE..."
    return 2
  let mut c : Counts := {}
  let mut shown := 0
  for path in args do
    for line in ← IO.FS.lines path do
      if line.isEmpty || line.startsWith "#" then continue
      let toks := (line.splitOn " ").map fun t =>
        match t.splitOn "=" with
        | [k, v] => (k, v)
        | _ => (t, "")
      let label := field toks "k"
      let w := hex (field toks "w")
      let x := hexArray (field toks "x") 31 16
      let vs := field toks "v"
      let v := if vs == "-" then #[] else hexArray vs 32 32
      let mb := hex (field toks "mb")
      let ms := UInt64.ofNat (hex (field toks "ms"))
      let s := mkState x (hex (field toks "sp")) (hex (field toks "pc")) (hex (field toks "nzcv")) v mb ms
      let ill := field toks "r" == "ill"
      let say := fun (what : String) => do
        if shown < 200 then
          IO.println s!"DIFFERS {label} w={toHex w}: {what}"
      match decode (BitVec.ofNat 32 w) with
      | none =>
        if ill then c := { c with refusedBoth := c.refusedBoth + 1 }
        else
          say "the model does not decode the word, the machine executed it"
          shown := shown + 1
          c := { c with differ := c.differ + 1 }
      | some inst =>
        let s' := execInst inst s
        match s'.status with
        | .Running =>
          if ill then c := { c with missing := bump c.missing label }
          else
            let isStore := match inst with
              | .str _ _ addr => some (evalAddrMode s addr).1.toNat
              | _ => none
            let d := differences toks s' x v mb ms isStore
            if d.isEmpty then c := { c with agree := c.agree + 1 }
            else
              say (String.intercalate "; " d)
              shown := shown + 1
              c := { c with differ := c.differ + 1 }
        | .Exception msg =>
          if ill then c := { c with refusedBoth := c.refusedBoth + 1 }
          else
            say s!"the model stops with \"{msg}\", the machine executed the word"
            shown := shown + 1
            c := { c with differ := c.differ + 1 }
        | _ =>
          say "the model halts"
          shown := shown + 1
          c := { c with differ := c.differ + 1 }
  for (k, n) in c.missing do
    IO.println s!"not on this CPU: {k} ({n} words)"
  IO.println s!"{c.agree} agree, {c.differ} differ, {c.missing.foldl (· + ·.2) 0} not on this CPU, {c.refusedBoth} refused by both"
  return if c.differ == 0 then 0 else 1
