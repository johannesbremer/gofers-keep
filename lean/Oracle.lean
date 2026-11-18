/-
  The Lean model as an executable reference.

  `oracle TRACE` reads operations from a file, runs `HostAbi.step` on them
  (the definition the theorems are about), and prints the whole state after
  each one. `nucleus/tests/model.rs` runs the same operations through the Rust
  core and compares the output line by line.

  The model's state is a set of functions over all natural numbers. The trace
  declares a finite universe (`cfg`), and after every step the state is copied
  into tables over that universe, so that lookups stay cheap. That is the
  identity as long as every operation stays inside the universe, which
  `inBounds` checks.
-/
import HostAbi
open HostAbi

namespace Oracle

structure Cfg where
  nT : Nat
  nF : Nat
  nC : Nat
  nK : Nat
  nA : Nat
  nV : Nat
  nI : Nat

def Cfg.locs (g : Cfg) : List Loc :=
  (List.range g.nT).flatMap fun t => (List.range g.nA).flatMap fun a =>
    (List.range g.nV).map fun v => ⟨t, a, v⟩

def Cfg.locOk (g : Cfg) (l : Loc) : Bool :=
  l.t < g.nT && l.a < g.nA && l.v < g.nV

def Cfg.locIdx (g : Cfg) (l : Loc) : Nat := (l.t * g.nA + l.a) * g.nV + l.v

def tab {α : Type} (n : Nat) (f : Nat → α) : Array α := (Array.range n).map f

/-- Everything free, unmapped and idle; every virtual CPU has saved state. -/
def init (g : Cfg) : State where
  limit := fun _ => 0
  floor := fun _ => 0
  grant := fun _ _ => false
  owner := fun _ => .free
  used := fun _ => 0
  debt := fun _ => 0
  stopped := fun _ => false
  pt := fun _ => none
  tlb := fun _ _ => none
  rmap := fun _ => []
  mem := fun _ => 0
  cur := fun _ => none
  creg := fun _ => 0
  saved := fun t k => if t < g.nT ∧ k < g.nK then some 0 else none

/-- Copy the state into tables over the universe. -/
def freeze (g : Cfg) (s : State) : State :=
  let locs := g.locs.toArray
  let limit := tab g.nT s.limit
  let floor := tab g.nT s.floor
  let grant := tab g.nT fun t => tab g.nI (s.grant t)
  let owner := tab g.nF s.owner
  let used := tab g.nT s.used
  let debt := tab g.nT s.debt
  let stopped := tab g.nT s.stopped
  let pt := locs.map s.pt
  let tlb := tab g.nC fun c => locs.map (s.tlb c)
  let rmap := tab g.nF s.rmap
  let mem := tab g.nF s.mem
  let cur := tab g.nC s.cur
  let creg := tab g.nC s.creg
  let saved := tab g.nT fun t => tab g.nK (s.saved t)
  { limit := fun t => limit.getD t 0
    floor := fun t => floor.getD t 0
    grant := fun t i => (grant.getD t #[]).getD i false
    owner := fun f => owner.getD f .free
    used := fun t => used.getD t 0
    debt := fun t => debt.getD t 0
    stopped := fun t => stopped.getD t false
    pt := fun l => if g.locOk l then pt.getD (g.locIdx l) none else none
    tlb := fun c l => if g.locOk l then (tlb.getD c #[]).getD (g.locIdx l) none else none
    rmap := fun f => rmap.getD f []
    mem := fun f => mem.getD f 0
    cur := fun c => cur.getD c none
    creg := fun c => creg.getD c 0
    saved := fun t k => (saved.getD t #[]).getD k none }

def inBounds (g : Cfg) : Op → Bool
  | .alloc t f | .release t f | .reap t f => t < g.nT && f < g.nF
  | .allocFail t | .reclaimReq t _ | .stop t => t < g.nT
  | .map t a v f _ => g.locOk ⟨t, a, v⟩ && f < g.nF
  | .unmap t a v => g.locOk ⟨t, a, v⟩
  | .write t c a v _ => g.locOk ⟨t, a, v⟩ && c < g.nC
  | .compute t c _ | .preempt t c => t < g.nT && c < g.nC
  | .tlbFill c l | .tlbEvict c l => c < g.nC && g.locOk l
  | .dispatch c t k => c < g.nC && t < g.nT && k < g.nK
  | .imgLoad i f _ => i < g.nI && f < g.nF

def parseOp (w : List String) : Option Op :=
  let n (x : String) := x.toNat!
  match w with
  | ["alloc", t, f] => some (.alloc (n t) (n f))
  | ["alloc_fail", t] => some (.allocFail (n t))
  | ["release", t, f] => some (.release (n t) (n f))
  | ["map", t, a, v, f, r, w, x] =>
    some (.map (n t) (n a) (n v) (n f) ⟨n r == 1, n w == 1, n x == 1⟩)
  | ["unmap", t, a, v] => some (.unmap (n t) (n a) (n v))
  | ["write", t, c, a, v, d] => some (.write (n t) (n c) (n a) (n v) (n d))
  | ["compute", t, c, r] => some (.compute (n t) (n c) (n r))
  | ["tlb_fill", c, t, a, v] => some (.tlbFill (n c) ⟨n t, n a, n v⟩)
  | ["tlb_evict", c, t, a, v] => some (.tlbEvict (n c) ⟨n t, n a, n v⟩)
  | ["preempt", t, c] => some (.preempt (n t) (n c))
  | ["dispatch", c, t, k] => some (.dispatch (n c) (n t) (n k))
  | ["reclaim_req", t, k] => some (.reclaimReq (n t) (n k))
  | ["stop", t] => some (.stop (n t))
  | ["reap", t, f] => some (.reap (n t) (n f))
  | ["img_load", i, f, d] => some (.imgLoad (n i) (n f) (n d))
  | _ => none

def commas (xs : List String) : String := ",".intercalate xs

def showOwner : Owner → String
  | .free => "F"
  | .tenant t => "T" ++ toString t
  | .image i => "I" ++ toString i

def showPte : Option Pte → String
  | none => "-"
  | some e =>
    toString e.frame ++ ":" ++ (if e.perms.r then "r" else "") ++
      (if e.perms.w then "w" else "") ++ (if e.perms.x then "x" else "")

def showLoc (l : Loc) : String := toString l.t ++ "." ++ toString l.a ++ "." ++ toString l.v

def showOpt (o : Option Nat) : String :=
  match o with
  | none => "-"
  | some r => toString r

/-- The whole state over the universe, as one line. The reverse map of a
frame is printed in a fixed order, since the model only uses it as a set. -/
def dump (g : Cfg) (s : State) : String :=
  let fr := List.range g.nF
  let ts := List.range g.nT
  let cs := List.range g.nC
  let ks := List.range g.nK
  let locs := g.locs
  "owner=" ++ commas (fr.map fun f => showOwner (s.owner f)) ++
  " mem=" ++ commas (fr.map fun f => toString (s.mem f)) ++
  " rmap=" ++ commas (fr.map fun f =>
    "+".intercalate ((locs.filter fun l => decide (l ∈ s.rmap f)).map showLoc)) ++
  " nmap=" ++ commas (fr.map fun f => toString (s.rmap f).length) ++
  " used=" ++ commas (ts.map fun t => toString (s.used t)) ++
  " debt=" ++ commas (ts.map fun t => toString (s.debt t)) ++
  " stopped=" ++ commas (ts.map fun t => if s.stopped t then "1" else "0") ++
  " pt=" ++ commas (locs.map fun l => showPte (s.pt l)) ++
  " tlb=" ++ "/".intercalate (cs.map fun c => commas (locs.map fun l => showPte (s.tlb c l))) ++
  " cur=" ++ commas (cs.map fun c =>
    match s.cur c with
    | none => "-"
    | some (t, k) => toString t ++ "." ++ toString k) ++
  " creg=" ++ commas (cs.map fun c => toString (s.creg c)) ++
  " saved=" ++ "/".intercalate (ts.map fun t => commas (ks.map fun k => showOpt (s.saved t k)))

end Oracle

open Oracle in
def main (args : List String) : IO UInt32 := do
  let [path] := args | do
    IO.eprintln "usage: oracle TRACE"
    return 2
  let lines ← IO.FS.lines path
  let out ← IO.getStdout
  let mut g : Cfg := ⟨0, 0, 0, 0, 0, 0, 0⟩
  let mut s : State := init g
  for line in lines do
    let n (x : String) := x.toNat!
    match line.splitOn " " with
    | ["cfg", t, f, c, k, a, v, i] =>
      g := ⟨n t, n f, n c, n k, n a, n v, n i⟩
      s := init g
    | ["limit", t, x] => s := freeze g { s with limit := update s.limit (n t) (n x) }
    | ["floor", t, x] => s := freeze g { s with floor := update s.floor (n t) (n x) }
    | ["grant", t, i] =>
      let (t, i) := (n t, n i)
      let old := s.grant
      s := freeze g { s with grant := fun t' i' => (t' == t && i' == i) || old t' i' }
    | w =>
      match parseOp w with
      | none =>
        IO.eprintln s!"oracle: cannot parse: {line}"
        return 1
      | some op =>
        if !inBounds g op then
          IO.eprintln s!"oracle: outside the universe: {line}"
          return 1
        s := freeze g (step s op)
        out.putStrLn (dump g s)
  return 0
