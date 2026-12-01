/-
  The assumptions about the host layer can be met.

  `keep_run` assumes of the host layer what `SetupOk` and `HostOk` say. Here
  is a host layer written in Lean that does what they say: its state is the
  machine's memory itself and the tenant's account of memory, its
  reservations hand out two fixed addresses, its writes write, and it
  hands out the account and keeps what it gets back. So the assumptions
  (also `AccountKept`, which the count of memory rests on) do not
  contradict each other, and the theorems that rest on them are not empty
  for that reason.
  The other assumptions of `keep_run` (the stack, the handler, where things
  lie) are not instantiated here.

  The real host layer is `keep/src/host.rs`. Nothing here says that it does
  what the assumptions say; that stays an assumption.
-/
import CheckerProof.WholeRun

open Aeneas Aeneas.Std Result

namespace CheckerProof

open Arm64 (State Memory Program Perm)
open SfiArm64 (writeWords)
open checker.gate (Gate Host)
open checker.account (Account)

/-- Where the toy host puts the tenant's region: at 64 GiB. -/
def toyRegion : U64 := 68719476736#u64

/-- Where the toy host puts the code memory: one page before 1 TiB. -/
def toyCode : U64 := 1099511611392#u64

/-- A host layer whose state is the machine's memory, and the tenant's
account of memory. -/
def toyHost : Host (Memory × Account) where
  reserve_region h n := ok (some toyRegion,
    (⟨fun x => if toyRegion.val ≤ x.toNat ∧ x.toNat < toyRegion.val + n.val then none
      else h.1.cells x⟩, h.2))
  reserve_code h n := ok (some toyCode,
    (⟨fun x => if toyCode.val ≤ x.toNat ∧ x.toNat < toyCode.val + n.val then
        some (some Perm.rx, 0#8)
      else h.1.cells x⟩, h.2))
  write_page h a ws := ok (writeWords h.1 a.bv (ws.val.map (·.bv)), h.2)
  write_addr h a v := ok (h.1.write64 a.bv v.bv, h.2)
  write_code h a w := ok (h.1.write32 a.bv w.bv, h.2)
  read _ _ := ok none
  write h _ _ := ok (false, h)
  output h _ _ _ := ok (0#u64, h)
  map h _ _ := ok (false, h)
  unmap h _ _ := ok (false, h)
  new_object h := ok (none, h)
  map_object h _ _ _ _ _ := ok (false, h)
  image_size _ := ok 0#u64
  read_image h _ _ _ := ok (0#u64, h)
  clock _ _ := ok 0#u64
  input h _ _ := ok (0#u64, h)
  wait h _ _ := ok h
  terminal _ := ok 0#u64
  signals h := ok (0#u64, h)
  random h _ _ := ok (false, h)
  file h _ _ _ _ _ := ok (0#u64, h)
  net h _ _ _ _ _ := ok (0#u64, h)
  named h _ _ _ _ _ _ _ := ok (0#u64, h)
  network _ := ok true
  loopback _ := ok false
  connect h _ _ _ := ok (0#u64, h)
  account h := ok (h.2, fun a => (h.1, a))
  over h := ok h

/-- The toy host does what the setup assumes. -/
theorem toy_setupOk : SetupOk toyHost Prod.fst := by
  refine ⟨fun h n => ⟨_, _, rfl, ?_⟩, fun h n => ⟨_, _, rfl, ?_⟩, fun h a ws _ => ⟨_, rfl, rfl⟩,
    fun h a v _ => ⟨_, rfl, rfl⟩, fun h a w _ => ⟨_, rfl, rfl⟩,
    fun h => ⟨_, _, rfl, fun _ => rfl⟩, fun h => ⟨_, rfl⟩⟩
  · intro a ha
    cases ha
    refine ⟨fun x h1 h2 => ?_, fun x hx => ?_⟩
    · simp [Memory.perm, h1, h2]
    · simp [hx]
  · intro a ha
    cases ha
    refine ⟨fun x h1 h2 => ?_, fun x hx => ?_⟩
    · simp [Memory.perm, Memory.isLazyFree, Memory.read8, h1, h2, Perm.rx, Perm.rwx]
    · simp [hx]

/-- The toy host does what the gate assumes, for every layout. -/
theorem toy_hostOk (L : Sfi.Layout) : HostOk toyHost Prod.fst L :=
  ⟨fun _ _ _ _ => ⟨_, rfl, rfl⟩, fun _ _ _ _ => ⟨_, rfl⟩,
    fun _ _ _ _ _ => ⟨_, _, rfl, fun _ => rfl, fun _ _ => rfl⟩,
    fun _ _ _ _ _ _ _ => ⟨_, _, rfl, rfl⟩, fun _ _ _ _ _ => ⟨_, _, rfl, fun _ _ => rfl⟩,
    fun _ _ _ _ _ => ⟨_, _, rfl, fun _ _ => rfl⟩, fun _ => ⟨_, _, rfl, rfl⟩,
    fun _ _ _ _ _ _ _ _ => ⟨_, _, rfl, fun _ _ => rfl⟩, fun _ => ⟨_, rfl⟩,
    fun _ _ _ _ _ _ => ⟨_, _, rfl, fun _ => rfl, fun _ _ => rfl⟩, fun _ _ => ⟨_, rfl⟩,
    fun _ _ _ _ _ => ⟨_, _, rfl, fun _ => rfl, fun _ _ => rfl⟩, fun _ _ _ => ⟨_, rfl, rfl⟩,
    fun _ => ⟨_, rfl⟩, fun _ => ⟨_, _, rfl, rfl⟩,
    fun _ _ _ _ _ => ⟨_, _, rfl, fun _ => rfl, fun _ _ => rfl⟩,
    fun _ _ _ _ _ _ _ _ => ⟨_, _, rfl, fun _ => rfl, fun _ _ => rfl⟩,
    fun _ _ _ _ _ _ _ _ => ⟨_, _, rfl, fun _ => rfl, fun _ _ => rfl⟩,
    fun _ _ _ _ _ _ _ _ _ _ _ _ => ⟨_, _, rfl, fun _ => rfl, fun _ _ => rfl⟩,
    fun _ => ⟨_, rfl⟩, fun _ => ⟨_, rfl⟩, fun _ _ _ _ _ _ _ _ _ => ⟨_, _, rfl, rfl⟩,
    fun _ => ⟨_, _, rfl, fun _ => rfl⟩, fun _ => ⟨_, rfl, rfl⟩⟩

/-- The toy host keeps the account as the count of memory assumes. -/
theorem toy_accountKept : AccountKept toyHost Prod.snd := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_⟩
  · intro h a back e
    cases Result.ok_injective e
    exact ⟨⟨rfl, rfl, rfl, rfl⟩, fun _ => ⟨rfl, rfl, rfl, rfl⟩⟩
  all_goals
    intros
    rename_i e
    cases Result.ok_injective e
    exact ⟨rfl, rfl, rfl, rfl⟩

/-- info: 'CheckerProof.toy_setupOk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms toy_setupOk

/-- info: 'CheckerProof.toy_accountKept' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms toy_accountKept

end CheckerProof
