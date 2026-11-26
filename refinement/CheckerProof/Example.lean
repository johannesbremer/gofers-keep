/-
  The assumptions about the host layer can be met.

  `keep_run` assumes of the host layer what `SetupOk` and `HostOk` say. Here
  is a host layer written in Lean that does what they say: its state is the
  machine's memory itself, its reservations hand out two fixed addresses,
  and its writes write. So the two assumptions do not contradict each
  other, and the theorems that rest on them are not empty for that reason.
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

/-- Where the toy host puts the tenant's region: at 64 GiB. -/
def toyRegion : U64 := 68719476736#u64

/-- Where the toy host puts the code memory: one page before 1 TiB. -/
def toyCode : U64 := 1099511611392#u64

/-- A host layer whose state is the machine's memory. -/
def toyHost : Host Memory where
  reserve_region h n := ok (some toyRegion,
    ⟨fun x => if toyRegion.val ≤ x.toNat ∧ x.toNat < toyRegion.val + n.val then none
      else h.cells x⟩)
  reserve_code h n := ok (some toyCode,
    ⟨fun x => if toyCode.val ≤ x.toNat ∧ x.toNat < toyCode.val + n.val then
        some (some Perm.rx, 0#8)
      else h.cells x⟩)
  write_page h a ws := ok (writeWords h a.bv (ws.val.map (·.bv)))
  write_addr h a v := ok (h.write64 a.bv v.bv)
  write_code h a w := ok (h.write32 a.bv w.bv)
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

/-- The toy host does what the setup assumes. -/
theorem toy_setupOk : SetupOk toyHost id := by
  refine ⟨fun h n => ⟨_, _, rfl, ?_⟩, fun h n => ⟨_, _, rfl, ?_⟩, fun h a ws _ => ⟨_, rfl, rfl⟩,
    fun h a v _ => ⟨_, rfl, rfl⟩, fun h a w _ => ⟨_, rfl, rfl⟩⟩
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
theorem toy_hostOk (L : Sfi.Layout) : HostOk toyHost id L :=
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
    fun _ _ _ _ _ _ _ _ => ⟨_, _, rfl, fun _ => rfl, fun _ _ => rfl⟩⟩

/-- info: 'CheckerProof.toy_setupOk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms toy_setupOk

end CheckerProof
