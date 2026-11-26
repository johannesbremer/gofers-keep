/-
  The gate (`checker/src/gate.rs`): what the nucleus does for sandboxed
  code, proven against the invariant of the sandbox proof on arm64.

  Untrusted code (the translator, the emulation of system calls) holds a
  gate and can only call its methods. The theorems here say that whatever
  it calls, with whatever arguments:
  * the code cache still holds only what may be there (`calls_keep`), since
    `install` is the only method that writes to it and asks the checker;
  * no permission outside the tenant's region changes, and no byte outside
    the code cache and the tenant's region changes (`calls_keep`). Inside
    the region `map`, `unmap` and `map_object` change what memory the
    tenant has;
  * the registers `start` gives are those the sandbox relies on, and the
    address `resume` gives is an address of the code cache (`start_spec`,
    `resume_spec`).
  `start_inv` and `resume_inv` put this together: a machine state with the
  gate's memory, and with registers from the gate where the sandbox relies
  on them, satisfies the invariant.

  Assumed: the host layer (`HostOk`), and that the entry code puts the
  gate's values into the machine and keeps the other registers the sandbox
  relies on (`Started`, `Resumed`).
-/
import CheckerProof.Layout
import SfiArm64.Install

open Aeneas Aeneas.Std Result

set_option maxRecDepth 2048

namespace CheckerProof

open Arm64 (State Memory Program)
open SfiArm64 (Fits Inv MemOk CodeOk greg inCode)
open checker.gate (Gate Host Start)

/-! ## The host layer -/

/-- What the proofs assume of the host layer. `mem` says which memory a
state of the host layer stands for. Writing code writes that word and
nothing else; writing data changes bytes of the region only; reading and
output change no memory; mapping and unmapping change bytes and permissions
of the region only (`cells` holds both), also when it is a memory object
that is mapped; making a memory object changes no memory that has an
address; reading the container's image and standard input changes bytes
of the region only, and so do filling memory with random bytes and a call
on the files of the tenant's directory or on one of its sockets, whatever
the call is; asking for
the time and waiting change no memory, and neither do asking for the
terminal's size and for the signals from outside; none of them fails.

That memory of an object is the same bytes at every place it is mapped is
not said here: the engine's memory has no such thing. It is the move
`share` of the run theorem (`WholeRun.lean`).

Each is assumed only for the arguments the gate is meant to pass: an
address of the code cache, eight bytes of the region, a range of the region
and one of the two output streams. If the gate passed anything else, the
proofs below would fail. -/
structure HostOk {H : Type} (inst : Host H) (mem : H → Memory) (L : Sfi.Layout) : Prop where
  write_code : ∀ h (a : U64) (w : U32), Sfi.validPc L a.val →
    ∃ h', inst.write_code h a w = ok h' ∧ mem h' = (mem h).write32 a.bv w.bv
  read : ∀ h (a : U64), L.base ≤ a.val → a.val + 8 ≤ L.base + Sfi.dataSize →
    ∃ r, inst.read h a = ok r
  write : ∀ h (a v : U64), L.base ≤ a.val → a.val + 8 ≤ L.base + Sfi.dataSize →
    ∃ b h', inst.write h a v = ok (b, h') ∧ (∀ x, (mem h').perm x = (mem h).perm x) ∧
      (∀ x : BitVec 64, ¬ Sfi.validAddr L x.toNat → (mem h').cells x = (mem h).cells x)
  output : ∀ h (fd : U32) (a len : U64), fd.val = 1 ∨ fd.val = 2 → L.base ≤ a.val →
    a.val + len.val ≤ L.base + Sfi.dataSize →
    ∃ r h', inst.output h fd a len = ok (r, h') ∧ mem h' = mem h
  map : ∀ h (a len : U64), L.base ≤ a.val → a.val + len.val ≤ L.base + Sfi.dataSize →
    ∃ b h', inst.map h a len = ok (b, h') ∧
      (∀ x : BitVec 64, ¬ Sfi.validAddr L x.toNat → (mem h').cells x = (mem h).cells x)
  unmap : ∀ h (a len : U64), L.base ≤ a.val → a.val + len.val ≤ L.base + Sfi.dataSize →
    ∃ b h', inst.unmap h a len = ok (b, h') ∧
      (∀ x : BitVec 64, ¬ Sfi.validAddr L x.toNat → (mem h').cells x = (mem h).cells x)
  new_object : ∀ h, ∃ r h', inst.new_object h = ok (r, h') ∧ mem h' = mem h
  map_object : ∀ h (a len obj off : U64) (w : Bool), L.base ≤ a.val →
    a.val + len.val ≤ L.base + Sfi.dataSize →
    ∃ b h', inst.map_object h a len obj off w = ok (b, h') ∧
      (∀ x : BitVec 64, ¬ Sfi.validAddr L x.toNat → (mem h').cells x = (mem h).cells x)
  image_size : ∀ h, ∃ r, inst.image_size h = ok r
  read_image : ∀ h (a len off : U64), L.base ≤ a.val →
    a.val + len.val ≤ L.base + Sfi.dataSize →
    ∃ r h', inst.read_image h a len off = ok (r, h') ∧
      (∀ x, (mem h').perm x = (mem h).perm x) ∧
      (∀ x : BitVec 64, ¬ Sfi.validAddr L x.toNat → (mem h').cells x = (mem h).cells x)
  clock : ∀ h (which : U32), ∃ r, inst.clock h which = ok r
  input : ∀ h (a len : U64), L.base ≤ a.val → a.val + len.val ≤ L.base + Sfi.dataSize →
    ∃ r h', inst.input h a len = ok (r, h') ∧
      (∀ x, (mem h').perm x = (mem h).perm x) ∧
      (∀ x : BitVec 64, ¬ Sfi.validAddr L x.toNat → (mem h').cells x = (mem h).cells x)
  wait : ∀ h (ns : U64) (w : U32), ∃ h', inst.wait h ns w = ok h' ∧ mem h' = mem h
  terminal : ∀ h, ∃ r, inst.terminal h = ok r
  signals : ∀ h, ∃ r h', inst.signals h = ok (r, h') ∧ mem h' = mem h
  random : ∀ h (a len : U64), L.base ≤ a.val → a.val + len.val ≤ L.base + Sfi.dataSize →
    ∃ b h', inst.random h a len = ok (b, h') ∧
      (∀ x, (mem h').perm x = (mem h).perm x) ∧
      (∀ x : BitVec 64, ¬ Sfi.validAddr L x.toNat → (mem h').cells x = (mem h).cells x)
  file : ∀ h (op : U32) (hd a len arg : U64), L.base ≤ a.val →
    a.val + len.val ≤ L.base + Sfi.dataSize →
    ∃ r h', inst.file h op hd a len arg = ok (r, h') ∧
      (∀ x, (mem h').perm x = (mem h).perm x) ∧
      (∀ x : BitVec 64, ¬ Sfi.validAddr L x.toNat → (mem h').cells x = (mem h).cells x)
  net : ∀ h (op : U32) (hd a len arg : U64), L.base ≤ a.val →
    a.val + len.val ≤ L.base + Sfi.dataSize →
    ∃ r h', inst.net h op hd a len arg = ok (r, h') ∧
      (∀ x, (mem h').perm x = (mem h).perm x) ∧
      (∀ x : BitVec 64, ¬ Sfi.validAddr L x.toNat → (mem h').cells x = (mem h).cells x)

/-! ## Registers -/

/-- The registers for the first entry hold what the invariant asks. -/
structure StartOk (L : Sfi.Layout) (r : Start) : Prop where
  rt : Sfi.validPc L r.rt.val
  rs : Sfi.validAddr L r.rs.val
  ra : Sfi.validAddr L r.ra.val
  rc : r.rc.val = L.codeBase
  rb : r.rb.val = L.base

/-- `start` does not panic, and the registers it gives are right. -/
theorem start_spec {H : Type} (inst : Host H) {g : Gate H} {L : Sfi.Layout}
    (hl : LayoutRel g.layout L) (hp : Placed L) (sp target : U64) :
    Gate.start inst g sp target ⦃ o => ∀ r, o = some r → StartOk L r ⦄ := by
  unfold Gate.start
  have hds : checker.DATA_SIZE.val = 4294967296 := by simp [checker.DATA_SIZE]
  have hlim := hp.dataLimit
  simp only [Sfi.dataSize, hl.base, hl.guard] at hlim
  step*
  all_goals intro r hr
  all_goals simp at hr
  subst hr
  have hv : Sfi.validPc L target.val := by simp_all
  refine ⟨hv, ?_, ?_, hl.codeBase.symm, hl.base.symm⟩
  · simp only [Sfi.validAddr, hl.base, Sfi.dataSize]; scalar_tac
  · simp only [Sfi.validAddr, hl.base, Sfi.dataSize]; omega

/-- `resume` does not panic. What it gives is the address it was asked for,
and an address of the code cache. -/
theorem resume_spec {H : Type} (inst : Host H) {g : Gate H} {L : Sfi.Layout}
    (hl : LayoutRel g.layout L) (target : U64) :
    Gate.resume inst g target ⦃ o => ∀ a, o = some a → a = target ∧ Sfi.validPc L a.val ⦄ := by
  unfold Gate.resume
  step*

/-! ## Memory -/

/-- `install` does not panic. Either the checker accepted the word at an
address of the code cache that is not the entry slot, and exactly that word
was written, or nothing happened. -/
theorem install_spec {H : Type} {inst : Host H} {mem : H → Memory} {L : Sfi.Layout}
    (hok : HostOk inst mem L) {g : Gate H} (hl : LayoutRel g.layout L) (a : U64) (w : U32) :
    Gate.install inst g a w ⦃ b g' => g'.layout = g.layout ∧
      ((b = true ∧ a.val ≠ L.codeBase ∧ Sfi.validPc L a.val ∧
          Sfi.acceptsWord L a.val w.bv = true ∧
          mem g'.host = (mem g.host).write32 a.bv w.bv) ∨
        (b = false ∧ g' = g)) ⦄ := by
  unfold Gate.install
  split
  · rename_i hne
    have hne' : a.val ≠ L.codeBase := by
      rw [hl.codeBase]
      intro hc
      have : a = g.layout.code_base := by scalar_tac
      simp [this] at hne
    step with may_install_spec hl a w as ⟨b, hb⟩
    split
    · have hv : Sfi.validPc L a.val := by simp_all
      obtain ⟨h', he, hm⟩ := hok.write_code g.host a w hv
      simp only [he]
      simp_all
    · simp_all
  · simp

/-- `read` does not panic. It has no effect. -/
theorem read_spec {H : Type} {inst : Host H} {mem : H → Memory} {L : Sfi.Layout}
    (hok : HostOk inst mem L) {g : Gate H} (hl : LayoutRel g.layout L) (hp : Placed L) (x : U64) :
    Gate.read inst g x ⦃ _ => True ⦄ := by
  unfold Gate.read
  have hds : checker.DATA_SIZE.val = 4294967296 := by simp [checker.DATA_SIZE]
  have hlim := hp.dataLimit
  simp only [Sfi.dataSize, hl.base, hl.guard] at hlim
  step*
  obtain ⟨r, hr⟩ := hok.read g.host i1 (by rw [hl.base]; scalar_tac)
    (by rw [hl.base]; simp only [Sfi.dataSize]; scalar_tac)
  rw [hr]
  simp

/-- `write` does not panic. It changes no permission and no byte outside
the tenant's region. -/
theorem write_spec {H : Type} {inst : Host H} {mem : H → Memory} {L : Sfi.Layout}
    (hok : HostOk inst mem L) {g : Gate H} (hl : LayoutRel g.layout L) (hp : Placed L)
    (x v : U64) :
    Gate.write inst g x v ⦃ _ g' => g'.layout = g.layout ∧
      (∀ a, (mem g'.host).perm a = (mem g.host).perm a) ∧
      (∀ a : BitVec 64, ¬ Sfi.validAddr L a.toNat →
        (mem g'.host).cells a = (mem g.host).cells a) ⦄ := by
  unfold Gate.write
  have hds : checker.DATA_SIZE.val = 4294967296 := by simp [checker.DATA_SIZE]
  have hlim := hp.dataLimit
  simp only [Sfi.dataSize, hl.base, hl.guard] at hlim
  step*
  obtain ⟨b, h', he, hperm, hcells⟩ := hok.write g.host i1 v (by rw [hl.base]; scalar_tac)
    (by rw [hl.base]; simp only [Sfi.dataSize]; scalar_tac)
  simp only [he]
  simp
  exact ⟨hperm, hcells⟩

/-- `output` does not panic and changes no memory. -/
theorem output_spec {H : Type} {inst : Host H} {mem : H → Memory} {L : Sfi.Layout}
    (hok : HostOk inst mem L) {g : Gate H} (hl : LayoutRel g.layout L) (hp : Placed L)
    (fd : U32) (x len : U64) :
    Gate.output inst g fd x len ⦃ _ g' => g'.layout = g.layout ∧ mem g'.host = mem g.host ⦄ := by
  unfold Gate.output
  have hds : checker.DATA_SIZE.val = 4294967296 := by simp [checker.DATA_SIZE]
  have hlim := hp.dataLimit
  simp only [Sfi.dataSize, hl.base, hl.guard] at hlim
  split
  · step*
    obtain ⟨r, h', he, hm⟩ := hok.output g.host fd i1 len (by simp_all)
      (by rw [hl.base]; scalar_tac) (by rw [hl.base]; simp only [Sfi.dataSize]; scalar_tac)
    simp [he, hm]
  · split
    · step*
      obtain ⟨r, h', he, hm⟩ := hok.output g.host fd i1 len (by simp_all)
        (by rw [hl.base]; scalar_tac) (by rw [hl.base]; simp only [Sfi.dataSize]; scalar_tac)
      simp [he, hm]
    · simp

/-- `map` does not panic. Outside the tenant's region it changes no byte and
no permission. -/
theorem map_spec {H : Type} {inst : Host H} {mem : H → Memory} {L : Sfi.Layout}
    (hok : HostOk inst mem L) {g : Gate H} (hl : LayoutRel g.layout L) (hp : Placed L)
    (x len : U64) :
    Gate.map inst g x len ⦃ _ g' => g'.layout = g.layout ∧
      (∀ a : BitVec 64, ¬ Sfi.validAddr L a.toNat →
        (mem g'.host).cells a = (mem g.host).cells a) ⦄ := by
  unfold Gate.map
  have hds : checker.DATA_SIZE.val = 4294967296 := by simp [checker.DATA_SIZE]
  have hlim := hp.dataLimit
  simp only [Sfi.dataSize, hl.base, hl.guard] at hlim
  step*
  obtain ⟨b, h', he, hcells⟩ := hok.map g.host i1 len (by rw [hl.base]; scalar_tac)
    (by rw [hl.base]; simp only [Sfi.dataSize]; scalar_tac)
  simp only [he]
  simp
  exact hcells

/-- `unmap` does not panic. Outside the tenant's region it changes no byte
and no permission. -/
theorem unmap_spec {H : Type} {inst : Host H} {mem : H → Memory} {L : Sfi.Layout}
    (hok : HostOk inst mem L) {g : Gate H} (hl : LayoutRel g.layout L) (hp : Placed L)
    (x len : U64) :
    Gate.unmap inst g x len ⦃ _ g' => g'.layout = g.layout ∧
      (∀ a : BitVec 64, ¬ Sfi.validAddr L a.toNat →
        (mem g'.host).cells a = (mem g.host).cells a) ⦄ := by
  unfold Gate.unmap
  have hds : checker.DATA_SIZE.val = 4294967296 := by simp [checker.DATA_SIZE]
  have hlim := hp.dataLimit
  simp only [Sfi.dataSize, hl.base, hl.guard] at hlim
  step*
  obtain ⟨b, h', he, hcells⟩ := hok.unmap g.host i1 len (by rw [hl.base]; scalar_tac)
    (by rw [hl.base]; simp only [Sfi.dataSize]; scalar_tac)
  simp only [he]
  simp
  exact hcells

/-- `new_object` does not panic and changes no memory. -/
theorem new_object_spec {H : Type} {inst : Host H} {mem : H → Memory} {L : Sfi.Layout}
    (hok : HostOk inst mem L) (g : Gate H) :
    Gate.new_object inst g ⦃ _ g' => g'.layout = g.layout ∧ mem g'.host = mem g.host ⦄ := by
  unfold Gate.new_object
  obtain ⟨r, h', he, hm⟩ := hok.new_object g.host
  simp [he, hm]

/-- `map_object` does not panic. Outside the tenant's region it changes no
byte and no permission, whatever object, offset and access it is asked
for. -/
theorem map_object_spec {H : Type} {inst : Host H} {mem : H → Memory} {L : Sfi.Layout}
    (hok : HostOk inst mem L) {g : Gate H} (hl : LayoutRel g.layout L) (hp : Placed L)
    (x len obj off : U64) (w : Bool) :
    Gate.map_object inst g x len obj off w ⦃ _ g' => g'.layout = g.layout ∧
      (∀ a : BitVec 64, ¬ Sfi.validAddr L a.toNat →
        (mem g'.host).cells a = (mem g.host).cells a) ⦄ := by
  unfold Gate.map_object
  have hds : checker.DATA_SIZE.val = 4294967296 := by simp [checker.DATA_SIZE]
  have hlim := hp.dataLimit
  simp only [Sfi.dataSize, hl.base, hl.guard] at hlim
  step*
  obtain ⟨b, h', he, hcells⟩ := hok.map_object g.host i1 len obj off w
    (by rw [hl.base]; scalar_tac) (by rw [hl.base]; simp only [Sfi.dataSize]; scalar_tac)
  simp only [he]
  simp
  exact hcells

/-- `image_size` does not panic. It has no effect. -/
theorem image_size_spec {H : Type} {inst : Host H} {mem : H → Memory} {L : Sfi.Layout}
    (hok : HostOk inst mem L) (g : Gate H) : Gate.image_size inst g ⦃ _ => True ⦄ := by
  unfold Gate.image_size
  obtain ⟨r, hr⟩ := hok.image_size g.host
  simp [hr]

/-- `read_image` does not panic. It changes no permission and no byte
outside the tenant's region, whatever part of the image it is asked for. -/
theorem read_image_spec {H : Type} {inst : Host H} {mem : H → Memory} {L : Sfi.Layout}
    (hok : HostOk inst mem L) {g : Gate H} (hl : LayoutRel g.layout L) (hp : Placed L)
    (x len off : U64) :
    Gate.read_image inst g x len off ⦃ _ g' => g'.layout = g.layout ∧
      (∀ a, (mem g'.host).perm a = (mem g.host).perm a) ∧
      (∀ a : BitVec 64, ¬ Sfi.validAddr L a.toNat →
        (mem g'.host).cells a = (mem g.host).cells a) ⦄ := by
  unfold Gate.read_image
  have hds : checker.DATA_SIZE.val = 4294967296 := by simp [checker.DATA_SIZE]
  have hlim := hp.dataLimit
  simp only [Sfi.dataSize, hl.base, hl.guard] at hlim
  step*
  obtain ⟨r, h', he, hperm, hcells⟩ := hok.read_image g.host i1 len off
    (by rw [hl.base]; scalar_tac) (by rw [hl.base]; simp only [Sfi.dataSize]; scalar_tac)
  simp only [he]
  simp
  exact ⟨hperm, hcells⟩

/-- `clock` does not panic. It has no effect. -/
theorem clock_spec {H : Type} {inst : Host H} {mem : H → Memory} {L : Sfi.Layout}
    (hok : HostOk inst mem L) (g : Gate H) (which : U32) :
    Gate.clock inst g which ⦃ _ => True ⦄ := by
  unfold Gate.clock
  obtain ⟨r, hr⟩ := hok.clock g.host which
  simp [hr]

/-- `input` does not panic. It changes no permission and no byte outside
the tenant's region. -/
theorem input_spec {H : Type} {inst : Host H} {mem : H → Memory} {L : Sfi.Layout}
    (hok : HostOk inst mem L) {g : Gate H} (hl : LayoutRel g.layout L) (hp : Placed L)
    (x len : U64) :
    Gate.input inst g x len ⦃ _ g' => g'.layout = g.layout ∧
      (∀ a, (mem g'.host).perm a = (mem g.host).perm a) ∧
      (∀ a : BitVec 64, ¬ Sfi.validAddr L a.toNat →
        (mem g'.host).cells a = (mem g.host).cells a) ⦄ := by
  unfold Gate.input
  have hds : checker.DATA_SIZE.val = 4294967296 := by simp [checker.DATA_SIZE]
  have hlim := hp.dataLimit
  simp only [Sfi.dataSize, hl.base, hl.guard] at hlim
  step*
  obtain ⟨r, h', he, hperm, hcells⟩ := hok.input g.host i1 len
    (by rw [hl.base]; scalar_tac) (by rw [hl.base]; simp only [Sfi.dataSize]; scalar_tac)
  simp only [he]
  simp
  exact ⟨hperm, hcells⟩

/-- `random` does not panic. It changes no permission and no byte outside
the tenant's region. -/
theorem random_spec {H : Type} {inst : Host H} {mem : H → Memory} {L : Sfi.Layout}
    (hok : HostOk inst mem L) {g : Gate H} (hl : LayoutRel g.layout L) (hp : Placed L)
    (x len : U64) :
    Gate.random inst g x len ⦃ _ g' => g'.layout = g.layout ∧
      (∀ a, (mem g'.host).perm a = (mem g.host).perm a) ∧
      (∀ a : BitVec 64, ¬ Sfi.validAddr L a.toNat →
        (mem g'.host).cells a = (mem g.host).cells a) ⦄ := by
  unfold Gate.random
  have hds : checker.DATA_SIZE.val = 4294967296 := by simp [checker.DATA_SIZE]
  have hlim := hp.dataLimit
  simp only [Sfi.dataSize, hl.base, hl.guard] at hlim
  step*
  obtain ⟨b, h', he, hperm, hcells⟩ := hok.random g.host i1 len
    (by rw [hl.base]; scalar_tac) (by rw [hl.base]; simp only [Sfi.dataSize]; scalar_tac)
  simp only [he]
  simp
  exact ⟨hperm, hcells⟩

/-- `file` does not panic. Whatever the call on the tenant's files is, it
changes no permission and no byte outside the tenant's region. -/
theorem file_spec {H : Type} {inst : Host H} {mem : H → Memory} {L : Sfi.Layout}
    (hok : HostOk inst mem L) {g : Gate H} (hl : LayoutRel g.layout L) (hp : Placed L)
    (op : U32) (hd x len arg : U64) :
    Gate.file inst g op hd x len arg ⦃ _ g' => g'.layout = g.layout ∧
      (∀ a, (mem g'.host).perm a = (mem g.host).perm a) ∧
      (∀ a : BitVec 64, ¬ Sfi.validAddr L a.toNat →
        (mem g'.host).cells a = (mem g.host).cells a) ⦄ := by
  unfold Gate.file
  have hds : checker.DATA_SIZE.val = 4294967296 := by simp [checker.DATA_SIZE]
  have hlim := hp.dataLimit
  simp only [Sfi.dataSize, hl.base, hl.guard] at hlim
  step*
  obtain ⟨r, h', he, hperm, hcells⟩ := hok.file g.host op hd i1 len arg
    (by rw [hl.base]; scalar_tac) (by rw [hl.base]; simp only [Sfi.dataSize]; scalar_tac)
  simp only [he]
  simp
  exact ⟨hperm, hcells⟩

/-- `net` does not panic. Whatever the call on the tenant's sockets is, it
changes no permission and no byte outside the tenant's region. -/
theorem net_spec {H : Type} {inst : Host H} {mem : H → Memory} {L : Sfi.Layout}
    (hok : HostOk inst mem L) {g : Gate H} (hl : LayoutRel g.layout L) (hp : Placed L)
    (op : U32) (hd x len arg : U64) :
    Gate.net inst g op hd x len arg ⦃ _ g' => g'.layout = g.layout ∧
      (∀ a, (mem g'.host).perm a = (mem g.host).perm a) ∧
      (∀ a : BitVec 64, ¬ Sfi.validAddr L a.toNat →
        (mem g'.host).cells a = (mem g.host).cells a) ⦄ := by
  unfold Gate.net
  have hds : checker.DATA_SIZE.val = 4294967296 := by simp [checker.DATA_SIZE]
  have hlim := hp.dataLimit
  simp only [Sfi.dataSize, hl.base, hl.guard] at hlim
  step*
  obtain ⟨r, h', he, hperm, hcells⟩ := hok.net g.host op hd i1 len arg
    (by rw [hl.base]; scalar_tac) (by rw [hl.base]; simp only [Sfi.dataSize]; scalar_tac)
  simp only [he]
  simp
  exact ⟨hperm, hcells⟩

/-- `wait` does not panic and changes no memory. -/
theorem wait_spec {H : Type} {inst : Host H} {mem : H → Memory} {L : Sfi.Layout}
    (hok : HostOk inst mem L) (g : Gate H) (ns : U64) (w : U32) :
    Gate.wait inst g ns w ⦃ g' => g'.layout = g.layout ∧ mem g'.host = mem g.host ⦄ := by
  unfold Gate.wait
  obtain ⟨h', he, hm⟩ := hok.wait g.host ns w
  simp [he, hm]

/-- `terminal` does not panic. It has no effect. -/
theorem terminal_spec {H : Type} {inst : Host H} {mem : H → Memory} {L : Sfi.Layout}
    (hok : HostOk inst mem L) (g : Gate H) :
    Gate.terminal inst g ⦃ _ => True ⦄ := by
  unfold Gate.terminal
  obtain ⟨r, hr⟩ := hok.terminal g.host
  simp [hr]

/-- `signals` does not panic and changes no memory. -/
theorem signals_spec {H : Type} {inst : Host H} {mem : H → Memory} {L : Sfi.Layout}
    (hok : HostOk inst mem L) (g : Gate H) :
    Gate.signals inst g ⦃ _ g' => g'.layout = g.layout ∧ mem g'.host = mem g.host ⦄ := by
  unfold Gate.signals
  obtain ⟨r, h', he, hm⟩ := hok.signals g.host
  simp [he, hm]

/-! ## Any use of the gate -/

/-- Any number of calls of the gate's methods that can change it, with any
arguments. This is all that code without `unsafe` and outside the gate's
module can do to a gate. -/
inductive Calls {H : Type} (inst : Host H) : Gate H → Gate H → Prop where
  | refl (g : Gate H) : Calls inst g g
  | install {g g' g'' : Gate H} (a : U64) (w : U32) (b : Bool)
      (h : Gate.install inst g a w = ok (b, g')) (hr : Calls inst g' g'') : Calls inst g g''
  | write {g g' g'' : Gate H} (x v : U64) (b : Bool)
      (h : Gate.write inst g x v = ok (b, g')) (hr : Calls inst g' g'') : Calls inst g g''
  | output {g g' g'' : Gate H} (fd : U32) (x len : U64) (r : Option U64)
      (h : Gate.output inst g fd x len = ok (r, g')) (hr : Calls inst g' g'') : Calls inst g g''
  | map {g g' g'' : Gate H} (x len : U64) (b : Bool)
      (h : Gate.map inst g x len = ok (b, g')) (hr : Calls inst g' g'') : Calls inst g g''
  | unmap {g g' g'' : Gate H} (x len : U64) (b : Bool)
      (h : Gate.unmap inst g x len = ok (b, g')) (hr : Calls inst g' g'') : Calls inst g g''
  | new_object {g g' g'' : Gate H} (r : Option U64)
      (h : Gate.new_object inst g = ok (r, g')) (hr : Calls inst g' g'') : Calls inst g g''
  | map_object {g g' g'' : Gate H} (x len obj off : U64) (w b : Bool)
      (h : Gate.map_object inst g x len obj off w = ok (b, g')) (hr : Calls inst g' g'') :
      Calls inst g g''
  | read_image {g g' g'' : Gate H} (x len off : U64) (r : Option U64)
      (h : Gate.read_image inst g x len off = ok (r, g')) (hr : Calls inst g' g'') :
      Calls inst g g''
  | input {g g' g'' : Gate H} (x len : U64) (r : Option U64)
      (h : Gate.input inst g x len = ok (r, g')) (hr : Calls inst g' g'') : Calls inst g g''
  | wait {g g' g'' : Gate H} (ns : U64) (w : U32)
      (h : Gate.wait inst g ns w = ok g') (hr : Calls inst g' g'') : Calls inst g g''
  | signals {g g' g'' : Gate H} (r : U64)
      (h : Gate.signals inst g = ok (r, g')) (hr : Calls inst g' g'') : Calls inst g g''
  | random {g g' g'' : Gate H} (x len : U64) (b : Bool)
      (h : Gate.random inst g x len = ok (b, g')) (hr : Calls inst g' g'') : Calls inst g g''
  | file {g g' g'' : Gate H} (op : U32) (hd x len arg : U64) (r : Option U64)
      (h : Gate.file inst g op hd x len arg = ok (r, g')) (hr : Calls inst g' g'') :
      Calls inst g g''
  | net {g g' g'' : Gate H} (op : U32) (hd x len arg : U64) (r : Option U64)
      (h : Gate.net inst g op hd x len arg = ok (r, g')) (hr : Calls inst g' g'') :
      Calls inst g g''

/-- Whatever is called on the gate: the layout stays, the code cache still
holds only what may be there, no permission outside the tenant's region has
changed, no byte outside the code cache and the tenant's region has
changed, and the entry slot is as it was. -/
theorem calls_keep {H : Type} {inst : Host H} {mem : H → Memory} {L : Sfi.Layout}
    (hok : HostOk inst mem L) (hp : Placed L) {prog : Program} {g g' : Gate H}
    (hl : LayoutRel g.layout L) (hc : CodeOk prog L (mem g.host)) (h : Calls inst g g') :
    g'.layout = g.layout ∧ CodeOk prog L (mem g'.host) ∧
      (∀ b : BitVec 64, ¬ Sfi.validAddr L b.toNat →
        (mem g'.host).perm b = (mem g.host).perm b) ∧
      (∀ b : BitVec 64, ¬ inCode L b.toNat → ¬ Sfi.validAddr L b.toNat →
        (mem g'.host).cells b = (mem g.host).cells b) ∧
      (∀ i, i < 4 → (mem g'.host).cells (BitVec.ofNat 64 L.codeBase + BitVec.ofNat 64 i) =
        (mem g.host).cells (BitVec.ofNat 64 L.codeBase + BitVec.ofNat 64 i)) := by
  -- A byte of the entry slot is not a byte of the tenant's region.
  have hslot : ∀ i, i < 4 →
      ¬ Sfi.validAddr L (BitVec.ofNat 64 L.codeBase + BitVec.ofNat 64 i).toNat := by
    intro i hi
    apply SfiArm64.code_not_region hp.fits
    have h2 := hp.fits.code
    simp only [inCode, Sfi.codeSize, BitVec.toNat_add, BitVec.toNat_ofNat] at *
    omega
  induction h with
  | refl g => exact ⟨rfl, hc, fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ => rfl⟩
  | install a w b h _ ih =>
    have hs := install_spec hok hl a w
    rw [h] at hs
    simp only [WP.spec_ok, WP.uncurry'_pair] at hs
    obtain ⟨hlay, hcase⟩ := hs
    rcases hcase with ⟨-, hns, hv, hw, hm⟩ | ⟨-, heq⟩
    · have hv' : Sfi.validPc L a.bv.toNat := by simpa using hv
      have hw' : Sfi.acceptsWord L a.bv.toNat w.bv = true := by simpa using hw
      obtain ⟨hc1, hp1, hcell1⟩ := SfiArm64.write32_code hp.fits hc hv' hw'
      obtain ⟨i1, i2, i3, i4, i5⟩ := ih (hlay ▸ hl) (hm ▸ hc1)
      refine ⟨i1.trans hlay, i2, fun b hr => ?_, fun b hb hr => ?_, fun i hi => ?_⟩
      · rw [i3 b hr, hm, hp1 b]
      · rw [i4 b hb hr, hm, hcell1 b hb]
      · -- the word written is not the entry slot
        rw [i5 i hi, hm]
        apply SfiArm64.cells_write32
        intro k hk heq
        have h2 := hp.fits.code
        have h4 := L.codeAligned
        obtain ⟨v1, v2, v3⟩ := hv
        have e := congrArg BitVec.toNat heq
        simp only [Sfi.codeSize, BitVec.toNat_add, BitVec.toNat_ofNat, UScalar.bv_toNat] at *
        omega
    · subst heq
      exact ih hl hc
  | write x v b h _ ih =>
    have hs := write_spec hok hl hp x v
    rw [h] at hs
    simp only [WP.spec_ok, WP.uncurry'_pair] at hs
    obtain ⟨hlay, hperm, hcells⟩ := hs
    obtain ⟨i1, i2, i3, i4, i5⟩ := ih (hlay ▸ hl) (hc.of_outside hp.fits hcells)
    exact ⟨i1.trans hlay, i2, fun b hr => by rw [i3 b hr, hperm b],
      fun b hb hr => by rw [i4 b hb hr, hcells b hr],
      fun i hi => by rw [i5 i hi, hcells _ (hslot i hi)]⟩
  | output fd x len r h _ ih =>
    have hs := output_spec hok hl hp fd x len
    rw [h] at hs
    simp only [WP.spec_ok, WP.uncurry'_pair] at hs
    obtain ⟨hlay, hm⟩ := hs
    obtain ⟨i1, i2, i3, i4, i5⟩ := ih (hlay ▸ hl) (hm ▸ hc)
    exact ⟨i1.trans hlay, i2, fun b hr => by rw [i3 b hr, hm],
      fun b hb hr => by rw [i4 b hb hr, hm], fun i hi => by rw [i5 i hi, hm]⟩
  | map x len b h _ ih =>
    have hs := map_spec hok hl hp x len
    rw [h] at hs
    simp only [WP.spec_ok, WP.uncurry'_pair] at hs
    obtain ⟨hlay, hcells⟩ := hs
    obtain ⟨i1, i2, i3, i4, i5⟩ := ih (hlay ▸ hl) (hc.of_outside hp.fits hcells)
    exact ⟨i1.trans hlay, i2,
      fun b hr => by rw [i3 b hr, SfiArm64.perm_of_cells (hcells b hr)],
      fun b hb hr => by rw [i4 b hb hr, hcells b hr],
      fun i hi => by rw [i5 i hi, hcells _ (hslot i hi)]⟩
  | unmap x len b h _ ih =>
    have hs := unmap_spec hok hl hp x len
    rw [h] at hs
    simp only [WP.spec_ok, WP.uncurry'_pair] at hs
    obtain ⟨hlay, hcells⟩ := hs
    obtain ⟨i1, i2, i3, i4, i5⟩ := ih (hlay ▸ hl) (hc.of_outside hp.fits hcells)
    exact ⟨i1.trans hlay, i2,
      fun b hr => by rw [i3 b hr, SfiArm64.perm_of_cells (hcells b hr)],
      fun b hb hr => by rw [i4 b hb hr, hcells b hr],
      fun i hi => by rw [i5 i hi, hcells _ (hslot i hi)]⟩

  | @new_object g1 _ _ r h _ ih =>
    have hs := new_object_spec hok g1
    rw [h] at hs
    simp only [WP.spec_ok, WP.uncurry'_pair] at hs
    obtain ⟨hlay, hm⟩ := hs
    obtain ⟨i1, i2, i3, i4, i5⟩ := ih (hlay ▸ hl) (hm ▸ hc)
    exact ⟨i1.trans hlay, i2, fun b hr => by rw [i3 b hr, hm],
      fun b hb hr => by rw [i4 b hb hr, hm], fun i hi => by rw [i5 i hi, hm]⟩
  | map_object x len obj off w b h _ ih =>
    have hs := map_object_spec hok hl hp x len obj off w
    rw [h] at hs
    simp only [WP.spec_ok, WP.uncurry'_pair] at hs
    obtain ⟨hlay, hcells⟩ := hs
    obtain ⟨i1, i2, i3, i4, i5⟩ := ih (hlay ▸ hl) (hc.of_outside hp.fits hcells)
    exact ⟨i1.trans hlay, i2,
      fun b hr => by rw [i3 b hr, SfiArm64.perm_of_cells (hcells b hr)],
      fun b hb hr => by rw [i4 b hb hr, hcells b hr],
      fun i hi => by rw [i5 i hi, hcells _ (hslot i hi)]⟩

  | read_image x len off r h _ ih =>
    have hs := read_image_spec hok hl hp x len off
    rw [h] at hs
    simp only [WP.spec_ok, WP.uncurry'_pair] at hs
    obtain ⟨hlay, hperm, hcells⟩ := hs
    obtain ⟨i1, i2, i3, i4, i5⟩ := ih (hlay ▸ hl) (hc.of_outside hp.fits hcells)
    exact ⟨i1.trans hlay, i2, fun b hr => by rw [i3 b hr, hperm b],
      fun b hb hr => by rw [i4 b hb hr, hcells b hr],
      fun i hi => by rw [i5 i hi, hcells _ (hslot i hi)]⟩

  | input x len r h _ ih =>
    have hs := input_spec hok hl hp x len
    rw [h] at hs
    simp only [WP.spec_ok, WP.uncurry'_pair] at hs
    obtain ⟨hlay, hperm, hcells⟩ := hs
    obtain ⟨i1, i2, i3, i4, i5⟩ := ih (hlay ▸ hl) (hc.of_outside hp.fits hcells)
    exact ⟨i1.trans hlay, i2, fun b hr => by rw [i3 b hr, hperm b],
      fun b hb hr => by rw [i4 b hb hr, hcells b hr],
      fun i hi => by rw [i5 i hi, hcells _ (hslot i hi)]⟩
  | random x len b h _ ih =>
    have hs := random_spec hok hl hp x len
    rw [h] at hs
    simp only [WP.spec_ok, WP.uncurry'_pair] at hs
    obtain ⟨hlay, hperm, hcells⟩ := hs
    obtain ⟨i1, i2, i3, i4, i5⟩ := ih (hlay ▸ hl) (hc.of_outside hp.fits hcells)
    exact ⟨i1.trans hlay, i2, fun b hr => by rw [i3 b hr, hperm b],
      fun b hb hr => by rw [i4 b hb hr, hcells b hr],
      fun i hi => by rw [i5 i hi, hcells _ (hslot i hi)]⟩
  | file op hd x len arg r h _ ih =>
    have hs := file_spec hok hl hp op hd x len arg
    rw [h] at hs
    simp only [WP.spec_ok, WP.uncurry'_pair] at hs
    obtain ⟨hlay, hperm, hcells⟩ := hs
    obtain ⟨i1, i2, i3, i4, i5⟩ := ih (hlay ▸ hl) (hc.of_outside hp.fits hcells)
    exact ⟨i1.trans hlay, i2, fun b hr => by rw [i3 b hr, hperm b],
      fun b hb hr => by rw [i4 b hb hr, hcells b hr],
      fun i hi => by rw [i5 i hi, hcells _ (hslot i hi)]⟩
  | net op hd x len arg r h _ ih =>
    have hs := net_spec hok hl hp op hd x len arg
    rw [h] at hs
    simp only [WP.spec_ok, WP.uncurry'_pair] at hs
    obtain ⟨hlay, hperm, hcells⟩ := hs
    obtain ⟨i1, i2, i3, i4, i5⟩ := ih (hlay ▸ hl) (hc.of_outside hp.fits hcells)
    exact ⟨i1.trans hlay, i2, fun b hr => by rw [i3 b hr, hperm b],
      fun b hb hr => by rw [i4 b hb hr, hcells b hr],
      fun i hi => by rw [i5 i hi, hcells _ (hslot i hi)]⟩
  | @signals g1 _ _ r h _ ih =>
    have hs := signals_spec hok g1
    rw [h] at hs
    simp only [WP.spec_ok, WP.uncurry'_pair] at hs
    obtain ⟨hlay, hm⟩ := hs
    obtain ⟨i1, i2, i3, i4, i5⟩ := ih (hlay ▸ hl) (hm ▸ hc)
    exact ⟨i1.trans hlay, i2, fun b hr => by rw [i3 b hr, hm],
      fun b hb hr => by rw [i4 b hb hr, hm], fun i hi => by rw [i5 i hi, hm]⟩
  | @wait g1 _ _ ns w h _ ih =>
    have hs := wait_spec hok g1 ns w
    rw [h] at hs
    simp only [WP.spec_ok] at hs
    obtain ⟨hlay, hm⟩ := hs
    obtain ⟨i1, i2, i3, i4, i5⟩ := ih (hlay ▸ hl) (hm ▸ hc)
    exact ⟨i1.trans hlay, i2, fun b hr => by rw [i3 b hr, hm],
      fun b hb hr => by rw [i4 b hb hr, hm], fun i hi => by rw [i5 i hi, hm]⟩

/-! ## The invariant after the gate -/

/-- The machine starts with the registers the gate gave, in the registers
the sandbox relies on, and at the address in the code-target register. -/
structure Started (s : State) (r : Start) : Prop where
  rt : greg s Sfi.RT = r.rt.bv
  rs : greg s Sfi.RS = r.rs.bv
  ra : greg s Sfi.RA = r.ra.bv
  rc : greg s Sfi.RC = r.rc.bv
  rb : greg s Sfi.RB = r.rb.bv
  lr : greg s Sfi.LR = r.rt.bv
  pc : s.pc = r.rt.bv

/-- The first entry into the sandbox. If the memory is laid out as the
invariant asks, and the machine starts with the registers `start` gave, the
invariant holds. -/
theorem start_inv {H : Type} {inst : Host H} {mem : H → Memory} {g : Gate H} {L : Sfi.Layout}
    (hl : LayoutRel g.layout L) (hp : Placed L) {prog : Program}
    (hm : MemOk L (mem g.host)) (hc : CodeOk prog L (mem g.host))
    {sp target : U64} {r : Start} (hstart : Gate.start inst g sp target = ok (some r))
    {s : State} (hmem : s.mem = mem g.host) (hs : Started s r) : Inv prog L s := by
  have h := start_spec inst hl hp sp target
  rw [hstart] at h
  simp only [WP.spec_ok] at h
  have hr := h r rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, hmem ▸ hm, hmem ▸ hc⟩
  · rw [hs.rb]; simpa using hr.rb
  · rw [hs.rc]; simpa using hr.rc
  · rw [hs.ra]; simpa using hr.ra
  · rw [hs.rs]; simpa using hr.rs
  · rw [hs.rt]; simpa using hr.rt
  · rw [hs.lr]; simpa using hr.rt
  · rw [hs.pc]; simpa using hr.rt

/-- The machine goes on after an entry into the nucleus: the four registers
that the nucleus keeps are as they were in `s`, and the two code addresses
and the pc are the address `a` the gate gave. -/
structure Resumed (s s' : State) (a : U64) : Prop where
  rs : greg s' Sfi.RS = greg s Sfi.RS
  ra : greg s' Sfi.RA = greg s Sfi.RA
  rc : greg s' Sfi.RC = greg s Sfi.RC
  rb : greg s' Sfi.RB = greg s Sfi.RB
  rt : greg s' Sfi.RT = a.bv
  lr : greg s' Sfi.LR = a.bv
  pc : s'.pc = a.bv

/-- An entry into the nucleus and back. Sandboxed code enters the nucleus
in a state `s` that satisfies the invariant. Untrusted code then calls the
gate as it likes, and asks to go back into the sandbox with `resume`. If
`resume` agrees, and the machine goes on with the gate's memory at the
address `resume` gave, with the registers the nucleus keeps as they were,
the invariant holds again.

With `Resumed` proven of the entry code, this is `HooksKeep`, the
assumption of `rust_run_inv`. -/
theorem resume_inv {H : Type} {inst : Host H} {mem : H → Memory} {L : Sfi.Layout}
    (hok : HostOk inst mem L) {g g' : Gate H} (hl : LayoutRel g.layout L) (hp : Placed L)
    {prog : Program} {s : State} (hi : Inv prog L s) (hmem : s.mem = mem g.host)
    (hcalls : Calls inst g g') {target a : U64}
    (hres : Gate.resume inst g' target = ok (some a))
    {s' : State} (hmem' : s'.mem = mem g'.host) (hs : Resumed s s' a) : Inv prog L s' := by
  obtain ⟨hlay, hc, hperm, -, -⟩ := calls_keep hok hp hl (hmem ▸ hi.code) hcalls
  have h := resume_spec inst (hlay ▸ hl) target
  rw [hres] at h
  simp only [WP.spec_ok] at h
  have hv : Sfi.validPc L a.bv.toNat := by simpa using (h a rfl).2
  refine ⟨hs.rb ▸ hi.rb, hs.rc ▸ hi.rc, hs.ra ▸ hi.ra, hs.rs ▸ hi.rs, hs.rt ▸ hv, hs.lr ▸ hv,
    hs.pc ▸ hv, ?_, hmem' ▸ hc⟩
  rw [hmem']
  exact (hmem ▸ hi.mem).of_outside hp.fits hperm

/-- info: 'CheckerProof.resume_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms resume_inv

/-- info: 'CheckerProof.start_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms start_inv

end CheckerProof
