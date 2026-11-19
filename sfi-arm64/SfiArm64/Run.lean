/-
  Runs of the engine's machine from a state that satisfies the invariant:
  `Arm64.Steps`, and runs in which the nucleus replaces code and the host
  overwrites `x18` between the tenant's steps.
-/
import SfiArm64.Step

open Sfi

namespace SfiArm64

open Arm64 (State Memory Perm Program Step Steps)

/-! ## Without entry into the nucleus -/

/-- No address of the code cache is a hooked entry point of `prog`: the
tenant's code is only what the checker accepted. Accepted code has no `svc`,
so the tenant has no way into the nucleus. -/
def NoHooks (L : Layout) (prog : Program) : Prop :=
  ∀ a : BitVec 64, validPc L a.toNat → prog.externAt? a = none

/-- Safety of one step. -/
theorem step_safe {L : Layout} (hL : Fits L) {prog : Program} (hn : NoHooks L prog)
    {s s' : State} (h : Inv prog L s) (hs : Step prog s s') : Inv prog L s' ∧ Confined L s s' :=
  step_exec_safe hL h (hn s.pc h.pc) hs

/-- Safety of runs. From a state that satisfies the invariant, however many
steps the engine takes: the invariant holds at the end, and memory and
permissions outside the tenant's region, `x18` and `sp` are as they were at
the start. -/
theorem steps_safe {L : Layout} (hL : Fits L) {prog : Program} (hn : NoHooks L prog)
    {s s' : State} (h : Inv prog L s) (hs : Steps prog s s') : Inv prog L s' ∧ Confined L s s' := by
  induction hs with
  | refl s => exact ⟨h, Confined.refl L s⟩
  | step h1 _ ih =>
    obtain ⟨hi, hc⟩ := step_safe hL hn h h1
    obtain ⟨hi', hc'⟩ := ih hi
    exact ⟨hi', hc.trans hc'⟩

/-- Accepted code runs: from a running state that satisfies the invariant,
with an accepted word at the pc that the machine decodes, there is a step,
and it executes an instruction. So the theorems above are not about a
machine that stops at once. -/
theorem step_exists {L : Layout} (hL : Fits L) {prog : Program} (hn : NoHooks L prog)
    {s : State} (h : Inv prog L s) (hrun : s.status = .Running)
    (hw : acceptsWord L s.pc.toNat (s.mem.read32 s.pc) = true)
    (hdec : Arm64.decode (s.mem.read32 s.pc) ≠ none) :
    ∃ j, prog.fetchMem s.mem s.pc = some j ∧ Step prog s (prog.evalInst j s) := by
  rcases fetch_ok hL prog h (hn s.pc h.pc) hw with hnone | ⟨i, j, -, -, hj⟩
  · exfalso
    apply hdec
    have hexec : s.mem.canExec s.pc 4 = true := by
      refine (allPerm_iff s.mem _ s.pc 4).mpr fun k hk => ?_
      rw [h.mem.code _ (inCode_add hL h.pc hk)]; rfl
    have hal : s.pc.toNat % 4 = 0 := h.pc.2.2
    simpa only [Program.fetchMem, hn s.pc h.pc, Option.isSome_none, Bool.false_eq_true,
      ↓reduceIte, hal, ne_eq, not_true_eq_false, hexec, Bool.not_true] using hnone
  · exact ⟨j, hj, Step.exec hrun hj⟩

/-! ## With entry into the nucleus

The engine's hooks stand for the nucleus's entry points: when the pc reaches
a hooked address, the hook's function replaces the state in one step. The
nucleus is trusted, so nothing confines what a hook does. What it has to do
is hand back a state that satisfies the invariant. -/

/-- Every hook keeps the invariant. -/
def HooksKeep (L : Layout) (prog : Program) : Prop :=
  ∀ (s : State) (f : State → State), prog.externAt? s.pc = some f → Inv prog L s → Inv prog L (f s)

/-- One step keeps the invariant, whether it is a step of the tenant or an
entry into the nucleus. Steps of the tenant are confined by
`step_exec_safe`. -/
theorem step_inv {L : Layout} (hL : Fits L) {prog : Program} (hk : HooksKeep L prog)
    {s s' : State} (h : Inv prog L s) (hs : Step prog s s') : Inv prog L s' := by
  cases hx : prog.externAt? s.pc with
  | none => exact (step_exec_safe hL h hx hs).1
  | some f =>
    cases hs with
    | exec h_run h_fetch =>
      simp only [Program.fetchMem, hx, Option.isSome_some, ↓reduceIte] at h_fetch
      cases h_fetch
    | halt_unmapped h_run h_fetch h_ext => exact (status_safe h _).1
    | extern h_run h_ext h_keep h_symtab => exact hk s _ h_ext h
    | extern_fault h_run h_ext h_nkeep => exact (status_safe h _).1

theorem steps_inv {L : Layout} (hL : Fits L) {prog : Program} (hk : HooksKeep L prog)
    {s s' : State} (h : Inv prog L s) (hs : Steps prog s s') : Inv prog L s' := by
  induction hs with
  | refl s => exact h
  | step h1 _ ih => exact ih (step_inv hL hk h h1)

/-! ## With code replacement -/

/-- What happens between two states of a run of the whole system. -/
inductive Move (prog : Program) (L : Layout) : State → State → Prop where
  /-- The tenant runs one instruction. -/
  | step {s s' : State} (h : Step prog s s') : Move prog L s s'
  /-- The nucleus changes the code cache. It may change any bytes of the
  code cache, and afterwards every word of it is one that may be there
  (`CodeOk`). Nothing else changes, and no permission. The new code may come from the untrusted
  translator, and it may arrive between any two steps of the tenant. -/
  | install {s : State} (m : Memory)
      (hcells : ∀ a : BitVec 64, ¬ inCode L a.toNat → m.cells a = s.mem.cells a)
      (hperm : ∀ a : BitVec 64, m.perm a = s.mem.perm a)
      (hacc : CodeOk prog L m) :
      Move prog L s { s with mem := m }
  /-- The nucleus changes the tenant's region: it gives the tenant memory
  there or takes it away, or writes to it. Any byte of the region and its
  permission may change, in any way. Nothing outside the region changes. -/
  | region {s : State} (m : Memory)
      (hcells : ∀ a : BitVec 64, ¬ validAddr L a.toNat → m.cells a = s.mem.cells a) :
      Move prog L s { s with mem := m }
  /-- The host overwrites `x18`, as it may at any time. -/
  | host {s : State} (v : BitVec 64) : Move prog L s { s with regs := s.regs.write 18#5 v }

/-- A run: any number of moves. -/
inductive Run (prog : Program) (L : Layout) : State → State → Prop where
  | refl (s : State) : Run prog L s s
  | move {s1 s2 s3 : State} (h1 : Move prog L s1 s2) (h2 : Run prog L s2 s3) : Run prog L s1 s3

/-- What a run of the whole system leaves alone: every byte outside the
tenant's region and the code cache, with its permission bits; every
permission outside the tenant's region, so also those of the code cache;
and `sp`. -/
structure Frame (L : Layout) (s s' : State) : Prop where
  cells : ∀ a : BitVec 64, ¬ validAddr L a.toNat → ¬ inCode L a.toNat →
    s'.mem.cells a = s.mem.cells a
  perm : ∀ a : BitVec 64, ¬ validAddr L a.toNat → s'.mem.perm a = s.mem.perm a
  sp : s'.sp = s.sp

theorem Frame.refl (L : Layout) (s : State) : Frame L s s :=
  ⟨fun _ _ _ => rfl, fun _ _ => rfl, rfl⟩

theorem Frame.trans {L : Layout} {s1 s2 s3 : State} (h12 : Frame L s1 s2) (h23 : Frame L s2 s3) :
    Frame L s1 s3 :=
  ⟨fun a ha hc => (h23.cells a ha hc).trans (h12.cells a ha hc),
   fun a ha => (h23.perm a ha).trans (h12.perm a ha), h23.sp.trans h12.sp⟩

/-- Without entry points, the condition on them holds. -/
theorem NoHooks.keep {L : Layout} {prog : Program} (hn : NoHooks L prog) : HooksKeep L prog :=
  fun s _ hf h => by rw [hn s.pc h.pc] at hf; cases hf

/-- The host overwriting `x18` keeps the invariant. -/
theorem host_inv {L : Layout} {prog : Program} {s : State} (h : Inv prog L s) (v : BitVec 64) :
    Inv prog L { s with regs := s.regs.write 18#5 v } := by
  have g : ∀ k : Nat, k < 31 → k ≠ 18 →
      greg { s with regs := s.regs.write 18#5 v } k = greg s k := by
    intro k hk hne
    have : ¬ BitVec.ofNat 5 k = 18#5 := fun hc =>
      hne ((ofNat5_inj (d := 18) (by decide) hk).mp hc).symm
    simp only [greg, Arm64.RegFile.write, Arm64.RegFile.read, this, ↓reduceIte]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, h.pc, h.mem, h.code⟩
  · rw [g RB (by decide) (by decide)]; exact h.rb
  · rw [g RC (by decide) (by decide)]; exact h.rc
  · rw [g RA (by decide) (by decide)]; exact h.ra
  · rw [g RS (by decide) (by decide)]; exact h.rs
  · rw [g RT (by decide) (by decide)]; exact h.rt
  · rw [g LR (by decide) (by decide)]; exact h.lr

/-- One move keeps the invariant, also when it is an entry into the
nucleus, as long as every entry keeps it. -/
theorem move_inv {L : Layout} (hL : Fits L) {prog : Program} (hk : HooksKeep L prog)
    {s s' : State} (h : Inv prog L s) (hm : Move prog L s s') : Inv prog L s' := by
  cases hm with
  | step hs => exact step_inv hL hk h hs
  | install m hcells hperm hacc =>
    exact ⟨h.rb, h.rc, h.ra, h.rs, h.rt, h.lr, h.pc, h.mem.of_perm hperm, hacc⟩
  | region m hcells =>
    exact ⟨h.rb, h.rc, h.ra, h.rs, h.rt, h.lr, h.pc,
      h.mem.of_outside hL fun a ha => perm_of_cells (hcells a ha), h.code.of_outside hL hcells⟩
  | host v => exact host_inv h v

/-- A move that is not an entry into the nucleus leaves alone what `Frame`
says. So in a run with entries into the nucleus, whatever changes outside
the tenant's region and the code cache, the nucleus has changed. -/
theorem move_frame {L : Layout} (hL : Fits L) {prog : Program} {s s' : State}
    (h : Inv prog L s) (hm : Move prog L s s') (hx : prog.externAt? s.pc = none) :
    Frame L s s' := by
  cases hm with
  | step hs =>
    obtain ⟨-, hc⟩ := step_exec_safe hL h hx hs
    exact ⟨fun a ha _ => hc.cells a ha, fun a _ => hc.perm a, hc.sp⟩
  | install m hcells hperm hacc => exact ⟨fun a _ hc => hcells a hc, fun a _ => hperm a, rfl⟩
  | region m hcells =>
    exact ⟨fun a ha _ => hcells a ha, fun a ha => perm_of_cells (hcells a ha), rfl⟩
  | host v => exact ⟨fun _ _ _ => rfl, fun _ _ => rfl, rfl⟩

/-- Safety of one move, without entry into the nucleus. -/
theorem move_safe {L : Layout} (hL : Fits L) {prog : Program} (hn : NoHooks L prog)
    {s s' : State} (h : Inv prog L s) (hm : Move prog L s s') : Inv prog L s' ∧ Frame L s s' :=
  ⟨move_inv hL hn.keep h hm, move_frame hL h hm (hn s.pc h.pc)⟩

/-- Safety over runs of the whole system. From a state that satisfies the
invariant, whatever the tenant executes, whatever code the nucleus puts into
the code cache in between as long as it is accepted code, whatever the
nucleus does to the memory of the tenant's region, and whenever the host
overwrites `x18`: the invariant holds at the end, memory outside the
tenant's region and the code cache is as it was, no permission outside the
tenant's region has changed, and `sp` is where it was. -/
theorem run_safe {L : Layout} (hL : Fits L) {prog : Program} (hn : NoHooks L prog)
    {s s' : State} (h : Inv prog L s) (hr : Run prog L s s') : Inv prog L s' ∧ Frame L s s' := by
  induction hr with
  | refl s => exact ⟨h, Frame.refl L s⟩
  | move h1 _ ih =>
    obtain ⟨hi, hf⟩ := move_safe hL hn h h1
    obtain ⟨hi', hf'⟩ := ih hi
    exact ⟨hi', hf.trans hf'⟩

/-- The same with entries into the nucleus, each assumed to keep the
invariant: the invariant holds at the end. What the tenant's own steps
leave alone is in `move_frame`. -/
theorem run_inv {L : Layout} (hL : Fits L) {prog : Program} (hk : HooksKeep L prog)
    {s s' : State} (h : Inv prog L s) (hr : Run prog L s s') : Inv prog L s' := by
  induction hr with
  | refl s => exact h
  | move h1 _ ih => exact ih (move_inv hL hk h h1)

end SfiArm64
