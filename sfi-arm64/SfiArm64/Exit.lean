/-
  The rest of the nucleus's machine code on the Arm64 verification engine:
  the prologue, which saves the host's registers before the start code
  runs, and the way out, which loads them again and returns to the host.

  `enter_run` runs the prologue and the start code: from the call of the
  prologue the machine arrives where sandboxed code starts, with the host's
  registers saved in the 160 bytes above the 16 bytes at `sp`.
  `exit_run` runs the way out: from its first instruction the machine
  arrives at the return address that the prologue saved, with `sp` and the
  saved registers as they were at the call.
  `leave_run` is the path from the handler's return with 0 to the way out.
-/
import SfiArm64.Entry
import SfiArm64.Install

open Sfi

namespace SfiArm64

open Arm64 (State Memory Perm Program Step Steps)

/-! ## Memory: eight bytes -/

theorem add_ofNat_ne8 (a : BitVec 64) {i k : Nat} (hi : i < 8) (hk : k < 8) (h : i ≠ k) :
    a + BitVec.ofNat 64 i ≠ a + BitVec.ofNat 64 k := by
  intro hc
  have h1 : (a.toNat + i % 2 ^ 64) % 2 ^ 64 = (a.toNat + k % 2 ^ 64) % 2 ^ 64 := by
    simpa only [BitVec.toNat_add, BitVec.toNat_ofNat] using congrArg BitVec.toNat hc
  have := a.isLt
  omega

/-- The eight bytes of a value, put together again. -/
theorem bytes_eq8 (w : BitVec 64) :
    w.extractLsb' 56 8 ++ w.extractLsb' 48 8 ++ w.extractLsb' 40 8 ++ w.extractLsb' 32 8 ++
      w.extractLsb' 24 8 ++ w.extractLsb' 16 8 ++ w.extractLsb' 8 8 ++ w.extractLsb' 0 8 = w := by
  have e1 : w.extractLsb' 56 8 ++ w.extractLsb' 48 8 = w.extractLsb' 48 16 :=
    BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (by rfl)
  have e2 : w.extractLsb' 48 16 ++ w.extractLsb' 40 8 = w.extractLsb' 40 24 :=
    BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (by rfl)
  have e3 : w.extractLsb' 40 24 ++ w.extractLsb' 32 8 = w.extractLsb' 32 32 :=
    BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (by rfl)
  have e4 : w.extractLsb' 32 32 ++ w.extractLsb' 24 8 = w.extractLsb' 24 40 :=
    BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (by rfl)
  have e5 : w.extractLsb' 24 40 ++ w.extractLsb' 16 8 = w.extractLsb' 16 48 :=
    BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (by rfl)
  have e6 : w.extractLsb' 16 48 ++ w.extractLsb' 8 8 = w.extractLsb' 8 56 :=
    BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (by rfl)
  have e7 : w.extractLsb' 8 56 ++ w.extractLsb' 0 8 = w.extractLsb' 0 64 :=
    BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (by rfl)
  rw [e1, e2, e3, e4, e5, e6, e7]
  exact BitVec.extractLsb'_eq_self

/-- Reading back the eight bytes that were written. -/
theorem read64_write64 (m : Memory) (a v : BitVec 64) : (m.write64 a v).read64 a = v := by
  have n : ∀ i k, i < 8 → k < 8 → i ≠ k → a + BitVec.ofNat 64 i ≠ a + BitVec.ofNat 64 k :=
    fun i k hi hk h => add_ofNat_ne8 a hi hk h
  have n01 := n 0 1 (by decide) (by decide) (by decide)
  have n02 := n 0 2 (by decide) (by decide) (by decide)
  have n03 := n 0 3 (by decide) (by decide) (by decide)
  have n04 := n 0 4 (by decide) (by decide) (by decide)
  have n05 := n 0 5 (by decide) (by decide) (by decide)
  have n06 := n 0 6 (by decide) (by decide) (by decide)
  have n07 := n 0 7 (by decide) (by decide) (by decide)
  have n12 := n 1 2 (by decide) (by decide) (by decide)
  have n13 := n 1 3 (by decide) (by decide) (by decide)
  have n14 := n 1 4 (by decide) (by decide) (by decide)
  have n15 := n 1 5 (by decide) (by decide) (by decide)
  have n16 := n 1 6 (by decide) (by decide) (by decide)
  have n17 := n 1 7 (by decide) (by decide) (by decide)
  have n23 := n 2 3 (by decide) (by decide) (by decide)
  have n24 := n 2 4 (by decide) (by decide) (by decide)
  have n25 := n 2 5 (by decide) (by decide) (by decide)
  have n26 := n 2 6 (by decide) (by decide) (by decide)
  have n27 := n 2 7 (by decide) (by decide) (by decide)
  have n34 := n 3 4 (by decide) (by decide) (by decide)
  have n35 := n 3 5 (by decide) (by decide) (by decide)
  have n36 := n 3 6 (by decide) (by decide) (by decide)
  have n37 := n 3 7 (by decide) (by decide) (by decide)
  have n45 := n 4 5 (by decide) (by decide) (by decide)
  have n46 := n 4 6 (by decide) (by decide) (by decide)
  have n47 := n 4 7 (by decide) (by decide) (by decide)
  have n56 := n 5 6 (by decide) (by decide) (by decide)
  have n57 := n 5 7 (by decide) (by decide) (by decide)
  have n67 := n 6 7 (by decide) (by decide) (by decide)
  simp only [Memory.read64, Memory.write64, read8_write8, n01, n02, n03, n04, n05, n06, n07, n12,
    n13, n14, n15, n16, n17, n23, n24, n25, n26, n27, n34, n35, n36, n37, n45, n46, n47, n56, n57,
    n67, ↓reduceIte]
  exact bytes_eq8 v

/-- Writing eight bytes changes only those. -/
theorem cells_write64 (m : Memory) (a b v : BitVec 64)
    (h : ∀ i, i < 8 → b ≠ a + BitVec.ofNat 64 i) : (m.write64 a v).cells b = m.cells b :=
  cells_writeSized m .X64 a v b h

theorem perm_write64 (m : Memory) (a b v : BitVec 64) : (m.write64 a v).perm b = m.perm b :=
  perm_writeSized m .X64 a v b

/-! ## Addresses of a block of memory -/

theorem add_ofNat_add (F : BitVec 64) (a b : Nat) :
    F + BitVec.ofNat 64 a + BitVec.ofNat 64 b = F + BitVec.ofNat 64 (a + b) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]

/-- Two offsets into a block that does not wrap around give two addresses. -/
theorem block_ne {F : BitVec 64} {n x y : Nat} (hF : F.toNat + n ≤ 2 ^ 64) (hx : x < n)
    (hy : y < n) (h : x ≠ y) : F + BitVec.ofNat 64 x ≠ F + BitVec.ofNat 64 y := by
  intro hc
  have h1 : (F.toNat + x % 2 ^ 64) % 2 ^ 64 = (F.toNat + y % 2 ^ 64) % 2 ^ 64 := by
    simpa only [BitVec.toNat_add, BitVec.toNat_ofNat] using congrArg BitVec.toNat hc
  omega

/-! ## The stack -/

/-- The `n` bytes at `B` are stack: readable and writable memory at an
address that is a multiple of 16. -/
structure StackAt (B : BitVec 64) (n : Nat) (m : Memory) : Prop where
  aligned : B.toNat % 16 = 0
  fits : B.toNat + n ≤ 2 ^ 64
  rw : ∀ i, i < n → m.perm (B + BitVec.ofNat 64 i) = some Perm.rw
  noLazy : ∀ i, i < n → m.isLazyFree (B + BitVec.ofNat 64 i) = false

/-- The first 16 bytes of a stack are the frame of the entry code. -/
theorem StackAt.frame {B : BitVec 64} {n : Nat} {m : Memory} (h : StackAt B n m) (hn : 16 ≤ n) :
    FrameAt B m :=
  ⟨h.aligned, by have := h.fits; omega, fun i hi => h.rw i (by omega),
    fun i hi => h.noLazy i (by omega)⟩

/-- Eight bytes of the stack can be read. -/
theorem StackAt.canRead {B : BitVec 64} {n : Nat} {m : Memory} (h : StackAt B n m) {x : Nat}
    (hx : x + 8 ≤ n) : m.canRead (B + BitVec.ofNat 64 x) 8 = true := by
  simp only [Memory.canRead, Bool.and_eq_true]
  refine ⟨(allPerm_iff m _ _ 8).mpr fun i hi => ?_, (allNoLazyFree_iff m _ 8).mpr fun i hi => ?_⟩
  · rw [add_ofNat_add, h.rw _ (by omega)]; rfl
  · rw [add_ofNat_add]; exact h.noLazy _ (by omega)

/-- Eight bytes of the stack can be written. -/
theorem StackAt.canWrite {B : BitVec 64} {n : Nat} {m : Memory} (h : StackAt B n m) {x : Nat}
    (hx : x + 8 ≤ n) : m.canWrite (B + BitVec.ofNat 64 x) 8 = true := by
  refine (allPerm_iff m _ _ 8).mpr fun i hi => ?_
  rw [add_ofNat_add, h.rw _ (by omega)]; rfl

/-- A store keeps the stack. -/
theorem StackAt.store {B : BitVec 64} {n : Nat} {m : Memory} (h : StackAt B n m)
    (ea v : BitVec 64) : StackAt B n (m.write64 ea v) :=
  ⟨h.aligned, h.fits, fun i hi => by rw [perm_write64]; exact h.rw i hi,
    fun i hi => isLazyFree_write64 m _ ea v (h.noLazy i hi)⟩

/-- The same bytes and permissions: the same stack. -/
theorem StackAt.congr {B : BitVec 64} {n : Nat} {m m' : Memory} (h : StackAt B n m)
    (hcells : ∀ i, i < n → m'.cells (B + BitVec.ofNat 64 i) = m.cells (B + BitVec.ofNat 64 i)) :
    StackAt B n m' := by
  refine ⟨h.aligned, h.fits, fun i hi => by rw [perm_of_cells (hcells i hi)]; exact h.rw i hi,
    fun i hi => ?_⟩
  have := h.noLazy i hi
  unfold Memory.isLazyFree at *
  rwa [hcells i hi]

/-- `sp` at an address of the stack that is a multiple of 16 is aligned. -/
theorem spAligned_of {s : State} {B : BitVec 64} {x : Nat} (hB : B.toNat % 16 = 0)
    (_hfit : B.toNat + x < 2 ^ 64) (hx : x % 16 = 0) (hs : s.sp = B + BitVec.ofNat 64 x) :
    s.spAligned = true := by
  simp only [State.spAligned, hs, beq_iff_eq]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_and, BitVec.toNat_ofNat, BitVec.toNat_add]
  rw [show (15 % 2 ^ 64 : Nat) = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  omega

/-! ## The instructions -/

set_option maxRecDepth 8192 in
/-- `sub sp, sp, #160` -/
theorem eval_subsp160 (prog : Program) (s : State) :
    prog.evalInst (.addSubImm .W64 .SUB .sp .sp 0x0a0#12 false) s =
      (s.writeReg64 .sp (s.sp - 160#64)).advancePC := by
  simp [Program.evalInst, Arm64.execInstWithSvc, Arm64.execAddSubImm, State.writeReg,
    State.readReg, State.readReg64, evalAddSub_sub]

set_option maxRecDepth 8192 in
/-- `add sp, sp, #16` -/
theorem eval_addsp16 (prog : Program) (s : State) :
    prog.evalInst (.addSubImm .W64 .ADD .sp .sp 0x010#12 false) s =
      (s.writeReg64 .sp (s.sp + 16#64)).advancePC := by
  simp [Program.evalInst, Arm64.execInstWithSvc, Arm64.execAddSubImm, State.writeReg,
    State.readReg, State.readReg64, evalAddSub_add]

set_option maxRecDepth 8192 in
/-- `add sp, sp, #160` -/
theorem eval_addsp160 (prog : Program) (s : State) :
    prog.evalInst (.addSubImm .W64 .ADD .sp .sp 0x0a0#12 false) s =
      (s.writeReg64 .sp (s.sp + 160#64)).advancePC := by
  simp [Program.evalInst, Arm64.execInstWithSvc, Arm64.execAddSubImm, State.writeReg,
    State.readReg, State.readReg64, evalAddSub_add]

set_option maxRecDepth 8192 in
/-- `stp xa, xb, [sp, #off]` to memory that can be written. -/
theorem eval_stp (prog : Program) (s : State) {a b : Nat} (ha : a < 31) (hb : b < 31)
    (off : BitVec 64) (hsp : s.spAligned = true)
    (hw1 : s.mem.canWrite (s.sp + off) 8 = true)
    (hw2 : s.mem.canWrite (s.sp + off + 8#64) 8 = true) :
    prog.evalInst (.stp .W64 (xreg a) (xreg b) (.Offset .sp off)) s =
      (s.setMem ((s.mem.write64 (s.sp + off) (greg s a)).write64 (s.sp + off + 8#64)
        (greg s b))).advancePC := by
  have h1 := readReg64_xreg s ha
  have h2 := readReg64_xreg s hb
  have h3 : s.readReg64 .sp = s.sp := rfl
  simp [Program.evalInst, Arm64.execInstWithSvc, Arm64.execStp, Arm64.checkAddrSPAligned,
    Arm64.checkRegSPAligned, Arm64.AddrMode.baseReg, Arm64.evalAddrMode, Arm64.MemWidth.bytes,
    Memory.writeSized, hsp, hw1, hw2, h1, h2, h3]

set_option maxRecDepth 8192 in
/-- `ldp xa, xb, [sp, #off]` from memory that can be read. -/
theorem eval_ldp (prog : Program) (s : State) (a b : Nat) (off : BitVec 64)
    (hsp : s.spAligned = true) (hr1 : s.mem.canRead (s.sp + off) 8 = true)
    (hr2 : s.mem.canRead (s.sp + off + 8#64) 8 = true) :
    prog.evalInst (.ldp .W64 false (xreg a) (xreg b) (.Offset .sp off)) s =
      ((s.writeReg64 (xreg a) (s.mem.read64 (s.sp + off))).writeReg64 (xreg b)
        (s.mem.read64 (s.sp + off + 8#64))).advancePC := by
  have h3 : s.readReg64 .sp = s.sp := rfl
  simp [Program.evalInst, Arm64.execInstWithSvc, Arm64.execLdp, Arm64.checkAddrSPAligned,
    Arm64.checkRegSPAligned, Arm64.AddrMode.baseReg, Arm64.evalAddrMode, Arm64.MemWidth.bytes,
    Memory.readSized, State.writeReg, hsp, hr1, hr2, h3]

set_option maxRecDepth 8192 in
/-- `stp da, db, [sp, #off]` to memory that can be written. -/
theorem eval_stpD (prog : Program) (s : State) (a b : BitVec 5) (off : BitVec 64)
    (hsp : s.spAligned = true) (hw1 : s.mem.canWrite (s.sp + off) 8 = true)
    (hw2 : s.mem.canWrite (s.sp + off + 8#64) 8 = true) :
    prog.evalInst (.stpSimd .D64 a b (.Offset .sp off)) s =
      (s.setMem ((s.mem.write64 (s.sp + off) ((s.readVReg128 a).truncate 64)).write64
        (s.sp + off + 8#64) ((s.readVReg128 b).truncate 64))).advancePC := by
  have h3 : s.readReg64 .sp = s.sp := rfl
  simp [Program.evalInst, Arm64.execInstWithSvc, Arm64.checkAddrSPAligned,
    Arm64.checkRegSPAligned, Arm64.AddrMode.baseReg, Arm64.evalAddrMode,
    Memory.writeSimdSized, hsp, hw1, hw2, h3]

set_option maxRecDepth 8192 in
/-- `ldp da, db, [sp, #off]` from memory that can be read. -/
theorem eval_ldpD (prog : Program) (s : State) (a b : BitVec 5) (off : BitVec 64)
    (hsp : s.spAligned = true) (hr1 : s.mem.canRead (s.sp + off) 8 = true)
    (hr2 : s.mem.canRead (s.sp + off + 8#64) 8 = true) :
    prog.evalInst (.ldpSimd .D64 a b (.Offset .sp off)) s =
      ((s.writeVReg128 a ((s.mem.read64 (s.sp + off)).zeroExtend 128)).writeVReg128 b
        ((s.mem.read64 (s.sp + off + 8#64)).zeroExtend 128)).advancePC := by
  have h3 : s.readReg64 .sp = s.sp := rfl
  simp [Program.evalInst, Arm64.execInstWithSvc, Arm64.checkAddrSPAligned,
    Arm64.checkRegSPAligned, Arm64.AddrMode.baseReg, Arm64.evalAddrMode,
    Memory.readSimdSized, hsp, hr1, hr2, h3]

set_option maxRecDepth 8192 in
/-- `ret` -/
theorem eval_ret (prog : Program) (s : State) :
    prog.evalInst (.ret (xreg 30)) s = s.setPC (s.readReg64 (xreg 30)) := rfl

/-! ## Running a piece of code -/

/-- The machine runs at instruction `k` of the code `ws` at `A`. -/
structure At (prog : Program) (ws : List (BitVec 32)) (A : BitVec 64) (k : Nat) (s : State) :
    Prop where
  run : s.status = .Running
  pc : s.pc = A + BitVec.ofNat 64 (4 * k)
  code : Code prog ws A s.mem

/-- The engine executes instruction `k`. -/
theorem At.step {prog : Program} {ws : List (BitVec 32)} {A : BitVec 64} {k : Nat} {s : State}
    (h : At prog ws A k s) (hk : k < ws.length) {i : Arm64.Instr}
    (hd : Arm64.decode ws[k] = some i) : Step prog s (prog.evalInst i s) :=
  Step.exec h.run (by rw [h.pc, h.code.fetch hk, hd])

/-- The pc is in the code. -/
theorem At.within {prog : Program} {ws : List (BitVec 32)} {A : BitVec 64} {k : Nat} {s : State}
    (h : At prog ws A k s) (hk : k < ws.length) : Within A (4 * ws.length) s.pc :=
  ⟨4 * k, by omega, h.pc⟩

/-- Stores into the stack leave code alone: no byte is both. -/
theorem Code.congr_stack {prog : Program} {ws : List (BitVec 32)} {A F : BitVec 64} {n : Nat}
    {m m' : Memory} (h : Code prog ws A m) (hstack : StackAt F n m)
    (hrest : ∀ a, (∀ i, i < n → a ≠ F + BitVec.ofNat 64 i) → m'.cells a = m.cells a) :
    Code prog ws A m' := by
  refine h.congr fun i hi => hrest _ fun k hk heq => ?_
  have hx := h.exec i hi
  rw [heq, hstack.rw k hk] at hx
  exact absurd hx (by decide)

/-! ## The save area -/

/-- What the prologue saves, by slot: `x19` to `x30`, then the low halves of
`v8` to `v15`. -/
def saved (s : State) (i : Nat) : BitVec 64 :=
  if i < 12 then greg s (19 + i) else (s.readVReg128 (BitVec.ofNat 5 (i - 4))).truncate 64

/-- The 20 slots above the 16 bytes at `F` hold `vals`. -/
def SavedAt (F : BitVec 64) (vals : Nat → BitVec 64) (m : Memory) : Prop :=
  ∀ i, i < 20 → m.read64 (F + BitVec.ofNat 64 (16 + 8 * i)) = vals i

theorem slot_read_other {F : BitVec 64} (hfit : F.toNat + 176 ≤ 2 ^ 64) (m : Memory) {x y : Nat}
    (v : BitVec 64) (hx : x + 8 ≤ 176) (hy : y + 8 ≤ 176) (h : x + 8 ≤ y ∨ y + 8 ≤ x) :
    (m.write64 (F + BitVec.ofNat 64 x) v).read64 (F + BitVec.ofNat 64 y) =
      m.read64 (F + BitVec.ofNat 64 y) := by
  refine read64_congr fun i hi => cells_write64 _ _ _ _ fun k hk => ?_
  rw [add_ofNat_add, add_ofNat_add]
  exact block_ne hfit (by omega) (by omega) (by omega)

theorem outside_write {F : BitVec 64} (m : Memory) {x : Nat} (v : BitVec 64) (hx : x + 8 ≤ 176)
    {a : BitVec 64} (ha : ∀ i, i < 176 → a ≠ F + BitVec.ofNat 64 i) :
    (m.write64 (F + BitVec.ofNat 64 x) v).cells a = m.cells a :=
  cells_write64 _ _ _ _ fun k hk => by rw [add_ofNat_add]; exact ha _ (by omega)

/-- Two stores into the slots `2 * j` and `2 * j + 1`: the slots before
them keep their values, and these two hold what was stored. -/
theorem slots_step {F : BitVec 64} (hfit : F.toNat + 176 ≤ 2 ^ 64) {m : Memory}
    {vals : Nat → BitVec 64} {j : Nat} (hj : j < 10)
    (hs : ∀ i, i < 2 * j → m.read64 (F + BitVec.ofNat 64 (16 + 8 * i)) = vals i)
    {v1 v2 : BitVec 64} (h1 : v1 = vals (2 * j)) (h2 : v2 = vals (2 * j + 1)) :
    ∀ i, i < 2 * (j + 1) →
      ((m.write64 (F + BitVec.ofNat 64 (16 + 16 * j)) v1).write64
        (F + BitVec.ofNat 64 (16 + 16 * j + 8)) v2).read64 (F + BitVec.ofNat 64 (16 + 8 * i)) =
        vals i := by
  intro i hi
  by_cases c1 : i < 2 * j
  · rw [slot_read_other hfit _ _ (by omega) (by omega) (by omega),
      slot_read_other hfit _ _ (by omega) (by omega) (by omega), hs i c1]
  · by_cases c2 : i = 2 * j
    · subst c2
      rw [slot_read_other hfit _ _ (by omega) (by omega) (by omega),
        show 16 + 8 * (2 * j) = 16 + 16 * j by omega, read64_write64, h1]
    · have c3 : i = 2 * j + 1 := by omega
      subst c3
      rw [show 16 + 8 * (2 * j + 1) = 16 + 16 * j + 8 by omega, read64_write64, h2]

/-! ## The prologue -/

theorem decode_p0 :
    Arm64.decode prologueCode[0] = some (.addSubImm .W64 .SUB .sp .sp 0x0a0#12 false) := by decide

theorem decode_px : ∀ j (hj : j < 6),
    Arm64.decode (prologueCode[j + 1]'(by have : prologueCode.length = 11 := rfl; omega)) =
      some (.stp .W64 (xreg (19 + 2 * j)) (xreg (20 + 2 * j))
        (.Offset .sp (BitVec.ofNat 64 (16 * j))))
  | 0, _ => by decide +revert
  | 1, _ => by decide +revert
  | 2, _ => by decide +revert
  | 3, _ => by decide +revert
  | 4, _ => by decide +revert
  | 5, _ => by decide +revert
  | n + 6, h => absurd h (by omega)

theorem decode_pd : ∀ j (h6 : 6 ≤ j) (hj : j < 10),
    Arm64.decode (prologueCode[j + 1]'(by have : prologueCode.length = 11 := rfl; omega)) =
      some (.stpSimd .D64 (BitVec.ofNat 5 (2 * j - 4)) (BitVec.ofNat 5 (2 * j - 3))
        (.Offset .sp (BitVec.ofNat 64 (16 * j))))
  | 6, _, _ => by decide +revert
  | 7, _, _ => by decide +revert
  | 8, _, _ => by decide +revert
  | 9, _, _ => by decide +revert
  | 0, h, _ | 1, h, _ | 2, h, _ | 3, h, _ | 4, h, _ | 5, h, _ => absurd h (by omega)
  | n + 10, _, h => absurd h (by omega)

/-- The machine after `sub sp` and `j` of the prologue's stores of a pair.
`s0` is the state at the call. -/
structure PInv (prog : Program) (A F : BitVec 64) (s0 : State) (j : Nat) (t : State) : Prop where
  here : At prog prologueCode A (j + 1) t
  sp : t.sp = F + 16#64
  regs : t.regs = s0.regs
  vregs : t.vregs = s0.vregs
  stack : StackAt F 176 t.mem
  slots : ∀ i, i < 2 * j → t.mem.read64 (F + BitVec.ofNat 64 (16 + 8 * i)) = saved s0 i
  rest : ∀ a, (∀ i, i < 176 → a ≠ F + BitVec.ofNat 64 i) → t.mem.cells a = s0.mem.cells a

/-- What a store of a pair into the slots `2 * j` and `2 * j + 1` does to
the invariant. -/
theorem PInv.store {prog : Program} {A F : BitVec 64} {s0 t : State} {j : Nat}
    (h : PInv prog A F s0 j t) (hj : j < 10) {v1 v2 : BitVec 64} (h1 : v1 = saved s0 (2 * j))
    (h2 : v2 = saved s0 (2 * j + 1)) :
    PInv prog A F s0 (j + 1)
      (t.setMem ((t.mem.write64 (F + BitVec.ofNat 64 (16 + 16 * j)) v1).write64
        (F + BitVec.ofNat 64 (16 + 16 * j + 8)) v2)).advancePC := by
  have hrest : ∀ a, (∀ i, i < 176 → a ≠ F + BitVec.ofNat 64 i) →
      ((t.mem.write64 (F + BitVec.ofNat 64 (16 + 16 * j)) v1).write64
        (F + BitVec.ofNat 64 (16 + 16 * j + 8)) v2).cells a = t.mem.cells a := fun a ha => by
    rw [outside_write _ _ (by omega) ha, outside_write _ _ (by omega) ha]
  refine ⟨⟨h.here.run, ?_, h.here.code.congr_stack h.stack hrest⟩, h.sp, h.regs, h.vregs,
    (h.stack.store _ _).store _ _, slots_step h.stack.fits hj h.slots h1 h2,
    fun a ha => (hrest a ha).trans (h.rest a ha)⟩
  show t.pc + 4#64 = _
  rw [h.here.pc, pc_next4]

theorem PInv.addr {prog : Program} {A F : BitVec 64} {s0 t : State} {j : Nat}
    (h : PInv prog A F s0 j t) :
    t.sp + BitVec.ofNat 64 (16 * j) = F + BitVec.ofNat 64 (16 + 16 * j) ∧
      F + BitVec.ofNat 64 (16 + 16 * j) + 8#64 = F + BitVec.ofNat 64 (16 + 16 * j + 8) := by
  rw [h.sp]
  exact ⟨add_ofNat_add F 16 (16 * j), add_ofNat_add F _ 8⟩

theorem PInv.aligned {prog : Program} {A F : BitVec 64} {s0 t : State} {j : Nat}
    (h : PInv prog A F s0 j t) : t.spAligned = true :=
  spAligned_of (x := 16) h.stack.aligned (by have := h.stack.fits; omega) (by decide) h.sp

/-- A store of two of `x19` to `x30`. -/
theorem PInv.stepX {prog : Program} {A F : BitVec 64} {s0 t : State} {j : Nat}
    (h : PInv prog A F s0 j t) (hj : j < 6) :
    ∃ t', Step prog t t' ∧ PInv prog A F s0 (j + 1) t' := by
  obtain ⟨e1, e2⟩ := h.addr
  have hw1 : t.mem.canWrite (t.sp + BitVec.ofNat 64 (16 * j)) 8 = true := by
    rw [e1]; exact h.stack.canWrite (by omega)
  have hw2 : t.mem.canWrite (t.sp + BitVec.ofNat 64 (16 * j) + 8#64) 8 = true := by
    rw [e1, e2]; exact h.stack.canWrite (by omega)
  have st := h.here.step (by have : prologueCode.length = 11 := rfl; omega) (decode_px j hj)
  rw [eval_stp prog t (by omega) (by omega) _ h.aligned hw1 hw2, e1, e2] at st
  refine ⟨_, st, h.store (by omega) ?_ ?_⟩
  · simp only [saved, show 2 * j < 12 by omega, ↓reduceIte, greg, h.regs]
  · simp only [saved, show 2 * j + 1 < 12 by omega, ↓reduceIte, greg, h.regs,
      show 19 + (2 * j + 1) = 20 + 2 * j by omega]

/-- A store of two of `d8` to `d15`. -/
theorem PInv.stepD {prog : Program} {A F : BitVec 64} {s0 t : State} {j : Nat}
    (h : PInv prog A F s0 j t) (h6 : 6 ≤ j) (hj : j < 10) :
    ∃ t', Step prog t t' ∧ PInv prog A F s0 (j + 1) t' := by
  obtain ⟨e1, e2⟩ := h.addr
  have hw1 : t.mem.canWrite (t.sp + BitVec.ofNat 64 (16 * j)) 8 = true := by
    rw [e1]; exact h.stack.canWrite (by omega)
  have hw2 : t.mem.canWrite (t.sp + BitVec.ofNat 64 (16 * j) + 8#64) 8 = true := by
    rw [e1, e2]; exact h.stack.canWrite (by omega)
  have st := h.here.step (by have : prologueCode.length = 11 := rfl; omega) (decode_pd j h6 hj)
  rw [eval_stpD prog t _ _ _ h.aligned hw1 hw2, e1, e2] at st
  refine ⟨_, st, h.store hj ?_ ?_⟩
  · simp only [saved, show ¬ 2 * j < 12 by omega, ↓reduceIte, State.readVReg128, h.vregs]
  · simp only [saved, show ¬ 2 * j + 1 < 12 by omega, ↓reduceIte, State.readVReg128, h.vregs,
      show 2 * j + 1 - 4 = 2 * j - 3 by omega]

/-- The stores of the prologue, one after the other. -/
theorem prologue_pairs {prog : Program} {A F : BitVec 64} {s0 t1 : State}
    (h : PInv prog A F s0 0 t1) : ∀ j, j ≤ 10 →
      ∃ t, StepsAt prog (Within A 44) t1 t ∧ PInv prog A F s0 j t
  | 0, _ => ⟨t1, .refl _, h⟩
  | j + 1, hj => by
    obtain ⟨t, hst, hinv⟩ := prologue_pairs h j (by omega)
    obtain ⟨t', hstep, hinv'⟩ : ∃ t', Step prog t t' ∧ PInv prog A F s0 (j + 1) t' := by
      by_cases hx : j < 6
      · exact hinv.stepX hx
      · exact hinv.stepD (by omega) (by omega)
    exact ⟨t', hst.trans (.one (hinv.here.within
      (by have : prologueCode.length = 11 := rfl; omega)) hstep), hinv'⟩

/-- The prologue. From its first instruction, with 176 bytes of stack below
`sp`, the machine arrives at the instruction behind it. `sp` is 160 bytes
lower, and the 160 bytes hold `x19` to `x30` and the low halves of `v8` to
`v15` as they were. No register has changed, and no memory outside the 176
bytes. -/
theorem prologue_run {prog : Program} {A F : BitVec 64} {s : State} (hrun : s.status = .Running)
    (hpc : s.pc = A) (hcode : Code prog prologueCode A s.mem) (hsp : s.sp = F + 176#64)
    (hstack : StackAt F 176 s.mem) :
    ∃ t, StepsAt prog (Within A 44) s t ∧ t.status = .Running ∧ t.pc = A + 44#64 ∧
      t.sp = F + 16#64 ∧ t.regs = s.regs ∧ t.vregs = s.vregs ∧ StackAt F 176 t.mem ∧
      SavedAt F (saved s) t.mem ∧
      (∀ a, (∀ i, i < 176 → a ≠ F + BitVec.ofNat 64 i) → t.mem.cells a = s.mem.cells a) := by
  have a0 : At prog prologueCode A 0 s := ⟨hrun, by rw [hpc]; simp, hcode⟩
  have st0 := a0.step (by decide) decode_p0
  rw [eval_subsp160] at st0
  have p0 : PInv prog A F s 0 (s.writeReg64 .sp (s.sp - 160#64)).advancePC := by
    refine ⟨⟨hrun, ?_, hcode⟩, ?_, rfl, rfl, hstack, fun i hi => absurd hi (by omega),
      fun _ _ => rfl⟩
    · show s.pc + 4#64 = _
      rw [hpc]
    · show s.sp - 160#64 = _
      rw [hsp]
      bv_omega
  obtain ⟨t, hst, hinv⟩ := prologue_pairs p0 10 (by omega)
  refine ⟨t, .step (a0.within (by decide)) st0 hst, hinv.here.run, ?_, hinv.sp, hinv.regs,
    hinv.vregs, hinv.stack, hinv.slots, hinv.rest⟩
  rw [hinv.here.pc]

/-! ## The way out -/

theorem decode_x0 :
    Arm64.decode exitCode[0] = some (.addSubImm .W64 .ADD .sp .sp 0x010#12 false) := by decide

theorem decode_xx : ∀ j (hj : j < 6),
    Arm64.decode (exitCode[j + 1]'(by have : exitCode.length = 13 := rfl; omega)) =
      some (.ldp .W64 false (xreg (19 + 2 * j)) (xreg (20 + 2 * j))
        (.Offset .sp (BitVec.ofNat 64 (16 * j))))
  | 0, _ => by decide +revert
  | 1, _ => by decide +revert
  | 2, _ => by decide +revert
  | 3, _ => by decide +revert
  | 4, _ => by decide +revert
  | 5, _ => by decide +revert
  | n + 6, h => absurd h (by omega)

theorem decode_xd : ∀ j (h6 : 6 ≤ j) (hj : j < 10),
    Arm64.decode (exitCode[j + 1]'(by have : exitCode.length = 13 := rfl; omega)) =
      some (.ldpSimd .D64 (BitVec.ofNat 5 (2 * j - 4)) (BitVec.ofNat 5 (2 * j - 3))
        (.Offset .sp (BitVec.ofNat 64 (16 * j))))
  | 6, _, _ => by decide +revert
  | 7, _, _ => by decide +revert
  | 8, _, _ => by decide +revert
  | 9, _, _ => by decide +revert
  | 0, h, _ | 1, h, _ | 2, h, _ | 3, h, _ | 4, h, _ | 5, h, _ => absurd h (by omega)
  | n + 10, _, h => absurd h (by omega)

theorem decode_x11 :
    Arm64.decode exitCode[11] = some (.addSubImm .W64 .ADD .sp .sp 0x0a0#12 false) := by decide

theorem decode_x12 : Arm64.decode exitCode[12] = some (.ret (xreg 30)) := by decide

theorem ite_cond_eq {α : Type} {p q : Prop} [Decidable p] [Decidable q] (h : p ↔ q) (a b : α) :
    (if p then a else b) = if q then a else b := by
  by_cases hp : p
  · simp [hp, h.mp hp]
  · simp [hp, mt h.mpr hp]

theorem readVReg128_write (s : State) (a x : BitVec 5) (v : BitVec 128) :
    (s.writeVReg128 a v).readVReg128 x = if x = a then v else s.readVReg128 x := rfl

/-- The machine after `add sp` and `j` of the loads of a pair. `e` is the
state at the first instruction of the way out. -/
structure XInv (prog : Program) (X F : BitVec 64) (e : State) (j : Nat) (t : State) : Prop where
  here : At prog exitCode X (j + 1) t
  sp : t.sp = F + 16#64
  mem : t.mem = e.mem
  regs : ∀ k : Nat, k < 31 → greg t k =
    if 19 ≤ k ∧ k < 19 + 2 * j then e.mem.read64 (F + BitVec.ofNat 64 (16 + 8 * (k - 19)))
    else greg e k
  vregs : ∀ i, 12 ≤ i → i < 2 * j → t.readVReg128 (BitVec.ofNat 5 (i - 4)) =
    (e.mem.read64 (F + BitVec.ofNat 64 (16 + 8 * i))).zeroExtend 128

theorem XInv.addr {prog : Program} {X F : BitVec 64} {e t : State} {j : Nat}
    (h : XInv prog X F e j t) :
    t.sp + BitVec.ofNat 64 (16 * j) = F + BitVec.ofNat 64 (16 + 16 * j) ∧
      F + BitVec.ofNat 64 (16 + 16 * j) + 8#64 = F + BitVec.ofNat 64 (16 + 16 * j + 8) := by
  rw [h.sp]
  exact ⟨add_ofNat_add F 16 (16 * j), add_ofNat_add F _ 8⟩

/-- A load of two of `x19` to `x30`. -/
theorem XInv.stepX {prog : Program} {X F : BitVec 64} {e t : State} {j : Nat}
    (h : XInv prog X F e j t) (hstack : StackAt F 176 e.mem) (hj : j < 6) :
    ∃ t', Step prog t t' ∧ XInv prog X F e (j + 1) t' := by
  obtain ⟨e1, e2⟩ := h.addr
  have hal : t.spAligned = true :=
    spAligned_of (x := 16) hstack.aligned (by have := hstack.fits; omega) (by decide) h.sp
  have hr1 : t.mem.canRead (t.sp + BitVec.ofNat 64 (16 * j)) 8 = true := by
    rw [e1, h.mem]; exact hstack.canRead (by omega)
  have hr2 : t.mem.canRead (t.sp + BitVec.ofNat 64 (16 * j) + 8#64) 8 = true := by
    rw [e1, e2, h.mem]; exact hstack.canRead (by omega)
  have st := h.here.step (by have : exitCode.length = 13 := rfl; omega) (decode_xx j hj)
  rw [eval_ldp prog t _ _ _ hal hr1 hr2, e1, e2, h.mem] at st
  refine ⟨_, st, ⟨h.here.run, ?_, h.here.code⟩, ?_, h.mem, fun k hk => ?_, fun i h12 hi => ?_⟩
  · show t.pc + 4#64 = _
    rw [h.here.pc, pc_next4]
  · exact (sp_writeReg64 _ _ (by show 20 + 2 * j ≠ 31; omega)).trans
      ((sp_writeReg64 _ _ (by show 19 + 2 * j ≠ 31; omega)).trans h.sp)
  · show greg ((t.writeReg64 (xreg (19 + 2 * j)) _).writeReg64 (xreg (20 + 2 * j)) _) k = _
    rw [greg_writeReg64 _ _ k _ hk, greg_writeReg64 _ _ k _ hk, h.regs k hk]
    by_cases c2 : 20 + 2 * j = k
    · subst c2
      simp only [↓reduceIte, show (19 ≤ 20 + 2 * j ∧ 20 + 2 * j < 19 + 2 * (j + 1)) by omega,
        and_self, show 16 + 8 * (20 + 2 * j - 19) = 16 + 16 * j + 8 by omega]
    · by_cases c1 : 19 + 2 * j = k
      · subst c1
        simp only [c2, ↓reduceIte, show (19 ≤ 19 + 2 * j ∧ 19 + 2 * j < 19 + 2 * (j + 1)) by omega,
          and_self, show 16 + 8 * (19 + 2 * j - 19) = 16 + 16 * j by omega]
      · simp only [c1, c2, ↓reduceIte]
        exact ite_cond_eq ⟨fun ⟨a, b⟩ => ⟨a, by omega⟩, fun ⟨a, b⟩ => ⟨a, by omega⟩⟩ _ _
  · omega

/-- A load of two of `d8` to `d15`. -/
theorem XInv.stepD {prog : Program} {X F : BitVec 64} {e t : State} {j : Nat}
    (h : XInv prog X F e j t) (hstack : StackAt F 176 e.mem) (h6 : 6 ≤ j) (hj : j < 10) :
    ∃ t', Step prog t t' ∧ XInv prog X F e (j + 1) t' := by
  obtain ⟨e1, e2⟩ := h.addr
  have hal : t.spAligned = true :=
    spAligned_of (x := 16) hstack.aligned (by have := hstack.fits; omega) (by decide) h.sp
  have hr1 : t.mem.canRead (t.sp + BitVec.ofNat 64 (16 * j)) 8 = true := by
    rw [e1, h.mem]; exact hstack.canRead (by omega)
  have hr2 : t.mem.canRead (t.sp + BitVec.ofNat 64 (16 * j) + 8#64) 8 = true := by
    rw [e1, e2, h.mem]; exact hstack.canRead (by omega)
  have st := h.here.step (by have : exitCode.length = 13 := rfl; omega) (decode_xd j h6 hj)
  rw [eval_ldpD prog t _ _ _ hal hr1 hr2, e1, e2, h.mem] at st
  refine ⟨_, st, ⟨h.here.run, ?_, h.here.code⟩, h.sp, h.mem, fun k hk => ?_, fun i h12 hi => ?_⟩
  · show t.pc + 4#64 = _
    rw [h.here.pc, pc_next4]
  · show greg t k = _
    rw [h.regs k hk]
    exact ite_cond_eq ⟨fun ⟨a, b⟩ => ⟨a, by omega⟩, fun ⟨a, b⟩ => ⟨a, by omega⟩⟩ _ _
  · show ((t.writeVReg128 _ _).writeVReg128 _ _).readVReg128 _ = _
    rw [readVReg128_write, readVReg128_write]
    by_cases c2 : i = 2 * j + 1
    · subst c2
      simp only [show 2 * j + 1 - 4 = 2 * j - 3 by omega, ↓reduceIte,
        show 16 + 8 * (2 * j + 1) = 16 + 16 * j + 8 by omega]
    · have n2 : BitVec.ofNat 5 (i - 4) ≠ BitVec.ofNat 5 (2 * j - 3) := fun hc =>
        absurd ((ofNat5_inj (by omega) (by omega)).mp hc) (by omega)
      by_cases c1 : i = 2 * j
      · subst c1
        simp only [n2, ↓reduceIte, show 16 + 8 * (2 * j) = 16 + 16 * j by omega]
      · have n1 : BitVec.ofNat 5 (i - 4) ≠ BitVec.ofNat 5 (2 * j - 4) := fun hc =>
          absurd ((ofNat5_inj (by omega) (by omega)).mp hc) (by omega)
        simp only [n1, n2, ↓reduceIte]
        exact h.vregs i h12 (by omega)

/-- The loads of the way out, one after the other. -/
theorem exit_pairs {prog : Program} {X F : BitVec 64} {e t1 : State}
    (h : XInv prog X F e 0 t1) (hstack : StackAt F 176 e.mem) : ∀ j, j ≤ 10 →
      ∃ t, StepsAt prog (Within X 52) t1 t ∧ XInv prog X F e j t
  | 0, _ => ⟨t1, .refl _, h⟩
  | j + 1, hj => by
    obtain ⟨t, hst, hinv⟩ := exit_pairs h hstack j (by omega)
    obtain ⟨t', hstep, hinv'⟩ : ∃ t', Step prog t t' ∧ XInv prog X F e (j + 1) t' := by
      by_cases hx : j < 6
      · exact hinv.stepX hstack hx
      · exact hinv.stepD hstack (by omega) (by omega)
    exact ⟨t', hst.trans (.one (hinv.here.within
      (by have : exitCode.length = 13 := rfl; omega)) hstep), hinv'⟩

/-- The way out. From its first instruction, with `sp` at the 16 bytes
below the save area, the machine arrives at the address in the slot of
`x30`. `sp` is 176 bytes higher, `x19` to `x30` and `v8` to `v15` hold what
the save area holds, and the registers below `x19` and memory are as they
were. -/
theorem exit_run {prog : Program} {X F : BitVec 64} {e : State} (hrun : e.status = .Running)
    (hpc : e.pc = X) (hcode : Code prog exitCode X e.mem) (hsp : e.sp = F)
    (hstack : StackAt F 176 e.mem) :
    ∃ d, StepsAt prog (Within X 52) e d ∧ d.status = .Running ∧
      d.pc = e.mem.read64 (F + BitVec.ofNat 64 104) ∧ d.sp = F + 176#64 ∧ d.mem = e.mem ∧
      (∀ k : Nat, 19 ≤ k → k < 31 →
        greg d k = e.mem.read64 (F + BitVec.ofNat 64 (16 + 8 * (k - 19)))) ∧
      (∀ k : Nat, k < 19 → greg d k = greg e k) ∧
      (∀ i, i < 8 → d.readVReg128 (BitVec.ofNat 5 (8 + i)) =
        (e.mem.read64 (F + BitVec.ofNat 64 (112 + 8 * i))).zeroExtend 128) := by
  have a0 : At prog exitCode X 0 e := ⟨hrun, by rw [hpc]; simp, hcode⟩
  have st0 := a0.step (by decide) decode_x0
  rw [eval_addsp16] at st0
  have x0 : XInv prog X F e 0 (e.writeReg64 .sp (e.sp + 16#64)).advancePC := by
    refine ⟨⟨hrun, ?_, hcode⟩, ?_, rfl, fun k hk => ?_, fun i h12 hi => absurd hi (by omega)⟩
    · show e.pc + 4#64 = _
      rw [hpc]
    · show e.sp + 16#64 = _
      rw [hsp]
    · have hc : ¬ (19 ≤ k ∧ k < 19 + 2 * 0) := fun ⟨a, b⟩ => by omega
      simp only [hc, ↓reduceIte]
      rfl
  obtain ⟨t, hst, hinv⟩ := exit_pairs x0 hstack 10 (by omega)
  -- add sp, sp, #160
  have st11 := hinv.here.step (by decide) decode_x11
  rw [eval_addsp160] at st11
  obtain ⟨u, hu⟩ : ∃ x, x = (t.writeReg64 .sp (t.sp + 160#64)).advancePC := ⟨_, rfl⟩
  rw [← hu] at st11
  have a12 : At prog exitCode X 12 u := by
    subst hu
    exact ⟨hinv.here.run, by show t.pc + 4#64 = _; rw [hinv.here.pc, pc_next4], hinv.here.code⟩
  have gu : ∀ k, greg u k = greg t k := fun k => by rw [hu]; rfl
  have vu : ∀ x, u.readVReg128 x = t.readVReg128 x := fun x => by rw [hu]; rfl
  -- ret
  have st12 := a12.step (by decide) decode_x12
  rw [eval_ret] at st12
  refine ⟨_, .step (a0.within (by decide)) st0 (hst.trans (.step (hinv.here.within (by decide))
    st11 (.one (a12.within (by decide)) st12))), a12.run, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · show u.readReg64 (xreg 30) = _
    rw [readReg64_xreg u (by decide), gu, hinv.regs 30 (by decide)]
    simp only [show (19 ≤ 30 ∧ 30 < 19 + 2 * 10) by decide]
    rfl
  · show u.sp = _
    rw [hu]
    show t.sp + 160#64 = _
    rw [hinv.sp]
    bv_omega
  · show u.mem = _
    rw [hu]
    exact hinv.mem
  · intro k h19 hk
    show greg u k = _
    rw [gu, hinv.regs k hk]
    have hc : 19 ≤ k ∧ k < 19 + 2 * 10 := ⟨h19, by omega⟩
    simp only [hc, and_self, ↓reduceIte]
  · intro k hk
    show greg u k = _
    rw [gu, hinv.regs k (by omega)]
    have hc : ¬ (19 ≤ k ∧ k < 19 + 2 * 10) := fun ⟨a, b⟩ => by omega
    simp only [hc, ↓reduceIte]
  · intro i hi
    show u.readVReg128 _ = _
    rw [vu]
    have := hinv.vregs (12 + i) (by omega) (by omega)
    rwa [show 12 + i - 4 = 8 + i by omega, show 16 + 8 * (12 + i) = 112 + 8 * i by omega] at this

/-! ## From the handler's return to the way out -/

/-- The handler returned 0 in `x0`: the entry code restores the flags and
branches to the way out. `sp` and memory are as they were. -/
theorem leave_run {prog : Program} {E Hd F : BitVec 64} {r : State}
    (h : Mid prog E Hd F 4 r) (h0 : greg r 0 = 0#64) :
    ∃ e, StepsAt prog (Within E 40) r e ∧ e.status = .Running ∧ e.pc = E + 40#64 ∧ e.sp = F ∧
      e.mem = r.mem := by
  -- ldr x17, [sp]
  have hr0 : r.mem.canRead (r.sp + 0#64) 8 = true := by rw [h.sp]; exact h.frame.canRead
  have st0 := h.step (by decide) decode_e4
  rw [eval_ldr, execLdr_sp r _ _ (h.frame.spAligned h.sp) hr0] at st0
  obtain ⟨r1, hr1⟩ : ∃ x, x = (r.writeReg64 (xreg 17) (r.mem.read64 (r.sp + 0#64))).advancePC :=
    ⟨_, rfl⟩
  rw [← hr1] at st0
  have m1 : Mid prog E Hd F 5 r1 := hr1 ▸ h.reg 17 (by decide) _
  have g1 : ∀ k, k < 31 → greg r1 k = if 17 = k then _ else greg r k :=
    fun k hk => hr1 ▸ greg_reg r 17 k _ hk
  have mem1 : r1.mem = r.mem := by rw [hr1]; rfl
  -- msr nzcv, x17
  obtain ⟨p, e2⟩ := eval_msr prog r1
  have st1 := m1.step (by decide) decode_e5
  rw [e2] at st1
  obtain ⟨r2, hr2⟩ : ∃ x, x = (r1.setPState p).advancePC := ⟨_, rfl⟩
  rw [← hr2] at st1
  have m2 : Mid prog E Hd F 6 r2 := hr2 ▸ m1.flags p
  have g2 : ∀ k, greg r2 k = greg r1 k := fun k => by rw [hr2]; rfl
  have mem2 : r2.mem = r1.mem := by rw [hr2]; rfl
  have x0 : greg r2 0 = 0#64 := by
    rw [g2, g1 0 (by decide)]; simp only [show ¬ (17 = 0) by decide, ↓reduceIte]; exact h0
  -- cbz x0: taken
  have st2 := m2.step (by decide) decode_e6
  have heq : (r2.readReg64 (xreg 0) == 0#64) = true := by
    rw [readReg64_xreg r2 (by decide), x0]; rfl
  rw [eval_cbz, heq] at st2
  simp only [↓reduceIte] at st2
  refine ⟨_, StepsAt.step (h.on (by decide)) st0 (StepsAt.step (m1.on (by decide)) st1
    (StepsAt.one (m2.on (by decide)) st2)), m2.run, ?_, m2.sp, ?_⟩
  · show r2.pc + 16#64 = _
    rw [m2.pc, BitVec.add_assoc]; rfl
  · show r2.mem = _
    rw [mem2, mem1]

/-! ## The nucleus's page -/

/-- The nucleus's page of code lies at `E`: the entry code with the
handler's address `Hd`, the way out, the prologue and the start code. -/
structure PageAt (prog : Program) (E Hd : BitVec 64) (m : Memory) : Prop where
  entry : CodeAt prog E Hd m
  exit : Code prog exitCode (E + 40#64) m
  prologue : Code prog prologueCode (E + 104#64) m
  start : Code prog startCode (E + 148#64) m

/-- Stores into the stack leave the entry code and the handler's address
alone. -/
theorem CodeAt.congr_stack {prog : Program} {E Hd F : BitVec 64} {n : Nat} {m m' : Memory}
    (h : CodeAt prog E Hd m) (hstack : StackAt F n m)
    (hrest : ∀ a, (∀ i, i < n → a ≠ F + BitVec.ofNat 64 i) → m'.cells a = m.cells a) :
    CodeAt prog E Hd m' := by
  have hl : ∀ i, i < 8 →
      m'.cells (E + BitVec.ofNat 64 (96 + i)) = m.cells (E + BitVec.ofNat 64 (96 + i)) :=
    fun i hi => hrest _ fun k hk heq => by
      have := h.litPerm i hi
      rw [heq, hstack.rw k hk] at this
      exact absurd this (by decide)
  refine ⟨h.code.congr_stack hstack hrest, h.fits,
    fun i hi => by rw [perm_of_cells (hl i hi)]; exact h.litPerm i hi, fun i hi => ?_, ?_⟩
  · have := h.litNoLazy i hi
    unfold Memory.isLazyFree at *
    rwa [hl i hi]
  · rw [← h.handler]
    refine read64_congr fun i hi => ?_
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact hl i hi

/-- Stores into the stack leave the page alone. -/
theorem PageAt.congr_stack {prog : Program} {E Hd F : BitVec 64} {n : Nat} {m m' : Memory}
    (h : PageAt prog E Hd m) (hstack : StackAt F n m)
    (hrest : ∀ a, (∀ i, i < n → a ≠ F + BitVec.ofNat 64 i) → m'.cells a = m.cells a) :
    PageAt prog E Hd m' :=
  ⟨h.entry.congr_stack hstack hrest, h.exit.congr_stack hstack hrest,
    h.prologue.congr_stack hstack hrest, h.start.congr_stack hstack hrest⟩

/-- The same bytes and permissions at its 180 bytes: the same page. -/
theorem PageAt.congr {prog : Program} {E Hd : BitVec 64} {m m' : Memory} (h : PageAt prog E Hd m)
    (hcells : ∀ i, i < 180 →
      m'.cells (E + BitVec.ofNat 64 i) = m.cells (E + BitVec.ofNat 64 i)) :
    PageAt prog E Hd m' :=
  ⟨h.entry.congr fun i hi => hcells i (by omega),
    h.exit.congr fun i hi => by
      rw [add_ofNat_add]; exact hcells _ (by simp [exitCode] at hi; omega),
    h.prologue.congr fun i hi => by
      rw [add_ofNat_add]; exact hcells _ (by simp [prologueCode] at hi; omega),
    h.start.congr fun i hi => by
      rw [add_ofNat_add]; exact hcells _ (by simp [startCode] at hi; omega)⟩

/-! ## Into the sandbox -/

/-- The prologue and the start code. The host calls the prologue with the
five values for the sandbox in `x0` to `x4`, and with 176 bytes of stack
below `sp`. The machine arrives at the address in `x0` with `sp` at the
lowest 16 of the 176 bytes, the five values in the registers the sandbox
relies on, and the host's registers saved above the 16 bytes. No memory
outside the 176 bytes has changed. -/
theorem enter_run {prog : Program} {E Hd F : BitVec 64} {s : State} (hrun : s.status = .Running)
    (hpc : s.pc = E + 104#64) (hpage : PageAt prog E Hd s.mem) (hsp : s.sp = F + 176#64)
    (hstack : StackAt F 176 s.mem) :
    ∃ t, StepsAt prog (Within E 180) s t ∧ t.status = .Running ∧ t.pc = greg s 0 ∧ t.sp = F ∧
      greg t RT = greg s 0 ∧ greg t RS = greg s 1 ∧ greg t RA = greg s 2 ∧
      greg t RC = greg s 3 ∧ greg t RB = greg s 4 ∧ greg t LR = greg s 0 ∧
      StackAt F 176 t.mem ∧ SavedAt F (saved s) t.mem ∧ PageAt prog E Hd t.mem ∧
      (∀ a, (∀ i, i < 176 → a ≠ F + BitVec.ofNat 64 i) → t.mem.cells a = s.mem.cells a) := by
  obtain ⟨t1, hst1, hrun1, hpc1, hsp1, hregs, -, hstack1, hsaved, hrest⟩ :=
    prologue_run hrun hpc hpage.prologue hsp hstack
  have hpage1 : PageAt prog E Hd t1.mem := hpage.congr_stack hstack hrest
  have hpc1' : t1.pc = E + 148#64 := by rw [hpc1, BitVec.add_assoc]; rfl
  obtain ⟨t, hst, hrun', hpc', hsp', ht, hs, ha, hc, hb, hl, hmem⟩ :=
    start_run hrun1 hpc1' hpage1.start
  have g : ∀ k, greg t1 k = greg s k := fun k => by simp only [greg, hregs]
  refine ⟨t, (hst1.mono fun a h => h.shift (x := 104) (by omega)).trans
    (hst.mono fun a h => h.shift (x := 148) (by omega)), hrun', by rw [hpc', g], ?_,
    by rw [ht, g], by rw [hs, g], by rw [ha, g], by rw [hc, g], by rw [hb, g], by rw [hl, g],
    hmem ▸ hstack1, hmem ▸ hsaved, hmem ▸ hpage1, fun a ha => by rw [hmem]; exact hrest a ha⟩
  rw [hsp', hsp1]
  bv_omega

end SfiArm64
