/-
  The axioms the main theorems depend on. `#guard_msgs` makes the build fail
  if one of them comes to depend on anything else (`sorryAx`, a new axiom,
  or `Lean.ofReduceBool` from `native_decide` or `bv_decide`).
-/
import SfiArm64.Run
import SfiArm64.Install
import SfiArm64.Example
import SfiArm64.Entry
import SfiArm64.Exit
import SfiArm64.Setup
import SfiArm64.Reads

/-- info: 'SfiArm64.decode_agree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SfiArm64.decode_agree

/-- info: 'SfiArm64.step_exec_safe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SfiArm64.step_exec_safe

/-- info: 'SfiArm64.load_in_region' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SfiArm64.load_in_region

/-- info: 'SfiArm64.step_exists' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SfiArm64.step_exists

/-- info: 'SfiArm64.steps_safe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SfiArm64.steps_safe

/-- info: 'SfiArm64.steps_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SfiArm64.steps_inv

/-- info: 'SfiArm64.run_safe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SfiArm64.run_safe

/-- info: 'SfiArm64.installWord_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SfiArm64.installWord_run

/-- info: 'SfiArm64.exState_steps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SfiArm64.exState_steps

/-- info: 'SfiArm64.run_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SfiArm64.run_inv

/-- info: 'SfiArm64.move_frame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SfiArm64.move_frame

/-- info: 'SfiArm64.entry_call' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SfiArm64.entry_call

/-- info: 'SfiArm64.entry_return' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SfiArm64.entry_return

/-- info: 'SfiArm64.entry_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SfiArm64.entry_inv

/-- info: 'SfiArm64.start_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SfiArm64.start_run

/-- info: 'SfiArm64.prologue_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SfiArm64.prologue_run

/-- info: 'SfiArm64.enter_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SfiArm64.enter_run

/-- info: 'SfiArm64.exit_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SfiArm64.exit_run

/-- info: 'SfiArm64.leave_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SfiArm64.leave_run

/-- info: 'SfiArm64.pageMem_of_write' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms SfiArm64.pageMem_of_write

/-- info: 'SfiArm64.ready_of_setup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SfiArm64.ready_of_setup

/-- info: 'SfiArm64.decode_logicalImm_none' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SfiArm64.decode_logicalImm_none

/-- info: 'SfiArm64.rep_quiet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SfiArm64.rep_quiet

/-- info: 'SfiArm64.step_alike' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SfiArm64.step_alike

/-- info: 'SfiArm64.steps_alike' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SfiArm64.steps_alike

/-- info: 'SfiArm64.run_alike' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SfiArm64.run_alike
