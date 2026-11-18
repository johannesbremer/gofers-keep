-- [nucleus]: functions of the Rust standard library that the core uses and
-- that Aeneas's Lean library has no model for. Written by hand, following
-- FunsExternal_Template.lean, which Aeneas regenerates. Definitions only: an
-- `axiom` here would be an assumption in every theorem about the core.
module
public import Aeneas
public import Nucleus.Types
@[expose] public section
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.hashCommand false
set_option linter.unusedVariables false
set_option linter.style.whitespace false
set_option linter.style.setOption false
set_option linter.style.longLine false
set_option linter.internalConstructors false

/- You can set the `maxHeartbeats` value with the `-max-heartbeats` CLI option -/
set_option maxHeartbeats 1000000

/- You can set the `maxRecDepth` value with the `-max-recdepth` CLI option -/
set_option maxRecDepth 2048
open nucleus

/-- [core::option::{impl core::clone::Clone for core::option::Option<T>}::clone]:
    cloning an option clones its content. -/
@[rust_fun
  "core::option::{core::clone::Clone<core::option::Option<@T>>}::clone"]
def core.option.Option.Insts.CoreCloneClone.clone
  {T : Type _} (cloneCloneInst : core.clone.Clone T) :
  Option T → Result (Option T)
  | none => ok none
  | some x => do
    let y ← cloneCloneInst.clone x
    ok (some y)
