import Lake
open Lake DSL System

/-!
  `sfi-arm64`: the checker of `sfi/` against the arm64 semantics of the
  Arm64 verification engine (github.com/google-deepmind/code-verification).

  The engine is pinned by commit and fetched by Lake. It names Lean 4.34 as
  its toolchain; its trusted ISA model builds unchanged with the Lean of
  this repository, which is what is used here.
-/

package «sfi-arm64» where
  leanOptions := #[⟨`autoImplicit, false⟩, ⟨`relaxedAutoImplicit, false⟩]

/-- The engine's trusted ISA model. No dependencies of its own. -/
require arm64 from git
  "https://github.com/google-deepmind/code-verification" @
    "b0f729accbc21a0413e7ca4e1da43fa45b5f2e1b" / "arm64-semantics" / "Arm64"

/-- The checker's rules and its decoder. -/
require sfi from ".." / "sfi"

@[default_target]
lean_lib SfiArm64 where

/-- The engine's model of the CPU as a program, for `cpu/`: see
`CpuOracle.lean`. Not built by default. -/
lean_exe cpu_oracle where
  root := `CpuOracle
