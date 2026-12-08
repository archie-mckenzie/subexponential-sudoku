import Lake

open Lake DSL

package oaiSatVerification where
  version := v!"0.1.0"
  fixedToolchain := true
  leanOptions := #[⟨`autoImplicit, false⟩]

require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git" @ "d13f23b723b8a846827a245b89c10fc7d3f11612"

lean_lib OAI where
  roots := #[`OAI.Algorithms.SubexponentialSAT.Main]
  globs := #[`OAI.Algorithms.SubexponentialSAT.+]

/- The public solver imports the pinned upstream SAT implementation. -/
@[default_target] lean_lib Sudoku where
  roots := #[`Sudoku]
