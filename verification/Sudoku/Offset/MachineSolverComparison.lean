import OAI.Algorithms.SubexponentialSAT.SparsifyIntegrity
import Sudoku.Digits.Machine.Solver

/-! Exact halting times and their maximum over all boards of each size. -/

namespace Sudoku.Frontier.MachineSolverComparison
open OAI.Algorithms.SubexponentialSAT BitProgram
open InputIndices MachineSolver

/-- An exact trace from the original board ends at the required terminal output. -/
def HaltsAfter (M : Computation.PrimitiveMachine) (out : Fin M.tapeCount)
    {b : ℕ} (board : Board b) (steps : ℕ) : Prop :=
  ∃ c : M.Cfg, Computation.Trace M.step steps (M.init (boardWire board)) c ∧
    Output M out board c

private theorem output_terminal {M : Computation.PrimitiveMachine} {out : Fin M.tapeCount}
    {b : ℕ} {board : Board b} {c : M.Cfg} (h : Output M out board c) : M.step c = none := by
  rcases h with ⟨hs, _, _⟩ | ⟨_, hs, _, _⟩
  all_goals exact Computation.PrimitiveMachine.terminal_step hs

/-- A deterministic machine admits only one of these counts on each board. -/
theorem HaltsAfter.unique {M : Computation.PrimitiveMachine} {out : Fin M.tapeCount}
    {b m n : ℕ} {board : Board b} (hm : HaltsAfter M out board m)
    (hn : HaltsAfter M out board n) : m = n := by
  obtain ⟨c, tc, hc⟩ := hm
  obtain ⟨d, td, hd⟩ := hn
  exact SparsifyIntegrity.terminal_trace_steps_unique tc td (output_terminal hc) (output_terminal hd)

/-- Maximum over *all* clue patterns at the specified size. -/
noncomputable def worst (time : ∀ b, Board b → ℕ) (b : ℕ) : ℕ := by
  classical
  exact Finset.univ.sup (time b)

end Sudoku.Frontier.MachineSolverComparison
