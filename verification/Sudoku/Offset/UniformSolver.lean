import Sudoku.Offset.OffsetSolver
import Sudoku.Offset.RateDigits

/-! Compare the same primitive machine with every fixed-digit guarantee.
The machine, its output tape and its worst-case time are fixed before γ. -/
namespace Sudoku.Frontier.Offset

open OAI.Algorithms.SubexponentialSAT Filter Asymptotics
open MachineSolverComparison (worst)
open DigitRecoveryRate (G G_sublinear)

theorem uniform_below_half :
    ∃ M : Computation.PrimitiveMachine, ∃ out : Fin M.tapeCount, ∃ R : ℕ → ℕ,
      (∀ γ : ℝ, γ < 1/2 → (fun b => Real.log ((R b : ℝ) + 1)) =o[atTop] G γ) ∧
      RecoveryProgramRuntime.LogSubexponential R ∧ MachineSolver.SolvesWithin M out R := by
  obtain ⟨p, _, time, halt, _, strict⟩ := verified
  have rates := fun (γ : ℝ) (hγ : γ < 1/2) =>
    strict.trans (benchmark_little_digit γ hγ)
  refine ⟨(OffsetBackend.build p).1, (OffsetBackend.build p).2, worst time, rates, ?_, ?_⟩
  · exact (rates (1/4) (by norm_num)).trans (G_sublinear (by norm_num))
  · intro b B
    obtain ⟨c, trace, output⟩ := halt b B
    have bound : time b B ≤ worst time b := Finset.le_sup (f := time b) (Finset.mem_univ B)
    exact ⟨c, ⟨time b B, bound, trace⟩, output⟩

end Sudoku.Frontier.Offset
