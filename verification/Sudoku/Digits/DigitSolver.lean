import Sudoku.Digits.RawPreparation
import Sudoku.Digits.DigitWire
import Sudoku.Digits.DigitDecision
import Sudoku.Digits.Recovery.AllSizes
import Sudoku.Digits.Recovery.Fixed
import Sudoku.Digits.Recovery.Strict

/-! Worst-case primitive execution from the original clue wire through solution
output. The machine and its constants depend on the fixed exponent. -/
namespace Sudoku.Frontier.DigitSolver

open OAI.Algorithms.SubexponentialSAT Filter Asymptotics

/-- Every positive fixed digit count has a concrete decision program on the
original recovery ABI, with a uniform time bound at that digit count. -/
theorem fixed_digits (k : ℕ) (hk : 0 < k) : DigitRecovery.Backend k := by
  obtain ⟨g⟩ := RawPreparation.generator_exists k hk
  obtain ⟨e⟩ := DigitWire.encoder_exists k hk
  exact DigitDecision.backend k hk g e

/-- Keeping the digit count explicit preserves its complete polylogarithmic
rate on the original raw-board problem. -/
theorem fixed_digit_solver (k : ℕ) (hk : 0 < k) :
    ∃ M : Computation.PrimitiveMachine, ∃ out : Fin M.tapeCount, ∃ R : ℕ → ℕ,
      NativeAlgebra.Budget (DigitDecisionInterface.work k) R ∧
      RecoveryProgramRuntime.LogSubexponential R ∧ MachineSolver.SolvesWithin M out R :=
  DigitRecoveryFixed.solver_of_backend k hk (fixed_digits k hk)

/-- A fixed primitive machine reads the original board and recovers an actual
solution for each fixed logarithmic saving strictly below one half. -/
theorem below_half (γ : ℝ) (hγ : γ < 1/2) : DigitRecovery.FastSolver γ :=
  DigitRecovery.solver_of_backends γ hγ fixed_digits

/-- A bound on primitive transitions valid at every board size, including the
finite prefix before the container schedule takes effect. -/
theorem raw_board_to_solution (γ : ℝ) (hγ : γ < 1/2) :
    ∃ M : Computation.PrimitiveMachine, ∃ out : Fin M.tapeCount,
    ∃ (R : ℕ → ℕ) (K : ℝ), 0 < K ∧
      (∀ b, (R b : ℝ) ≤ Real.exp (K * (1 + DigitRecoveryRate.G γ b))) ∧
      RecoveryProgramRuntime.LogSubexponential R ∧ MachineSolver.SolvesWithin M out R :=
  DigitRecovery.explicit_all (below_half γ hγ)

/-- The two iterated logarithms can be absorbed with strict asymptotic slack. -/
theorem strictly_below_half (γ : ℝ) (hγ : γ < 1/2) :
    ∃ M : Computation.PrimitiveMachine, ∃ out : Fin M.tapeCount, ∃ R : ℕ → ℕ,
      (fun b => Real.log ((R b:ℝ) + 1)) =o[atTop] DigitRecoveryRate.G γ ∧
      RecoveryProgramRuntime.LogSubexponential R ∧ MachineSolver.SolvesWithin M out R :=
  DigitRecovery.strict_of_backends γ hγ fixed_digits

end Sudoku.Frontier.DigitSolver
