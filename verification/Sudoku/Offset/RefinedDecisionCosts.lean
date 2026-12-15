import Sudoku.Digits.Batch.Rate
import Sudoku.Digits.Containers.Polynomial

/-! Costs of the native decision program under a common board-size exponent. -/
namespace Sudoku.Frontier.RefinedDecisionCosts

open Filter DigitBatchRate

private theorem input_polynomial : RawBudget.BoardPolynomial DecisionPreprocessingRuntime.inputLength := by
  open RawBudget.BoardPolynomial in
    exact (((const 2).mul (((requirementCount.add (const 1)).add maskLength).add weightLength)).add
      (const 3)).add (id.pow 6)

/-- Charge the generator once and each physical mask once for serialization, encoding and SAT.
The count and the SAT call may have different constants in their exponent. -/
theorem cost {W : ℕ → ℝ} {bound : ℕ → ℕ} (coeff power : ℕ)
    (hg : Majorized W (fun b => (bound b : ℝ))) (hW : ∀ᶠ b in atTop, 0 ≤ W b)
    {K B C A : ℝ} (hK : 0 < K) (hB : 0 < B) (hC : 0 < C) (hA : 0 < A) (d : ℕ) :
    Majorized W (fun b => K * (1 + (bound b : ℝ) +
      (DecisionPreprocessingRuntime.inputLength b : ℝ) + (Real.exp (B * W b) + 1) *
        (1 + ((b^6 : ℕ) : ℝ) + ((coeff * (b+1)^power : ℕ) : ℝ) +
          C * ((b:ℝ) + 1)^d * Real.exp (A * W b)))) := by
  have hcount : Majorized W (fun b => Real.exp (B * W b)) :=
    ⟨1, B, 0, zero_lt_one, hB, Eventually.of_forall fun _ => by simp⟩
  apply Majorized.batch hK hW hg (Majorized.of_nat_polynomial hW input_polynomial) hcount
    (Majorized.of_nat_polynomial hW (RawBudget.BoardPolynomial.id.pow 6))
    (Majorized.of_nat_polynomial hW ⟨coeff, power, fun _ => le_rfl⟩)
    (Majorized.envelope d hC hA)
  exact Eventually.of_forall fun _ => by positivity

end Sudoku.Frontier.RefinedDecisionCosts
