import Sudoku.PreprocessingBitBudget
import Sudoku.RecoveryProgramRuntime

/-!
# Polynomial closure of the actual preprocessing size parameters

Component execution theorems may use arbitrary fixed polynomials in the
universe size, candidate count, bounded-target count, and small-target table
size. This file supplies a common numerical envelope for those parameters.
The comparison with a component's measured trace remains an explicit input.
-/

namespace Sudoku.PreprocessingPolynomialClosure

open Filter Asymptotics
open PreprocessingBitBudget ComputableContainerSchedule
open RecoveryProgramRuntime

def localTableBound (b : ℕ) : ℕ :=
  2 ^ (4 * fingerprintLimit (universeSize b) + 1)

def base (b : ℕ) : ℕ :=
  universeSize b + b ^ 6 + familyBound b + localTableBound b + 1

def polynomial (C D b : ℕ) : ℕ := (C + 1) * base b ^ D

theorem inputPolynomial_le_workScale (b : ℕ) : (b + 1)^6 ≤ workScale b := by
  exact (Nat.le_mul_of_pos_right _ (familyBound_pos b)).trans
    (Nat.le_mul_of_pos_right _ (by positivity))

theorem familyBound_le_workScale (b : ℕ) : familyBound b ≤ workScale b := by
  exact (Nat.le_mul_of_pos_left _ (by positivity : 0 < (b + 1)^6)).trans
    (Nat.le_mul_of_pos_right _ (by positivity))

theorem localTableBound_le_workScale (b : ℕ) : localTableBound b ≤ workScale b := by
  exact Nat.le_mul_of_pos_left _
    (Nat.mul_pos (by positivity : 0 < (b + 1)^6) (familyBound_pos b))

theorem base_le_workScale (b : ℕ) : base b ≤ 8 * workScale b := by
  have hp := inputPolynomial_le_workScale b
  have hb6 : b^6 ≤ (b+1)^6 := Nat.pow_le_pow_left (by omega) 6
  have hb4 : b^4 ≤ (b+1)^6 :=
    (Nat.pow_le_pow_left (by omega : b ≤ b+1) 4).trans
      (pow_le_pow_right' (by omega : 1 ≤ b+1) (by decide : 4 ≤ 6))
  have hf := familyBound_le_workScale b
  have hl := localTableBound_le_workScale b
  have hw := workScale_pos b
  dsimp [base, universeSize]
  omega

theorem workScale_subexponential : LogSubexponential workScale := by
  apply PreprocessingBitBudget.steps_subexponential workScale 1 1
  filter_upwards [] with b
  have h := workScale_pos b
  simp only [budget, pow_one]
  omega

theorem base_subexponential : LogSubexponential base := by
  apply ((LogSubexponential.const 8).mul workScale_subexponential).mono
  exact Filter.Eventually.of_forall base_le_workScale

/-- A fixed polynomial has the same vanishing logarithmic rate. Its degree
and coefficient may depend on fixed finite program tables, never on input. -/
theorem polynomial_subexponential (C D : ℕ) : LogSubexponential (polynomial C D) :=
  (LogSubexponential.const (C + 1)).mul (base_subexponential.pow D)

theorem steps_subexponential (C D : ℕ) (steps : ℕ → ℕ)
    (h : ∀ᶠ b in atTop, steps b ≤ polynomial C D b) :
    (fun b => Real.log ((steps b : ℝ) + 1)) =o[atTop]
      (fun b : ℕ => (b : ℝ)^4) :=
  (polynomial_subexponential C D).mono h

end Sudoku.PreprocessingPolynomialClosure
