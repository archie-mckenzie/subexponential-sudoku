import Sudoku.Digits.Recovery.Bound
import Sudoku.Digits.Machine.Solver
import Sudoku.Digits.Bounds.NativeAlgebra

/-! Carry a board-indexed decision-time envelope through the native recovery
controller. This form is independent of the scale used by the container generator. -/
namespace Sudoku.Frontier.RefinedRecovery

open Filter Asymptotics
open OAI.Algorithms.SubexponentialSAT BitProgram
open NativeAlgebra DigitRecoveryBound

private theorem log_bound {d : ℕ} {T : ℕ → ℕ} {C A : ℝ} {W : ℕ → ℝ}
    (hc : 0 ≤ C) (ha : 0 ≤ A)
    (hlo : ∀ᶠ b : ℕ in atTop, 1 ≤ W b ∧ Real.log ((b : ℝ)+1) ≤ W b)
    (h : ∀ᶠ b : ℕ in atTop, (T b : ℝ) ≤ C*((b:ℝ)+1)^d * Real.exp (A * W b)) :
    Budget W T := by
  apply IsBigO.of_bound (Real.log (C+1) + d + A)
  filter_upwards [h, hlo] with b hb hin
  have hpos : 0 ≤ W b := zero_le_one.trans hin.1
  let P := ((b:ℝ)+1)^d
  let E := Real.exp (A * W b)
  have hp : 1 ≤ P := one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) b])
  have he : 1 ≤ E := Real.one_le_exp (mul_nonneg ha hpos)
  have hsum : (T b:ℝ)+1 ≤ (C+1)*P*E := by
    calc _ ≤ C*P*E + P*E := add_le_add hb (one_le_mul_of_one_le_of_one_le hp he)
         _ = _ := by ring
  have ht0 : 0 ≤ Real.log ((T b:ℝ)+1) :=
    Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) (T b)])
  rw [Real.norm_eq_abs, abs_of_nonneg ht0, Real.norm_eq_abs, abs_of_nonneg hpos]
  calc _ ≤ Real.log ((C+1)*P*E) := Real.log_le_log (by positivity) hsum
       _ = Real.log (C+1) + (d:ℝ)*Real.log ((b:ℝ)+1) + A*W b := by
            dsimp [P,E]
            rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
              Real.log_pow, Real.log_exp]
       _ ≤ Real.log (C+1)*W b + (d:ℝ)*W b + A*W b :=
            add_le_add (add_le_add (le_mul_of_one_le_right (Real.log_nonneg (show 1 ≤ C+1 by linarith)) hin.1)
              (mul_le_mul_of_nonneg_left hin.2 (Nat.cast_nonneg d))) (le_refl _)
       _ = _ := by ring

end Sudoku.Frontier.RefinedRecovery
