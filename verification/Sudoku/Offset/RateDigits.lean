import Sudoku.Offset.CSPRate
import Sudoku.Digits.Recovery.Rate

/-! Compare the rank-four benchmark to the fixed-digit logarithmic bounds. -/
namespace Sudoku.Frontier.Offset

open Filter Asymptotics SparseSchedule UniformRecoveryRuntime DigitRecoveryRate

/-- Every positive gap between γ and 1/2 absorbs the extra log-log factor. -/
theorem benchmark_little_digit (γ : ℝ) (hγ : γ < 1/2) :
    (fun b => CSPRate.exponent (4*b^4)) =o[atTop] G γ := by
  have small := (isLittleO_log_rpow_atTop (sub_pos.mpr hγ)).comp_tendsto
    (logSize_tendsto_atTop.comp universeSize_tendsto)
  convert small.mul_isBigO (isBigO_refl (G (1/2)) atTop) using 1
  · ext b
    simp only [CSPRate.exponent, G, universeSize, Function.comp_apply, Real.sqrt_eq_rpow]
    ring
  · ext b
    let n := universeSize b
    have hL : 0 < logSize n := OAI.Algorithms.SubexponentialSAT.SqrtLog.Statement.log_shift_pos _
    change (n:ℝ) / (logSize n)^γ = (logSize n)^(1/2 - γ) * ((n:ℝ) / (logSize n)^(1/2 : ℝ))
    have hp : (logSize n)^(1/2 : ℝ) = (logSize n)^(1/2 - γ) * (logSize n)^γ := by
      rw [← Real.rpow_add hL, sub_add_cancel]
    rw [hp]
    field_simp

end Sudoku.Frontier.Offset
