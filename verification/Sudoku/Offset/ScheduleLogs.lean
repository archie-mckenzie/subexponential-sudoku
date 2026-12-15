import Sudoku.NatLogLogBounds
import Mathlib.Analysis.Complex.ExponentialBounds

/-! Integer logarithms used by the schedule are within fixed factors of the analytic ones. -/

namespace Sudoku.Frontier.ScheduleScale

open Filter SparseSchedule

private theorem log_estimate (m : ℕ) (hm : 3 ≤ Real.log (m : ℝ)) :
    Real.log (m : ℝ) ≤ (Nat.log 2 m : ℝ) ∧
      (Nat.log 2 m : ℝ) ≤ 2 * Real.log (m : ℝ) := by
  have hhalf : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hthree : Real.log 2 ≤ (3 / 4 : ℝ) := by linarith [Real.log_two_lt_d9]
  have hpos : 0 < Real.log 2 := by linarith
  have hbot := Real.natLog_le_logb m 2
  have htop := Nat.lt_floor_add_one (Real.logb ((2 : ℕ) : ℝ) (m : ℝ))
  rw [Real.natFloor_logb_natCast 2 m] at htop
  change (Nat.log 2 m : ℝ) ≤ Real.log (m : ℝ) / Real.log 2 at hbot
  change Real.log (m : ℝ) / Real.log 2 < (Nat.log 2 m : ℝ) + 1 at htop
  have hb := (le_div_iff₀ hpos).mp hbot
  have ht := (div_lt_iff₀ hpos).mp htop
  have hn : 0 ≤ (Nat.log 2 m : ℝ) := Nat.cast_nonneg _
  constructor
  · have := mul_le_mul_of_nonneg_left hthree (by linarith : 0 ≤ (Nat.log 2 m : ℝ) + 1)
    linarith
  · have := mul_le_mul_of_nonneg_left hhalf hn
    linarith

/-- Comparison of the two integer logarithms with the shifted analytic log and log log. -/
theorem eventually_log_bounds : ∀ᶠ n : ℕ in atTop,
    logSize n / 2 ≤ (Nat.log 2 (n+16) : ℝ) ∧
    (Nat.log 2 (n+16) : ℝ) ≤ 2 * logSize n ∧
    Real.log (logSize n) / 2 ≤ (Nat.log 2 (Nat.log 2 (n+16)) : ℝ) ∧
    (Nat.log 2 (Nat.log 2 (n+16)) : ℝ) ≤ 4 * Real.log (logSize n) := by
  filter_upwards [logSize_tendsto_atTop.eventually (eventually_ge_atTop 3),
    (Real.tendsto_log_atTop.comp logSize_tendsto_atTop).eventually (eventually_ge_atTop 3)]
    with n hL hD
  change 3 ≤ Real.log (logSize n) at hD
  have hnat : Real.log ((n+16 : ℕ) : ℝ) = logSize n := by simp [logSize]
  have hin := log_estimate (n + 16) (hnat ▸ hL)
  rw [hnat] at hin
  have hpos : 0 < logSize n := by linarith
  have hpositive : 0 < (Nat.log 2 (n+16) : ℝ) := hpos.trans_le hin.1
  have hlog := Real.log_le_log hpos hin.1
  have hout := log_estimate (Nat.log 2 (n+16)) (hD.trans hlog)
  have hub := Real.log_le_log hpositive hin.2
  rw [Real.log_mul (by norm_num) hpos.ne'] at hub
  exact ⟨by linarith [hin.1], hin.2, by linarith [hout.1], by linarith [hout.2, Real.log_two_lt_d9]⟩

end Sudoku.Frontier.ScheduleScale
