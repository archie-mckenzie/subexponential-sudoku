import Sudoku.Offset.ScheduleLogs

/-! The integer quotient used before taking the root in the compensated digit schedule. -/

namespace Sudoku.Frontier.RefinedScale

open Filter SparseSchedule
open scoped Topology

/-- The offset makes the divisor positive and the maximum keeps the root positive. -/
def input (n : ℕ) : ℕ :=
  let i := Nat.log 2 (n + 16)
  max 1 (i / (1 + Nat.log 2 i)^2)

/-- The corresponding quotient of real logarithms. -/
noncomputable def base (n : ℕ) : ℝ :=
  logSize n / (Real.log (logSize n))^2

theorem input_pos (n : ℕ) : 0 < input n :=
  lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)

theorem base_nonneg (n : ℕ) : 0 ≤ base n := by
  apply div_nonneg _ (sq_nonneg _)
  apply Real.log_nonneg
  have := Nat.cast_nonneg (α := ℝ) n
  linarith

theorem base_tendsto : Tendsto base atTop atTop := by
  have hz : Tendsto (fun n => (Real.log (logSize n))^2 / logSize n) atTop (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · simpa only [Function.comp_def, Real.rpow_two, Real.rpow_one] using
        (isLittleO_log_rpow_rpow_atTop (s := (1 : ℝ)) (2 : ℝ) zero_lt_one).tendsto_div_nhds_zero.comp
          logSize_tendsto_atTop
    · filter_upwards [logSize_tendsto_atTop.eventually_gt_atTop 1] with n hL
      exact div_pos (sq_pos_of_pos (Real.log_pos hL)) (zero_lt_one.trans hL)
  change Tendsto (fun n => logSize n / Real.log (logSize n)^2) atTop atTop
  simpa only [Function.comp_def, inv_div] using tendsto_inv_nhdsGT_zero.comp hz

theorem eventually_input_bounds : ∀ᶠ n : ℕ in atTop,
    (input n : ℝ) ≤ 8 * base n ∧ base n ≤ 100 * (input n : ℝ) := by
  filter_upwards [ScheduleScale.eventually_log_bounds, base_tendsto.eventually_ge_atTop 1,
    (Real.tendsto_log_atTop.comp logSize_tendsto_atTop).eventually_ge_atTop 1] with n h hbase hD
  let i := Nat.log 2 (n + 16)
  let d := 1 + Nat.log 2 i
  let D := Real.log (logSize n)
  let q := i / d^2
  change 1 ≤ D at hD
  obtain ⟨hiLo, hiHi, hdLo, hdHi⟩ := h
  change logSize n / 2 ≤ (i : ℝ) at hiLo
  change (i : ℝ) ≤ 2 * logSize n at hiHi
  change D / 2 ≤ (Nat.log 2 i : ℝ) at hdLo
  change (Nat.log 2 i : ℝ) ≤ 4 * D at hdHi
  have hd : 0 < d := by dsimp [d]; omega
  have hdL : D / 2 ≤ (d : ℝ) := by dsimp [d]; push_cast; linarith
  have hdH : (d : ℝ) ≤ 5 * D := by dsimp [d]; push_cast; linarith
  have hDpos : 0 < D^2 := sq_pos_of_pos (by linarith)
  have hq : q * d^2 ≤ i := Nat.div_mul_le_self _ _
  have hr : i < (q+1) * d^2 := (Nat.div_lt_iff_lt_mul (pow_pos hd 2)).mp (Nat.lt_succ_self q)
  have hq' : (q : ℝ) * (d : ℝ)^2 ≤ i := by exact_mod_cast hq
  have hr' : (i : ℝ) ≤ ((q : ℝ) + 1) * (d : ℝ)^2 := by exact_mod_cast hr.le
  constructor
  · change ((max 1 q : ℕ) : ℝ) ≤ 8 * base n
    rw [Nat.cast_max, Nat.cast_one]
    apply max_le (by linarith only [hbase])
    change (q : ℝ) ≤ 8 * (logSize n / D^2)
    rw [← mul_div_assoc, le_div_iff₀ hDpos]
    have hsq := pow_le_pow_left₀ (by linarith : 0 ≤ D/2) hdL 2
    have hmul := mul_le_mul_of_nonneg_left hsq (Nat.cast_nonneg (α := ℝ) q)
    linarith only [hmul, hq', hiHi]
  · change logSize n / D^2 ≤ 100 * (input n : ℝ)
    rw [div_le_iff₀ hDpos]
    have hm : q + 1 ≤ 2 * input n := by change q+1 ≤ 2 * max 1 q; omega
    have hm' : (q : ℝ) + 1 ≤ 2 * (input n : ℝ) := by exact_mod_cast hm
    have ht := mul_le_mul hm' (pow_le_pow_left₀ (Nat.cast_nonneg _) hdH 2)
      (sq_nonneg (d : ℝ)) (mul_nonneg (by norm_num) (Nat.cast_nonneg (input n)))
    linarith only [hr', hiLo, ht]

end Sudoku.Frontier.RefinedScale
