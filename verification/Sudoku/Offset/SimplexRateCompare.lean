import Sudoku.Offset.SimplexRateTarget

/-! Comparing the explicit contraction schedule with the rank-four bound. -/
namespace Sudoku.Frontier.SimplexRate
open Filter Asymptotics SparseSchedule

theorem target_little :
    target =o[atTop] (fun b => CSPRate.exponent (4*b^4)) := by
  have hN : Tendsto (fun b : ℕ => 4*b^4) atTop atTop :=
    tendsto_atTop_mono (f := fun b : ℕ => b^4) (fun b => by omega)
      (tendsto_pow_atTop (by decide))
  have hL := logSize_tendsto_atTop.comp hN
  have hD := Real.tendsto_log_atTop.comp hL
  have small := (isLittleO_log_rpow_atTop (r := 1/2) (by norm_num)).comp_tendsto hD
  apply isLittleO_iff.2
  intro c hc
  filter_upwards [hD.eventually (eventually_ge_atTop (2:ℝ)),
    hL.eventually (eventually_gt_atTop (0:ℝ)), small.def hc] with b h hp ht
  let L := logSize (4*b^4)
  let D := Real.log L
  change (2:ℝ) ≤ D at h
  change 0 < L at hp
  change ‖Real.log D‖ ≤ c * ‖D ^ (1/(2:ℝ))‖ at ht
  have hd : 0 ≤ D := by linarith
  rw [← Real.sqrt_eq_rpow, Real.norm_of_nonneg (Real.log_nonneg (by linarith)),
    Real.norm_of_nonneg (by positivity)] at ht
  have hl : Real.log (2+D) ≤ 4*c * Real.sqrt D := by
    have hw := Real.log_le_log (by linarith : 0 < 2+D)
      (show 2+D ≤ D^2 by nlinarith)
    rw [Real.log_pow] at hw
    norm_num at hw
    linarith [Real.log_nonneg (show 1 ≤ D by linarith)]
  change ‖(b:ℝ)^4 * Real.sqrt (D/L) * Real.log (2+D)‖ ≤
    c * ‖((4*b^4:ℕ):ℝ) * (D / Real.sqrt L)‖
  have hz : 0 ≤ Real.log (2+D) := Real.log_nonneg (by linarith)
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  push_cast
  calc
    _ ≤ (b:ℝ)^4 * Real.sqrt (D/L) * (4*c * Real.sqrt D) :=
      mul_le_mul_of_nonneg_left hl (by positivity)
    _ = c * (4*(b:ℝ)^4 * ((Real.sqrt D)^2 / Real.sqrt L)) := by
      rw [Real.sqrt_div hd]
      ring
    _ = _ := by rw [Real.sq_sqrt hd]

end Sudoku.Frontier.SimplexRate
