import Sudoku.SparseSchedule
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Growth bounds for a computable double logarithm

The scale is an integer computation, using `Nat.log` twice. Real logarithms
appear only in its proofs, never in the parameter constructor.
-/

namespace Sudoku.NatLogLogBounds

open Filter Asymptotics
open scoped Topology
open SparseSchedule

def scale (n : ℕ) : ℕ := max 1 (Nat.log 2 (Nat.log 2 (n + 16)))

theorem scale_pos (n : ℕ) : 0 < scale n := by
  have : 1 ≤ scale n := le_max_left _ _
  omega

theorem natLog_tendsto_atTop : Tendsto (Nat.log 2) atTop atTop := by
  apply tendsto_atTop.2
  intro k
  filter_upwards [eventually_ge_atTop (2 ^ k)] with n hn
  exact Nat.le_log_of_pow_le (by decide) hn

theorem doubleLog_tendsto_atTop :
    Tendsto (fun n : ℕ => Nat.log 2 (Nat.log 2 (n + 16))) atTop atTop := by
  apply natLog_tendsto_atTop.comp
  apply natLog_tendsto_atTop.comp
  exact tendsto_atTop_mono (fun n => by change n ≤ n + 16; omega) tendsto_id

theorem scale_tendsto_atTop : Tendsto scale atTop atTop :=
  tendsto_atTop_mono (fun _n => le_max_right _ _) doubleLog_tendsto_atTop

private theorem outer_upper (n : ℕ) :
    ((Nat.log 2 (Nat.log 2 (n + 16)) : ℕ) : ℝ) ≤
      Real.log (logSize n / Real.log 2) / Real.log 2 := by
  have hc : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hiNat : 0 < Nat.log 2 (n + 16) := Nat.log_pos (by decide) (by omega)
  have hi : (0 : ℝ) < Nat.log 2 (n + 16) := Nat.cast_pos.mpr hiNat
  have hinner : ((Nat.log 2 (n + 16) : ℕ) : ℝ) ≤ logSize n / Real.log 2 := by
    simpa only [Real.logb, Nat.cast_ofNat, Nat.cast_add, logSize] using
      Real.natLog_le_logb (n + 16) 2
  calc
    _ ≤ Real.logb 2 (Nat.log 2 (n + 16)) := Real.natLog_le_logb _ _
    _ = Real.log ((Nat.log 2 (n + 16) : ℕ) : ℝ) / Real.log 2 := rfl
    _ ≤ _ := div_le_div_of_nonneg_right (Real.log_le_log hi hinner) hc.le

private theorem upper_div_rpow_tendsto_zero :
    Tendsto (fun n : ℕ =>
      (Real.log (logSize n / Real.log 2) / Real.log 2) /
        (logSize n) ^ (1 / 8 : ℝ)) atTop (𝓝 0) := by
  have hc : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog : Tendsto (fun n : ℕ => Real.log (logSize n) /
      (logSize n) ^ (1 / 8 : ℝ)) atTop (𝓝 0) :=
    (isLittleO_log_rpow_atTop (r := (1 / 8 : ℝ)) (by norm_num)).tendsto_div_nhds_zero.comp
      logSize_tendsto_atTop
  have hpow : Tendsto (fun n : ℕ => ((logSize n) ^ (1 / 8 : ℝ))⁻¹)
      atTop (𝓝 0) := tendsto_inv_atTop_zero.comp
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 8)).comp logSize_tendsto_atTop)
  have h := (hlog.sub (hpow.const_mul (Real.log (Real.log 2)))).div_const (Real.log 2)
  simp only [mul_zero, sub_zero, zero_div] at h
  convert h using 1
  ext n
  have hL : 0 < logSize n := Real.log_pos (by
    have := Nat.cast_nonneg (α := ℝ) n
    linarith)
  rw [Real.log_div hL.ne' hc.ne']
  ring

/-- The executable double logarithm eventually fits below the eighth-root
of the real logarithm used in the sparse SAT envelope. -/
theorem eventually_scale_le_log_rpow :
    ∀ᶠ n : ℕ in atTop, (scale n : ℝ) ≤ (logSize n) ^ (1 / 8 : ℝ) := by
  filter_upwards [upper_div_rpow_tendsto_zero.eventually_lt_const zero_lt_one,
    doubleLog_tendsto_atTop.eventually (eventually_ge_atTop 1)] with n hupper hlarge
  have hL : 0 < logSize n := Real.log_pos (by
    have := Nat.cast_nonneg (α := ℝ) n
    linarith)
  have hp : 0 < (logSize n) ^ (1 / 8 : ℝ) := Real.rpow_pos_of_pos hL _
  have hu := (div_lt_one hp).mp hupper
  rw [scale, max_eq_right hlarge]
  exact (outer_upper n).trans hu.le

theorem eventually_scale_cube_le :
    ∀ᶠ n : ℕ in atTop, (scale n : ℝ) ^ 3 ≤ (logSize n) ^ (3 / 8 : ℝ) := by
  filter_upwards [eventually_scale_le_log_rpow] with n hn
  have hL : 0 ≤ logSize n := (Real.log_pos (by
    have := Nat.cast_nonneg (α := ℝ) n
    linarith : (1 : ℝ) < (n : ℝ) + 16)).le
  have h := pow_le_pow_left₀ (Nat.cast_nonneg (scale n)) hn 3
  have heq : ((logSize n) ^ (1 / 8 : ℝ)) ^ (3 : ℕ) =
      (logSize n) ^ (3 / 8 : ℝ) := by
    rw [← Real.rpow_mul_natCast hL]
    norm_num
  exact h.trans_eq heq

end Sudoku.NatLogLogBounds
