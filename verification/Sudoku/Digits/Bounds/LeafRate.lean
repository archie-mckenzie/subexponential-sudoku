import Sudoku.SATRuntimeEnvelope
import OAI.Algorithms.SubexponentialSAT.SqrtLog.AsymptoticMonotone

/-! A two-digit leaf with `p` placements in at most `n` cells uses at most
`6*n + 4*sqrt(n*p)` Boolean variables. A fifth-root schedule gives
`p = O(n*log(n)^(3/5))`, hence just `O(n*log(n)^(3/10))` variables.
This module bounds the pinned SAT exponent, uniformly over **all** such leaves. -/

namespace Sudoku.Frontier.LeafRate
open Filter Asymptotics SparseSchedule SparsifierRuntime
open OAI.Algorithms.SubexponentialSAT
open scoped Topology

noncomputable def rate (n : ℕ) : ℝ :=
  (Real.log (logSize n)) ^ 2 / (logSize n) ^ (1/5 : ℝ)

/-- Converting the exact square-root count of selectors and counters to log growth. -/
theorem variables_le (n p m : ℕ) (hL : 1 ≤ logSize n)
    (hp : (p : ℝ) ≤ 32 * n * (logSize n) ^ (3/5 : ℝ))
    (hm : m ≤ 6 * n + 4 * Nat.sqrt (n*p)) :
    (m : ℝ) ≤ 30 * n * (logSize n) ^ (3/10 : ℝ) := by
  have hLn : 0 < logSize n := by linarith
  have hpow : ((logSize n) ^ (3/10 : ℝ)) ^ (2 : ℕ) =
      (logSize n) ^ (3/5 : ℝ) := by
    rw [← Real.rpow_mul_natCast hLn.le]
    norm_num
  have hone : 1 ≤ (logSize n) ^ (3/10 : ℝ) := Real.one_le_rpow hL (by norm_num)
  have hs : ((Nat.sqrt (n*p) : ℕ) : ℝ)^2 ≤ (n:ℝ)*p := by
    exact_mod_cast (show (Nat.sqrt (n*p))^2 ≤ n*p by simpa [pow_two] using Nat.sqrt_le (n*p))
  have hnp := mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg n)
  have hs' : ((Nat.sqrt (n*p) : ℕ) : ℝ) ≤ 6 * n * (logSize n) ^ (3/10 : ℝ) := by
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    rw [mul_pow, hpow]
    nlinarith [mul_nonneg (sq_nonneg (n:ℝ)) ((Real.rpow_pos_of_pos hLn (3/5 : ℝ)).le)]
  have hm' : (m : ℝ) ≤ 6 * n + 4 * (Nat.sqrt (n*p) : ℕ) := by exact_mod_cast hm
  nlinarith [mul_le_mul_of_nonneg_left hone (Nat.cast_nonneg n)]

theorem runtimeRate_le {n m : ℕ} (hn : 2 ≤ logSize n) (hnm : n ≤ m)
    (hM : logSize m ≤ 2 * logSize n) : runtimeRate m ≤ 4 * runtimeRate n := by
  have hn' : 0 < logSize n := by linarith
  have hnm' : logSize n ≤ logSize m :=
    Real.log_le_log (by positivity) (by exact_mod_cast Nat.add_le_add_right hnm 16)
  have hlog : Real.log (logSize m) ≤ 2 * Real.log (logSize n) := by
    calc
      _ ≤ Real.log (2 * logSize n) := Real.log_le_log (hn'.trans_le hnm') hM
      _ = Real.log 2 + Real.log (logSize n) := Real.log_mul (by norm_num) hn'.ne'
      _ ≤ _ := by linarith [Real.log_le_log (by norm_num : 0 < (2:ℝ)) hn]
  have hnon : 0 ≤ Real.log (logSize m) := Real.log_nonneg (by linarith)
  have htop := pow_le_pow_left₀ hnon hlog 2
  unfold runtimeRate
  calc
    _ ≤ (2 * Real.log (logSize n))^2 / Real.sqrt (logSize m) :=
      div_le_div_of_nonneg_right htop (Real.sqrt_nonneg _)
    _ ≤ (2 * Real.log (logSize n))^2 / Real.sqrt (logSize n) :=
      div_le_div_of_nonneg_left (by positivity) (Real.sqrt_pos.2 hn') (Real.sqrt_le_sqrt hnm')
    _ = _ := by ring

theorem inflation_cancellation (n : ℕ) (hL : 0 < logSize n) :
    (logSize n) ^ (3/10 : ℝ) * runtimeRate n = rate n := by
  have heq : Real.sqrt (logSize n) =
      (logSize n) ^ (3/10 : ℝ) * (logSize n) ^ (1/5 : ℝ) := by
    rw [← Real.rpow_add hL, Real.sqrt_eq_rpow]; norm_num
  unfold runtimeRate rate
  rw [heq]
  field_simp

/-- The bound includes leaves smaller than the ambient universe. Here we use
monotonicity of the actual upstream runtime scale to cover them analytically. -/
theorem eventually_leaf_bound :
    ∀ᶠ n : ℕ in atTop, ∀ m p : ℕ,
      (p : ℝ) ≤ 32 * n * (logSize n) ^ (3/5 : ℝ) →
      m ≤ 6 * n + 4 * Nat.sqrt (n*p) →
      satExponent m ≤ 120 * (n : ℝ) * rate n := by
  filter_upwards [sparse_logSize_le 30 (by norm_num),
    logSize_tendsto_atTop.eventually (eventually_ge_atTop 2)] with n hlog hn m p hp hm
  have hL : 1 ≤ logSize n := by linarith
  have hmax : max n m ≤ 6 * n + 4 * Nat.sqrt (n*p) := by omega
  have hv := variables_le n p (max n m) hL hp hmax
  have h38 : (logSize n) ^ (3/10 : ℝ) ≤ (logSize n) ^ (3/8 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hL (by norm_num)
  have hsize : ((max n m : ℕ) : ℝ) ≤ sparseSizeBound 30 n :=
    hv.trans (mul_le_mul_of_nonneg_left h38 (by positivity))
  have hrate := runtimeRate_le hn (le_max_left n m) (hlog _ hsize)
  have hnon : 0 ≤ runtimeRate n := by unfold runtimeRate; positivity
  calc
    satExponent m ≤ satExponent (max n m) := by
      rw [← SATRuntimeEnvelope.runtimeScale_eq_satExponent,
        ← SATRuntimeEnvelope.runtimeScale_eq_satExponent]
      exact SqrtLog.Asymptotic.runtimeScale_mono (le_max_right n m)
    _ ≤ (30 * n * (logSize n) ^ (3/10 : ℝ)) * (4 * runtimeRate n) :=
      mul_le_mul hv hrate (by unfold runtimeRate; positivity) (by positivity)
    _ = _ := by
      rw [← inflation_cancellation n (by linarith)]
      ring

theorem rate_tendsto_zero : Tendsto rate atTop (𝓝 0) := by
  change Tendsto (fun n => (Real.log (logSize n))^2 / (logSize n) ^ (1/5 : ℝ)) atTop (𝓝 0)
  simpa only [Function.comp_def, Real.rpow_two] using
    (isLittleO_log_rpow_rpow_atTop (s := (1/5 : ℝ)) 2 (by norm_num)).tendsto_div_nhds_zero.comp
      logSize_tendsto_atTop

/-- The new exponent is little-o of the earlier eighth-root analytic envelope. -/
theorem rate_isLittleO_eighth : rate =o[atTop] composedRate := by
  have he := (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 3/40)).comp logSize_tendsto_atTop
  have h := ((isLittleO_one_iff ℝ).mpr he).mul_isBigO (isBigO_refl composedRate atTop)
  convert h using 1
  · ext n
    have hL : 0 < logSize n := SqrtLog.Statement.log_shift_pos n
    unfold rate composedRate
    rw [show (1/5 : ℝ) = 3/40 + 1/8 by norm_num, Real.rpow_add hL]
    change _ = logSize n ^ (-(3/40 : ℝ)) * _
    rw [Real.rpow_neg hL.le]
    ring
  · simp

end Sudoku.Frontier.LeafRate
