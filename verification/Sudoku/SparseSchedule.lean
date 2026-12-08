import Sudoku.MeasurementBudget
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics

/-!
# Analytic budgets after decision sparsification

These explicit envelopes describe the sparse, polylogarithmic-incidence
regime. They establish vanishing normalized costs and compatibility of a
polylogarithmic incidence bound with a linear universe size. They do not
construct the integer interpolation parameters or the decision sparsifier.
-/

namespace Sudoku.SparseSchedule

open Filter Asymptotics
open scoped Topology

/-- A fixed shift keeps all displayed logarithms defined at small sizes. -/
noncomputable def logSize (n : ℕ) : ℝ := Real.log ((n : ℝ) + 16)

/-- Envelope for the replacement degree divided by the number of nodes. -/
noncomputable def degreeRatio (n : ℕ) : ℝ :=
  Real.log (logSize n) / Real.sqrt (logSize n)

/-- The normalized exponent after charging the Taylor/entropy factor. -/
noncomputable def runtimeRate (n : ℕ) : ℝ :=
  (Real.log (logSize n)) ^ 2 / Real.sqrt (logSize n)

noncomputable def localRate (n : ℕ) : ℝ := (Real.sqrt (logSize n))⁻¹
noncomputable def measurementRate (n : ℕ) : ℝ := (logSize n)⁻¹
noncomputable def heavyRate (n : ℕ) : ℝ := (logSize n)⁻¹ ^ 2
noncomputable def sparsifierRate (n : ℕ) : ℝ := Real.log (logSize n) / logSize n

theorem shifted_size_tendsto_atTop :
    Tendsto (fun n : ℕ => (n : ℝ) + 16) atTop atTop :=
  tendsto_atTop_add_const_right atTop 16 tendsto_natCast_atTop_atTop

theorem logSize_tendsto_atTop : Tendsto logSize atTop atTop :=
  Real.tendsto_log_atTop.comp shifted_size_tendsto_atTop

/-- With polylogarithmic maximum incidence the proposed degree ratio vanishes. -/
theorem degreeRatio_tendsto_zero : Tendsto degreeRatio atTop (𝓝 0) := by
  change Tendsto (fun n => Real.log (logSize n) / Real.sqrt (logSize n)) atTop (𝓝 0)
  simpa only [degreeRatio, Function.comp_def, ← Real.sqrt_eq_rpow] using
    (isLittleO_log_rpow_atTop (r := (1 / 2 : ℝ)) (by norm_num)).tendsto_div_nhds_zero.comp
      logSize_tendsto_atTop

/-- The additional entropy logarithm still gives a sublinear exponent. -/
theorem runtimeRate_tendsto_zero : Tendsto runtimeRate atTop (𝓝 0) := by
  change Tendsto (fun n => (Real.log (logSize n)) ^ 2 / Real.sqrt (logSize n)) atTop (𝓝 0)
  simpa only [runtimeRate, Function.comp_def, Real.rpow_two, ← Real.sqrt_eq_rpow] using
    (isLittleO_log_rpow_rpow_atTop (s := (1 / 2 : ℝ)) 2 (by norm_num)).tendsto_div_nhds_zero.comp
      logSize_tendsto_atTop

theorem localRate_tendsto_zero : Tendsto localRate atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp logSize_tendsto_atTop)

theorem measurementRate_tendsto_zero : Tendsto measurementRate atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp logSize_tendsto_atTop

theorem heavyRate_tendsto_zero : Tendsto heavyRate atTop (𝓝 0) := by
  change Tendsto (fun n => (logSize n)⁻¹ ^ 2) atTop (𝓝 0)
  simpa only [heavyRate, measurementRate, zero_pow (by decide : 2 ≠ 0)] using
    measurementRate_tendsto_zero.pow 2

theorem sparsifierRate_tendsto_zero : Tendsto sparsifierRate atTop (𝓝 0) :=
  Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp logSize_tendsto_atTop

/-- Each fixed sum of the explicitly budgeted normalized costs still vanishes. -/
theorem combinedRate_tendsto_zero (C₁ C₂ C₃ C₄ C₅ : ℝ) :
    Tendsto (fun n => C₁ * runtimeRate n + C₂ * localRate n +
      C₃ * measurementRate n + C₄ * heavyRate n + C₅ * sparsifierRate n)
      atTop (𝓝 0) := by
  simpa only [mul_zero, add_zero] using
    ((((runtimeRate_tendsto_zero.const_mul C₁).add
      (localRate_tendsto_zero.const_mul C₂)).add
      (measurementRate_tendsto_zero.const_mul C₃)).add
      (heavyRate_tendsto_zero.const_mul C₄)).add
      (sparsifierRate_tendsto_zero.const_mul C₅)

/-- Multiplication by universe size turns a vanishing rate into an `o(n)`
exponent. This is an analytic envelope, not a running-time proof by itself. -/
theorem runtime_exponent_isLittleO :
    (fun n : ℕ => (n : ℝ) * runtimeRate n) =o[atTop] (fun n : ℕ => (n : ℝ)) := by
  simpa only [one_mul, mul_one, mul_comm] using
    ((isLittleO_one_iff ℝ).mpr runtimeRate_tendsto_zero).mul_isBigO
      (isBigO_refl (fun n : ℕ => (n : ℝ)) atTop)

/-- Any fixed power of the logarithm is negligible compared with universe
size. In particular a `log^5 n` incidence bound has square `o(n)`. -/
theorem polylog_div_size_tendsto_zero (k : ℕ) :
    Tendsto (fun n : ℕ => (logSize n) ^ k / (n : ℝ)) atTop (𝓝 0) := by
  have hshift : Tendsto (fun n : ℕ =>
      (logSize n) ^ k / ((n : ℝ) + 16)) atTop (𝓝 0) := by
    simpa only [logSize, Function.comp_def, Real.rpow_natCast, Real.rpow_one] using
      (isLittleO_log_rpow_rpow_atTop (s := (1 : ℝ)) (k : ℝ) zero_lt_one).tendsto_div_nhds_zero.comp
        shifted_size_tendsto_atTop
  have hscale : Tendsto (fun n : ℕ => ((n : ℝ) + 16) / (n : ℝ)) atTop (𝓝 1) := by
    simpa only [one_mul, zero_add, add_zero, div_one, add_comm] using
      (tendsto_add_mul_div_add_mul_atTop_nhds (𝕜 := ℝ) 16 0 1
        (d := 1) one_ne_zero)
  have h := hshift.mul hscale
  simp only [zero_mul] at h
  convert h using 1
  ext n
  have hn : (n : ℝ) + 16 ≠ 0 := by positivity
  exact (div_mul_div_cancel₀ hn).symm

/-- The necessary `32*Delta² <= n` budget no longer obstructs a fixed
polylogarithmic incidence envelope after sparsification and heavy splitting. -/
theorem polylog_incidence_necessary_budget (C : ℝ) :
    ∀ᶠ n : ℕ in atTop, 32 * (C * (logSize n) ^ 5) ^ 2 ≤ (n : ℝ) := by
  have h : Tendsto (fun n : ℕ =>
      32 * (C * (logSize n) ^ 5) ^ 2 / (n : ℝ)) atTop (𝓝 0) := by
    have ht := (polylog_div_size_tendsto_zero 10).const_mul (32 * C ^ 2)
    simp only [mul_zero] at ht
    convert ht using 1
    ext n
    ring
  filter_upwards [h.eventually_lt_const zero_lt_one,
    eventually_gt_atTop (0 : ℕ)] with n hn hnpos
  have hpos : (0 : ℝ) < n := Nat.cast_pos.mpr hnpos
  exact ((div_lt_one hpos).mp hn).le

/-- Passing from the `4*b^4` requirement universe to `b^4` cells changes only
a fixed constant in the normalized runtime envelope. -/
theorem sudoku_runtime_exponent_isLittleO_cells :
    (fun b : ℕ => (4 * (b : ℝ) ^ 4) * runtimeRate (4 * b ^ 4)) =o[atTop]
      (fun b : ℕ => (b : ℝ) ^ 4) := by
  have hp : Tendsto (fun b : ℕ => b ^ 4) atTop atTop :=
    tendsto_pow_atTop (by decide : 4 ≠ 0)
  have hsize : Tendsto (fun b : ℕ => 4 * b ^ 4) atTop atTop :=
    tendsto_atTop_mono (fun b => by omega) hp
  have hr := runtimeRate_tendsto_zero.comp hsize
  have hsmall := ((isLittleO_one_iff ℝ).mpr hr).mul_isBigO
    (isBigO_refl (fun b : ℕ => (b : ℝ) ^ 4) atTop)
  simpa only [Function.comp_def, one_mul, mul_one, mul_comm, mul_left_comm, mul_assoc] using
    hsmall.const_mul_left 4

/-- Polynomial search and encoding overheads have only a logarithmic cost,
which is negligible compared with the number of Sudoku cells. -/
theorem log_succ_isLittleO_cells :
    (fun b : ℕ => Real.log ((b : ℝ) + 1)) =o[atTop]
      (fun b : ℕ => (b : ℝ) ^ 4) := by
  have hlog : (fun b : ℕ => Real.log ((b : ℝ) + 1)) =o[atTop]
      (fun b : ℕ => (b : ℝ)) := by
    apply (isLittleO_iff_tendsto (fun b hb => by simp [hb])).mpr
    exact MeasurementBudget.tendsto_log_succ_div
  have hpow : (fun b : ℕ => (b : ℝ)) =o[atTop]
      (fun b : ℕ => (b : ℝ) ^ 4) := by
    simpa only [Function.comp_def, pow_one] using
      (isLittleO_pow_pow_atTop_of_lt (by decide : 1 < 4)).comp_tendsto
        (tendsto_natCast_atTop_atTop (R := ℝ))
  exact hlog.trans hpow

/-- Multiplying the runtime envelope by any fixed polynomial in block side
preserves its subexponential exponent in cells. This also absorbs a polynomial
number of decision calls, provided a decision backend is supplied separately. -/
theorem sudoku_runtime_with_search_overhead_isLittleO_cells (C D : ℝ) :
    (fun b : ℕ => C * ((4 * (b : ℝ) ^ 4) * runtimeRate (4 * b ^ 4)) +
      D * Real.log ((b : ℝ) + 1)) =o[atTop] (fun b : ℕ => (b : ℝ) ^ 4) :=
  (sudoku_runtime_exponent_isLittleO_cells.const_mul_left C).add
    (log_succ_isLittleO_cells.const_mul_left D)

end Sudoku.SparseSchedule
