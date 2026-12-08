import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

/-!
# Budgets for prospective Sudoku marginal measurements

These resource lemmas concern the cost of enumerating measurement values and
local Boolean assignments. They do not assert that any proposed marginal
measurements suffice for the upstream replacement identities.
-/

namespace Sudoku.MeasurementBudget

open Filter
open scoped Topology

/-- Four families of `b³` measurements, each with values in `0,…,b`. -/
def summaryTupleCount (b : ℕ) : ℕ := (b + 1) ^ (4 * b ^ 3)

/-- A fixed number of families of `b³` measurements, each taking `b+1` values. -/
def measurementTupleBound (C b : ℕ) : ℕ := (b + 1) ^ (C * b ^ 3)

/-- The exact logarithmic enumeration budget. -/
theorem log_summaryTupleCount (b : ℕ) :
    Real.log (summaryTupleCount b : ℝ) =
      4 * (b : ℝ) ^ 3 * Real.log ((b : ℝ) + 1) := by
  simp [summaryTupleCount, Real.log_pow]

/-- A fixed additive shift does not change the sublinear logarithmic scale. -/
theorem tendsto_log_succ_div :
    Tendsto (fun b : ℕ => Real.log ((b : ℝ) + 1) / (b : ℝ)) atTop (𝓝 0) := by
  have hlog : Tendsto (fun b : ℕ => Real.log (b : ℝ) / (b : ℝ)) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
  have hdiff : Tendsto (fun b : ℕ =>
      (Real.log ((b : ℝ) + 1) - Real.log (b : ℝ)) * (b : ℝ)⁻¹)
      atTop (𝓝 0) := by
    simpa using Real.tendsto_log_nat_add_one_sub_log.mul
      (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ))
  have h := hdiff.add hlog
  simp only [add_zero] at h
  convert h using 1
  ext b
  simp only [div_eq_mul_inv]
  ring

private theorem cube_div_fourth (x : ℝ) : x ^ 3 / x ^ 4 = x⁻¹ := by
  by_cases hx : x = 0
  · simp [hx]
  · field_simp

/-- Any fixed constant number of these measurement families has a
subexponential enumeration budget relative to `b⁴` cells. -/
theorem measurement_log_div_cells_tendsto_zero (C : ℕ) :
    Tendsto (fun b : ℕ =>
      Real.log (measurementTupleBound C b : ℝ) / (b : ℝ) ^ 4)
      atTop (𝓝 0) := by
  have h := tendsto_log_succ_div.const_mul (C : ℝ)
  simp only [mul_zero] at h
  convert h using 1
  ext b
  simp only [measurementTupleBound, Nat.cast_pow, Real.log_pow,
    Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  by_cases hb : (b : ℝ) = 0
  · simp [hb]
  · field_simp

/-- A smaller finite output family inherits any established logarithmic
enumeration bound. Empty output families are also allowed. -/
theorem log_div_cells_tendsto_zero_of_le (count bound : ℕ → ℕ)
    (hbound : ∀ b, count b ≤ bound b)
    (hlimit : Tendsto (fun b : ℕ => Real.log (bound b : ℝ) / (b : ℝ) ^ 4)
      atTop (𝓝 0)) :
    Tendsto (fun b : ℕ => Real.log (count b : ℝ) / (b : ℝ) ^ 4)
      atTop (𝓝 0) := by
  apply squeeze_zero
    (fun b => div_nonneg (Real.log_natCast_nonneg _) (by positivity)) ?_ hlimit
  intro b
  apply div_le_div_of_nonneg_right ?_ (by positivity)
  by_cases hzero : count b = 0
  · simpa [hzero] using Real.log_natCast_nonneg (bound b)
  · exact Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero hzero)
      (by exact_mod_cast hbound b)

/-- The version directly usable for a bounded set of measurement outputs. -/
theorem bounded_measurement_log_div_cells_tendsto_zero (C : ℕ) (count : ℕ → ℕ)
    (hbound : ∀ b, count b ≤ measurementTupleBound C b) :
    Tendsto (fun b : ℕ => Real.log (count b : ℝ) / (b : ℝ) ^ 4)
      atTop (𝓝 0) :=
  log_div_cells_tendsto_zero_of_le count (measurementTupleBound C) hbound
    (measurement_log_div_cells_tendsto_zero C)

/-- Polynomial-size ranges are absorbed into another fixed constant. This
covers `C*b³` summaries with at most `(b+1)^K` values apiece. -/
theorem polynomial_range_log_div_cells_tendsto_zero (C K : ℕ) :
    Tendsto (fun b : ℕ =>
      Real.log (((b + 1) ^ K) ^ (C * b ^ 3) : ℝ) / (b : ℝ) ^ 4)
      atTop (𝓝 0) := by
  simpa only [measurementTupleBound, Nat.cast_pow, Nat.cast_add, Nat.cast_one,
    ← pow_mul, mul_left_comm K C, mul_assoc] using
    measurement_log_div_cells_tendsto_zero (C * K)

/-- The logarithm of the number of these summaries is `o(b⁴)`, the number of
cells in a Sudoku board of block side `b`. -/
theorem summary_log_div_cells_tendsto_zero :
    Tendsto (fun b : ℕ => Real.log (summaryTupleCount b : ℝ) / (b : ℝ) ^ 4)
      atTop (𝓝 0) := by
  have h := tendsto_log_succ_div.const_mul (4 : ℝ)
  simp only [mul_zero] at h
  convert h using 1
  ext b
  rw [log_summaryTupleCount]
  by_cases hb : (b : ℝ) = 0
  · simp [hb]
  · field_simp

/-- Grouping by one block coordinate leaves `b³` coordinates per group;
this is a vanishing fraction of the `b⁴` cells. -/
theorem local_group_div_cells_tendsto_zero :
    Tendsto (fun b : ℕ => (b : ℝ) ^ 3 / (b : ℝ) ^ 4) atTop (𝓝 0) := by
  simpa only [cube_div_fourth] using
    (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ))

/-- Enumerating all Boolean assignments in one such group also has a
logarithmic cost negligible compared with the number of cells. -/
theorem local_boolean_log_div_cells_tendsto_zero :
    Tendsto (fun b : ℕ => Real.log ((2 : ℝ) ^ (b ^ 3)) / (b : ℝ) ^ 4)
      atTop (𝓝 0) := by
  have h := local_group_div_cells_tendsto_zero.mul_const (Real.log 2)
  simp only [zero_mul] at h
  convert h using 1
  ext b
  simp only [Real.log_pow, Nat.cast_pow]
  ring

/-- The same logarithmic saving remains available after a square-root number
of groups is introduced. -/
theorem tendsto_log_succ_div_sqrt :
    Tendsto (fun b : ℕ => Real.log ((b : ℝ) + 1) / Real.sqrt (b : ℝ))
      atTop (𝓝 0) := by
  have hlog : Tendsto (fun b : ℕ => Real.log (b : ℝ) / Real.sqrt (b : ℝ))
      atTop (𝓝 0) := by
    simpa only [Function.comp_def, ← Real.sqrt_eq_rpow] using
      (isLittleO_log_rpow_atTop (r := (1 / 2 : ℝ)) (by norm_num)).tendsto_div_nhds_zero.comp
        (tendsto_natCast_atTop_atTop (R := ℝ))
  have hinv : Tendsto (fun b : ℕ => (Real.sqrt (b : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp
      (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have hdiff := Real.tendsto_log_nat_add_one_sub_log.mul hinv
  simp only [mul_zero] at hdiff
  have h := hdiff.add hlog
  simp only [add_zero] at h
  convert h using 1
  ext b
  simp only [div_eq_mul_inv]
  ring

/-- Fixing each summary separately in each of `sqrt(b)` groups multiplies
the number of scalar summaries by `sqrt(b)`. -/
def groupedMeasurementTupleBound (C b : ℕ) : ℕ :=
  (b + 1) ^ (C * b ^ 3 * Nat.sqrt b)

theorem grouped_measurement_log_div_cells_le (C b : ℕ) :
    Real.log (groupedMeasurementTupleBound C b : ℝ) / (b : ℝ) ^ 4 ≤
      (C : ℝ) * (Real.log ((b : ℝ) + 1) / Real.sqrt (b : ℝ)) := by
  have hlog : 0 ≤ Real.log ((b : ℝ) + 1) :=
    Real.log_nonneg (by have := Nat.cast_nonneg (α := ℝ) b; linarith)
  calc
    _ = ((C : ℝ) * Real.log ((b : ℝ) + 1)) * (Nat.sqrt b : ℝ) / (b : ℝ) := by
      simp only [groupedMeasurementTupleBound, Nat.cast_pow, Real.log_pow,
        Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      by_cases hb : (b : ℝ) = 0
      · simp [hb]
      · field_simp
    _ ≤ ((C : ℝ) * Real.log ((b : ℝ) + 1)) * Real.sqrt (b : ℝ) / (b : ℝ) := by
      apply div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg b)
      exact mul_le_mul_of_nonneg_left Real.nat_sqrt_le_real_sqrt (by positivity)
    _ = _ := by
      rw [mul_div_assoc, Real.sqrt_div_self]
      ring

/-- Accounting for a separate measurement tuple in every one of `sqrt(b)`
groups still costs `exp(o(b⁴))`. This is a budget, not a separation theorem. -/
theorem grouped_measurement_log_div_cells_tendsto_zero (C : ℕ) :
    Tendsto (fun b : ℕ =>
      Real.log (groupedMeasurementTupleBound C b : ℝ) / (b : ℝ) ^ 4)
      atTop (𝓝 0) := by
  apply squeeze_zero
    (fun b => div_nonneg (Real.log_natCast_nonneg _) (by positivity))
    (grouped_measurement_log_div_cells_le C)
  simpa only [mul_zero] using tendsto_log_succ_div_sqrt.const_mul (C : ℝ)

/-- A prospective balanced local group of at most `C*b³*sqrt(b)` Boolean
coordinates occupies a vanishing fraction of the board's `b⁴` cells. -/
theorem grouped_local_div_cells_tendsto_zero (C : ℕ) :
    Tendsto (fun b : ℕ =>
      ((C * b ^ 3 * Nat.sqrt b : ℕ) : ℝ) / (b : ℝ) ^ 4)
      atTop (𝓝 0) := by
  have hinv : Tendsto (fun b : ℕ => (Real.sqrt (b : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp
      (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  apply squeeze_zero (fun b => by positivity)
    (g := fun b : ℕ => (C : ℝ) * (Real.sqrt (b : ℝ))⁻¹) ?_
    (by simpa only [mul_zero] using hinv.const_mul (C : ℝ))
  intro b
  calc
    _ = (C : ℝ) * (Nat.sqrt b : ℝ) / (b : ℝ) := by
      push_cast
      by_cases hb : (b : ℝ) = 0
      · simp [hb]
      · field_simp
    _ ≤ (C : ℝ) * Real.sqrt (b : ℝ) / (b : ℝ) := by
      apply div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg b)
      exact mul_le_mul_of_nonneg_left Real.nat_sqrt_le_real_sqrt (Nat.cast_nonneg C)
    _ = _ := by rw [mul_div_assoc, Real.sqrt_div_self]

end Sudoku.MeasurementBudget
