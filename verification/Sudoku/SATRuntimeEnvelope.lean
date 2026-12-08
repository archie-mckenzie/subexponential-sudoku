import OAI.Algorithms.SubexponentialSAT.SqrtLog.StatementScale
import OAI.Algorithms.SubexponentialSAT.Encoding
import Sudoku.SparsifierRuntime

/-!
# The upstream SAT cost envelope on sparse encoded formulas

The analytic exponent used for Sudoku is identified with the exact upstream
SAT runtime definition. Formula encoding lengths are bounded using the actual
binary encoding. These are numerical consequences of formula-size bounds;
no machine existence theorem or preprocessing runtime is asserted here.
-/

namespace Sudoku.SATRuntimeEnvelope

open OAI.Algorithms.SubexponentialSAT
open SparsifierRuntime
open Filter Asymptotics
open scoped Topology

theorem runtimeScale_eq_satExponent (n : ℕ) :
    SqrtLog.Statement.runtimeScale n = satExponent n := by
  unfold SqrtLog.Statement.runtimeScale satExponent SparseSchedule.runtimeRate
    SparseSchedule.logSize
  ring

/-- The actual unary-field binary serialization of a sparse width-three
formula has polynomial length, including the variable-count header. -/
theorem formulaBitLength_le (n : ℕ) (F : SAT.CNF (Fin n))
    (hwidth : SAT.WidthAtMost 3 F) (hcard : F.card ≤ 4 * n) :
    Encoding.formulaBitLength F + 1 ≤ 128 * (n + 1) ^ 2 := by
  have h := Encoding.formulaBitLength_upper F hwidth
  have hp := Nat.mul_le_mul_left (4 + (8 * n + 8) * 3) hcard
  nlinarith

/-- Explicitly separate the polynomial encoding cost and exponential SAT
scale, with constants independent of the particular input formula. -/
theorem runtimeBound_le (C A : ℝ) (hC : 0 ≤ C) (d n : ℕ)
    (F : SAT.CNF (Fin n)) (hwidth : SAT.WidthAtMost 3 F)
    (hcard : F.card ≤ 4 * n) :
    SqrtLog.Statement.runtimeBound C A d (Encoding.formulaBitLength F) n ≤
      C * 128 ^ d * ((n : ℝ) + 1) ^ (2 * d) *
        Real.exp ((A * Real.log 2) * satExponent n) := by
  have hbits : (Encoding.formulaBitLength F : ℝ) + 1 ≤
      128 * ((n : ℝ) + 1) ^ 2 := by
    exact_mod_cast formulaBitLength_le n F hwidth hcard
  have hp := pow_le_pow_left₀
    (by positivity : (0 : ℝ) ≤ (Encoding.formulaBitLength F : ℝ) + 1) hbits d
  have he : (2 : ℝ) ^ (A * SqrtLog.Statement.runtimeScale n) =
      Real.exp ((A * Real.log 2) * satExponent n) := by
    rw [runtimeScale_eq_satExponent, Real.rpow_def_of_pos (by norm_num)]
    congr 1
    ring
  unfold SqrtLog.Statement.runtimeBound
  rw [he]
  calc
    _ ≤ C * (128 * ((n : ℝ) + 1) ^ 2) ^ d *
        Real.exp ((A * Real.log 2) * satExponent n) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp hC) (by positivity)
    _ = _ := by rw [mul_pow, ← pow_mul]; ring

/-- The per-formula envelope obtained from the exact upstream definition. -/
noncomputable def envelope (C A : ℝ) (d n : ℕ) : ℝ :=
  C * 128 ^ d * ((n : ℝ) + 1) ^ (2 * d) *
    Real.exp ((A * Real.log 2) * satExponent n)

theorem log_envelope (C A : ℝ) (hC : 0 < C) (d n : ℕ) :
    Real.log (envelope C A d n) = Real.log C + (d : ℝ) * Real.log 128 +
      (2 * (d : ℝ)) * Real.log ((n : ℝ) + 1) +
      (A * Real.log 2) * satExponent n := by
  unfold envelope
  rw [Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity),
    Real.log_mul (ne_of_gt hC) (by positivity), Real.log_exp,
    Real.log_pow, Real.log_pow]
  push_cast
  ring

/-- The logarithm of the polynomial SAT overhead remains negligible after
the sparse increase in variable count. -/
theorem sparse_log_succ_isLittleO (C : ℝ) (hC : 0 ≤ C) (m : ℕ → ℕ)
    (hsize : ∀ᶠ n in atTop, n ≤ m n ∧ (m n : ℝ) ≤ sparseSizeBound C n) :
    (fun n => Real.log ((m n : ℝ) + 1)) =o[atTop] (fun n : ℕ => (n : ℝ)) := by
  have hO : (fun n => Real.log ((m n : ℝ) + 1)) =O[atTop]
      (fun n => 2 * SparseSchedule.logSize n) := by
    apply IsBigO.of_norm_eventuallyLE
    filter_upwards [sparse_logSize_le C hC, hsize] with n hn hs
    have hnonneg : 0 ≤ Real.log ((m n : ℝ) + 1) := Real.log_nonneg (by
      have := Nat.cast_nonneg (α := ℝ) (m n)
      linarith)
    rw [Real.norm_eq_abs, abs_of_nonneg hnonneg]
    exact (Real.log_le_log (by positivity : (0 : ℝ) < (m n : ℝ) + 1)
      (by linarith : (m n : ℝ) + 1 ≤ (m n : ℝ) + 16)).trans (hn (m n) hs.2)
  apply hO.trans_isLittleO
  simpa only [zero_mul, zero_add] using
    combined_exponent_isLittleO C hC m hsize 0 0 2

/-- The complete upstream SAT envelope, including its polynomial input
factor, is subexponential in the original universe under the sparse size
hypothesis. This establishes no preprocessing or SAT-machine existence. -/
theorem envelope_subexponential (K : ℝ) (hK : 0 ≤ K) (m : ℕ → ℕ)
    (hsize : ∀ᶠ n in atTop, n ≤ m n ∧ (m n : ℝ) ≤ sparseSizeBound K n)
    (C A : ℝ) (hC : 0 < C) (d : ℕ) :
    (fun n => Real.log (envelope C A d (m n))) =o[atTop]
      (fun n : ℕ => (n : ℝ)) := by
  have hc : (fun _n : ℕ => Real.log C + (d : ℝ) * Real.log 128) =o[atTop]
      (fun n : ℕ => (n : ℝ)) := by
    simpa only [Function.comp_def, Function.id_def] using
      (isLittleO_const_id_atTop (Real.log C + (d : ℝ) * Real.log 128)).comp_tendsto
        (tendsto_natCast_atTop_atTop (R := ℝ))
  simpa only [log_envelope C A hC d] using
    (hc.add ((sparse_log_succ_isLittleO K hK m hsize).const_mul_left (2 * (d : ℝ)))).add
      ((sparse_satExponent_isLittleO K hK m hsize).const_mul_left (A * Real.log 2))

end Sudoku.SATRuntimeEnvelope
