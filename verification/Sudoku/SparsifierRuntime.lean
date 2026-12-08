import Sudoku.SparseSchedule

/-!
# Runtime composition for a four-Set Cover container reduction

At the parameter choice `ell ≈ n / log(n)^(1/8)`, a width-four
container has `O(n * log(n)^(3/8))` sets. A linear-size Boolean encoding
can therefore be passed to a SAT backend with normalized exponent
`(log log m)^2 / sqrt(log m)`. This file proves the resulting exponent
is `o(n)`, including fingerprint enumeration and polynomial overhead.

These are bounds on explicit real-valued expressions. The hypotheses
about container sizes and the costs of an implementation remain visible;
no decision algorithm or running-time axiom is introduced here.
-/

namespace Sudoku.SparsifierRuntime

open Filter Asymptotics
open scoped Topology
open SparseSchedule

/-- The exponent rate from enumerating the fingerprints. -/
noncomputable def fingerprintRate (n : ℕ) : ℝ :=
  Real.log (logSize n) / (logSize n) ^ (1 / 8 : ℝ)

/-- The exponent rate after the linear Boolean encoding and SAT call. -/
noncomputable def composedRate (n : ℕ) : ℝ :=
  (Real.log (logSize n)) ^ 2 / (logSize n) ^ (1 / 8 : ℝ)

/-- The size envelope for the encoded sparse instance. -/
noncomputable def sparseSizeBound (C : ℝ) (n : ℕ) : ℝ :=
  C * (n : ℝ) * (logSize n) ^ (3 / 8 : ℝ)

/-- Exponential part of the weaker square-root-log SAT bound. -/
noncomputable def satExponent (m : ℕ) : ℝ := (m : ℝ) * runtimeRate m

theorem fingerprintRate_tendsto_zero : Tendsto fingerprintRate atTop (𝓝 0) := by
  change Tendsto (fun n => Real.log (logSize n) / (logSize n) ^ (1 / 8 : ℝ)) atTop (𝓝 0)
  simpa only [fingerprintRate, Function.comp_def] using
    (isLittleO_log_rpow_atTop (r := (1 / 8 : ℝ)) (by norm_num)).tendsto_div_nhds_zero.comp
      logSize_tendsto_atTop

theorem composedRate_tendsto_zero : Tendsto composedRate atTop (𝓝 0) := by
  change Tendsto (fun n => (Real.log (logSize n)) ^ 2 / (logSize n) ^ (1 / 8 : ℝ)) atTop (𝓝 0)
  simpa only [composedRate, Function.comp_def, Real.rpow_two] using
    (isLittleO_log_rpow_rpow_atTop (s := (1 / 8 : ℝ)) 2 (by norm_num)).tendsto_div_nhds_zero.comp
      logSize_tendsto_atTop

/-- The `3/8` size loss leaves a positive `1/8` logarithmic saving. -/
theorem inflation_cancellation (n : ℕ) :
    (logSize n) ^ (3 / 8 : ℝ) * runtimeRate n = composedRate n := by
  have hpos : 0 < logSize n := by
    apply Real.log_pos
    have := Nat.cast_nonneg (α := ℝ) n
    linarith
  have hpow : (logSize n) ^ (3 / 8 : ℝ) * (logSize n) ^ (1 / 8 : ℝ) =
      Real.sqrt (logSize n) := by
    rw [← Real.rpow_add hpos]
    norm_num
    rw [Real.sqrt_eq_rpow]
  unfold runtimeRate composedRate
  have hroot : Real.sqrt (logSize n) ≠ 0 := ne_of_gt (Real.sqrt_pos.2 hpos)
  have hsmall : (logSize n) ^ (1 / 8 : ℝ) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hpos _)
  field_simp
  nlinarith [hpow]

/-- A sparse size envelope gives a quadratic bound on the shifted instance
size, eventually. This elementary estimate controls both nested logarithms. -/
theorem sparse_shift_le_square (C : ℝ) (hC : 0 ≤ C) :
    ∀ᶠ n : ℕ in atTop, ∀ m : ℕ, (m : ℝ) ≤ sparseSizeBound C n →
      (m : ℝ) + 16 ≤ ((n : ℝ) + 16) ^ 2 := by
  have hratio := (polylog_div_size_tendsto_zero 1).const_mul C
  simp only [pow_one, mul_zero] at hratio
  filter_upwards [hratio.eventually_lt_const zero_lt_one,
    logSize_tendsto_atTop.eventually (eventually_ge_atTop 1),
    eventually_gt_atTop (0 : ℕ)] with n hn hlog hnpos m hm
  have hnreal : (0 : ℝ) < n := Nat.cast_pos.mpr hnpos
  have hClog : C * logSize n ≤ (n : ℝ) := by
    rw [← mul_div_assoc] at hn
    exact ((div_lt_one hnreal).mp hn).le
  have hrpow : (logSize n) ^ (3 / 8 : ℝ) ≤ logSize n := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le hlog (by norm_num : (3 / 8 : ℝ) ≤ 1)
  have hsize : sparseSizeBound C n ≤ (n : ℝ) ^ 2 := by
    unfold sparseSizeBound
    calc
      C * (n : ℝ) * (logSize n) ^ (3 / 8 : ℝ) ≤ C * (n : ℝ) * logSize n :=
        mul_le_mul_of_nonneg_left hrpow (mul_nonneg hC hnreal.le)
      _ ≤ (n : ℝ) ^ 2 := by nlinarith
  have := hm.trans hsize
  nlinarith

theorem sparse_logSize_le (C : ℝ) (hC : 0 ≤ C) :
    ∀ᶠ n : ℕ in atTop, ∀ m : ℕ, (m : ℝ) ≤ sparseSizeBound C n →
      logSize m ≤ 2 * logSize n := by
  filter_upwards [sparse_shift_le_square C hC] with n hn m hm
  have h := Real.log_le_log (by positivity : (0 : ℝ) < (m : ℝ) + 16) (hn m hm)
  simpa only [logSize, Real.log_pow, Nat.cast_ofNat] using h

/-- Pointwise comparison of the SAT exponent after a sparse encoding.
The lower bound `n ≤ m` can be arranged by unused dummy Boolean variables. -/
theorem satExponent_le_of_sparse (C : ℝ) (_hC : 0 ≤ C) (n m : ℕ)
    (hbase : 2 ≤ logSize n) (hnm : n ≤ m)
    (hsize : (m : ℝ) ≤ sparseSizeBound C n)
    (hlog : logSize m ≤ 2 * logSize n) :
    satExponent m ≤ 4 * C * (n : ℝ) * composedRate n := by
  have hLn : 0 < logSize n := by linarith
  have hLnm : logSize n ≤ logSize m := by
    apply Real.log_le_log (by positivity)
    exact_mod_cast Nat.add_le_add_right hnm 16
  have hLm : 0 < logSize m := hLn.trans_le hLnm
  have hlln : 0 ≤ Real.log (logSize n) := Real.log_nonneg (by linarith)
  have hllm : 0 ≤ Real.log (logSize m) := Real.log_nonneg (by linarith)
  have hll : Real.log (logSize m) ≤ 2 * Real.log (logSize n) := by
    calc
      Real.log (logSize m) ≤ Real.log (2 * logSize n) := Real.log_le_log hLm hlog
      _ = Real.log 2 + Real.log (logSize n) := Real.log_mul (by norm_num) (ne_of_gt hLn)
      _ ≤ 2 * Real.log (logSize n) := by
        have htwo := Real.log_le_log (by norm_num : (0 : ℝ) < 2) hbase
        linarith
  have hnum : (Real.log (logSize m)) ^ 2 ≤ 4 * (Real.log (logSize n)) ^ 2 := by
    nlinarith
  have hden : Real.sqrt (logSize n) ≤ Real.sqrt (logSize m) := Real.sqrt_le_sqrt hLnm
  have hrate : runtimeRate m ≤ 4 * runtimeRate n := by
    unfold runtimeRate
    calc
      (Real.log (logSize m)) ^ 2 / Real.sqrt (logSize m) ≤
          (4 * (Real.log (logSize n)) ^ 2) / Real.sqrt (logSize m) :=
        div_le_div_of_nonneg_right hnum (Real.sqrt_nonneg _)
      _ ≤ (4 * (Real.log (logSize n)) ^ 2) / Real.sqrt (logSize n) :=
        div_le_div_of_nonneg_left (by positivity) (Real.sqrt_pos.2 hLn) hden
      _ = _ := by ring
  have hratenonneg : 0 ≤ runtimeRate n := by unfold runtimeRate; positivity
  unfold satExponent
  calc
    (m : ℝ) * runtimeRate m ≤ (m : ℝ) * (4 * runtimeRate n) :=
      mul_le_mul_of_nonneg_left hrate (Nat.cast_nonneg m)
    _ ≤ sparseSizeBound C n * (4 * runtimeRate n) :=
      mul_le_mul_of_nonneg_right hsize (by positivity)
    _ = 4 * C * (n : ℝ) * composedRate n := by
      rw [← inflation_cancellation]
      unfold sparseSizeBound
      ring

/-- Uniform eventual SAT exponent bound for every padded sparse instance. -/
theorem eventually_satExponent_le (C : ℝ) (hC : 0 ≤ C) :
    ∀ᶠ n : ℕ in atTop, ∀ m : ℕ, n ≤ m →
      (m : ℝ) ≤ sparseSizeBound C n →
      satExponent m ≤ 4 * C * (n : ℝ) * composedRate n := by
  filter_upwards [sparse_logSize_le C hC,
    logSize_tendsto_atTop.eventually (eventually_ge_atTop 2)] with n hn hbase m hnm hsize
  exact satExponent_le_of_sparse C hC n m hbase hnm hsize (hn m hsize)

theorem composed_exponent_isLittleO :
    (fun n : ℕ => (n : ℝ) * composedRate n) =o[atTop] (fun n : ℕ => (n : ℝ)) := by
  simpa only [one_mul, mul_one, mul_comm] using
    ((isLittleO_one_iff ℝ).mpr composedRate_tendsto_zero).mul_isBigO
      (isBigO_refl (fun n : ℕ => (n : ℝ)) atTop)

theorem fingerprint_exponent_isLittleO :
    (fun n : ℕ => (n : ℝ) * fingerprintRate n) =o[atTop] (fun n : ℕ => (n : ℝ)) := by
  simpa only [one_mul, mul_one, mul_comm] using
    ((isLittleO_one_iff ℝ).mpr fingerprintRate_tendsto_zero).mul_isBigO
      (isBigO_refl (fun n : ℕ => (n : ℝ)) atTop)

/-- The exponent of a sparse SAT call is sublinear in the original universe,
not merely in the (larger) number of Boolean variables. -/
theorem sparse_satExponent_isLittleO (C : ℝ) (hC : 0 ≤ C) (m : ℕ → ℕ)
    (hsize : ∀ᶠ n in atTop, n ≤ m n ∧ (m n : ℝ) ≤ sparseSizeBound C n) :
    (fun n => satExponent (m n)) =o[atTop] (fun n : ℕ => (n : ℝ)) := by
  have hO : (fun n => satExponent (m n)) =O[atTop]
      (fun n : ℕ => 4 * C * (n : ℝ) * composedRate n) := by
    apply IsBigO.of_norm_eventuallyLE
    filter_upwards [eventually_satExponent_le C hC, hsize] with n hn hsize
    have hnonneg : 0 ≤ satExponent (m n) := by
      unfold satExponent runtimeRate
      positivity
    rw [Real.norm_eq_abs, abs_of_nonneg hnonneg]
    exact hn (m n) hsize.1 hsize.2
  exact hO.trans_isLittleO (by
    simpa only [mul_assoc] using composed_exponent_isLittleO.const_mul_left (4 * C))

/-- Fingerprints, encoded SAT calls, and polynomial overhead add in the
logarithm of a running-time bound. -/
theorem combined_exponent_isLittleO (C : ℝ) (hC : 0 ≤ C) (m : ℕ → ℕ)
    (hsize : ∀ᶠ n in atTop, n ≤ m n ∧ (m n : ℝ) ≤ sparseSizeBound C n)
    (A B D : ℝ) :
    (fun n : ℕ => A * ((n : ℝ) * fingerprintRate n) +
      B * satExponent (m n) + D * logSize n) =o[atTop] (fun n : ℕ => (n : ℝ)) := by
  have hlog : logSize =o[atTop] (fun n : ℕ => (n : ℝ)) := by
    apply (isLittleO_iff_tendsto' ?_).mpr
    · simpa only [pow_one] using polylog_div_size_tendsto_zero 1
    · filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn hz
      exact False.elim ((ne_of_gt (Nat.cast_pos.mpr hn)) hz)
  exact ((fingerprint_exponent_isLittleO.const_mul_left A).add
    ((sparse_satExponent_isLittleO C hC m hsize).const_mul_left B)).add
      (hlog.const_mul_left D)

/-- Replacing the requirement count `n` by `4*b^4` preserves the saving when
the normalized size is the number of cells `b^4`. -/
theorem sudoku_combined_exponent_isLittleO_cells (C : ℝ) (hC : 0 ≤ C) (m : ℕ → ℕ)
    (hsize : ∀ᶠ n in atTop, n ≤ m n ∧ (m n : ℝ) ≤ sparseSizeBound C n)
    (A B D E : ℝ) :
    (fun b : ℕ => A * ((4 * (b : ℝ) ^ 4) * fingerprintRate (4 * b ^ 4)) +
      B * satExponent (m (4 * b ^ 4)) + D * logSize (4 * b ^ 4) +
      E * Real.log ((b : ℝ) + 1)) =o[atTop] (fun b : ℕ => (b : ℝ) ^ 4) := by
  have hp : Tendsto (fun b : ℕ => b ^ 4) atTop atTop :=
    tendsto_pow_atTop (by decide : 4 ≠ 0)
  have hsizeTop : Tendsto (fun b : ℕ => 4 * b ^ 4) atTop atTop :=
    tendsto_atTop_mono (fun b => by omega) hp
  have h := (combined_exponent_isLittleO C hC m hsize A B D).comp_tendsto hsizeTop
  have h' : (fun b : ℕ => A * ((4 * (b : ℝ) ^ 4) * fingerprintRate (4 * b ^ 4)) +
      B * satExponent (m (4 * b ^ 4)) + D * logSize (4 * b ^ 4)) =o[atTop]
      (fun b : ℕ => (b : ℝ) ^ 4) := by
    apply IsLittleO.of_const_mul_right (c := (4 : ℝ))
    simpa only [Function.comp_def, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using h
  exact h'.add (log_succ_isLittleO_cells.const_mul_left E)

/-- An explicit real-valued runtime envelope. `A` charges fingerprint
enumeration, `B` charges SAT, and `D` charges polynomial work. -/
noncomputable def runtimeBound (A B : ℝ) (D : ℕ) (n m : ℕ) : ℝ :=
  Real.exp (A * ((n : ℝ) * fingerprintRate n) + B * satExponent m) *
    ((n : ℝ) + 16) ^ D

theorem log_runtimeBound (A B : ℝ) (D n m : ℕ) :
    Real.log (runtimeBound A B D n m) =
      A * ((n : ℝ) * fingerprintRate n) + B * satExponent m + (D : ℝ) * logSize n := by
  unfold runtimeBound logSize
  rw [Real.log_mul (ne_of_gt (Real.exp_pos _)) (by positivity), Real.log_exp, Real.log_pow]

/-- This is a subexponential bound for the displayed envelope. Applying it
to a machine requires a separately proved upper bound on that machine's
step count and the sparse encoding size hypotheses below. -/
theorem runtimeBound_subexponential (C : ℝ) (hC : 0 ≤ C) (m : ℕ → ℕ)
    (hsize : ∀ᶠ n in atTop, n ≤ m n ∧ (m n : ℝ) ≤ sparseSizeBound C n)
    (A B : ℝ) (D : ℕ) :
    (fun n => Real.log (runtimeBound A B D n (m n))) =o[atTop]
      (fun n : ℕ => (n : ℝ)) := by
  simpa only [log_runtimeBound] using combined_exponent_isLittleO C hC m hsize A B D

/-- The usual epsilon formulation: for every positive rate, the explicit
envelope is eventually bounded by the corresponding exponential. -/
theorem runtimeBound_eventually_le_exp (C : ℝ) (hC : 0 ≤ C) (m : ℕ → ℕ)
    (hsize : ∀ᶠ n in atTop, n ≤ m n ∧ (m n : ℝ) ≤ sparseSizeBound C n)
    (A B : ℝ) (D : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, runtimeBound A B D n (m n) ≤ Real.exp (ε * (n : ℝ)) := by
  filter_upwards [(runtimeBound_subexponential C hC m hsize A B D).bound hε] with n hn
  have hpos : 0 < runtimeBound A B D n (m n) := by
    unfold runtimeBound
    positivity
  have hlog : Real.log (runtimeBound A B D n (m n)) ≤ ε * (n : ℝ) := by
    have h := (le_abs_self (Real.log (runtimeBound A B D n (m n)))).trans hn
    simpa only [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)] using h
  simpa only [Real.exp_log hpos] using Real.exp_le_exp.mpr hlog

/-- A separately verified machine step count inherits the bound whenever
its count is below the explicit envelope. This statement exposes precisely
the implementation obligation, rather than treating it as an oracle axiom. -/
theorem steps_eventually_le_exp (C : ℝ) (hC : 0 ≤ C) (m steps : ℕ → ℕ)
    (hsize : ∀ᶠ n in atTop, n ≤ m n ∧ (m n : ℝ) ≤ sparseSizeBound C n)
    (A B : ℝ) (D : ℕ)
    (hsteps : ∀ᶠ n in atTop, (steps n : ℝ) ≤ runtimeBound A B D n (m n))
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, (steps n : ℝ) ≤ Real.exp (ε * (n : ℝ)) := by
  filter_upwards [hsteps, runtimeBound_eventually_le_exp C hC m hsize A B D ε hε]
    with n hs hr
  exact hs.trans hr

end Sudoku.SparsifierRuntime
