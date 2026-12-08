import Sudoku.SparsifierRuntime
import Sudoku.ContainerEntropy

/-!
# Concrete integer parameters for the width-four container construction

The fingerprint limit is the ceiling of `n / log(n+16)^(1/8)` and the
container degree is the integer `(n / ell + 1)^4`. The statements below
prove the strict entropy prerequisite, the sparse container size, and the
fingerprint enumeration cost for these actual integer choices.
-/

namespace Sudoku.IntegerContainerSchedule

open Filter Asymptotics
open scoped Topology BigOperators
open SparseSchedule SparsifierRuntime

noncomputable def fingerprintLimit (n : ℕ) : ℕ :=
  Nat.ceil ((n : ℝ) / (logSize n) ^ (1 / 8 : ℝ))

noncomputable def degree (n : ℕ) : ℕ :=
  ContainerEntropy.degree n (fingerprintLimit n)

private theorem logSize_pos (n : ℕ) : 0 < logSize n := by
  apply Real.log_pos
  have := Nat.cast_nonneg (α := ℝ) n
  linarith

/-- The elementary bounds needed to handle ceilings hold simultaneously
past a fixed cutoff. -/
theorem eventually_fingerprint_parameters :
    ∀ᶠ n : ℕ in atTop,
      0 < fingerprintLimit n ∧ 4 * fingerprintLimit n ≤ n ∧
      ((fingerprintLimit n : ℕ) : ℝ) ≤
        2 * ((n : ℝ) / (logSize n) ^ (1 / 8 : ℝ)) ∧
      (n : ℝ) / fingerprintLimit n ≤ (logSize n) ^ (1 / 8 : ℝ) := by
  have hroot := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 8)).comp
    logSize_tendsto_atTop
  filter_upwards [(polylog_div_size_tendsto_zero 1).eventually_lt_const zero_lt_one,
    logSize_tendsto_atTop.eventually (eventually_ge_atTop 1),
    hroot.eventually (eventually_ge_atTop 8),
    eventually_gt_atTop (0 : ℕ)] with n hratio hL hroot hn
  simp only [Function.comp_def] at hroot
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hLp : 0 < logSize n := logSize_pos n
  have hxp : 0 < (logSize n) ^ (1 / 8 : ℝ) := Real.rpow_pos_of_pos hLp _
  have hxL : (logSize n) ^ (1 / 8 : ℝ) ≤ logSize n := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le hL (by norm_num : (1 / 8 : ℝ) ≤ 1)
  have hLn : logSize n ≤ (n : ℝ) := by
    exact ((div_lt_one hnR).mp (by simpa only [pow_one] using hratio)).le
  have hquot : 1 ≤ (n : ℝ) / (logSize n) ^ (1 / 8 : ℝ) :=
    (le_div_iff₀ hxp).mpr (by simpa only [one_mul] using hxL.trans hLn)
  have hellpos : 0 < fingerprintLimit n := by
    rw [fingerprintLimit, Nat.ceil_pos]
    exact div_pos hnR hxp
  have hceil : ((fingerprintLimit n : ℕ) : ℝ) ≤
      2 * ((n : ℝ) / (logSize n) ^ (1 / 8 : ℝ)) := by
    have hc := Nat.ceil_lt_add_one (le_of_lt (div_pos hnR hxp))
    change ((Nat.ceil ((n : ℝ) / (logSize n) ^ (1 / 8 : ℝ)) : ℕ) : ℝ) ≤ _
    linarith
  have hceilmul : (fingerprintLimit n : ℝ) * (logSize n) ^ (1 / 8 : ℝ) ≤ 2 * (n : ℝ) := by
    rw [← mul_div_assoc] at hceil
    exact (le_div_iff₀ hxp).mp hceil
  have hsmall : 4 * fingerprintLimit n ≤ n := by
    have hellnn : (0 : ℝ) ≤ fingerprintLimit n := Nat.cast_nonneg _
    have hr : 4 * (fingerprintLimit n : ℝ) ≤ (n : ℝ) := by
      have hm := mul_le_mul_of_nonneg_left hroot hellnn
      nlinarith
    exact_mod_cast hr
  have hceilLower := Nat.le_ceil ((n : ℝ) / (logSize n) ^ (1 / 8 : ℝ))
  have hlower : (n : ℝ) ≤ (fingerprintLimit n : ℝ) * (logSize n) ^ (1 / 8 : ℝ) :=
    (div_le_iff₀ hxp).mp hceilLower
  refine ⟨hellpos, hsmall, hceil, ?_⟩
  exact (div_le_iff₀ (Nat.cast_pos.mpr hellpos)).mpr (by nlinarith [hlower])

/-- The strict hypothesis of the finite container theorem is now available
at concrete integer parameters. -/
theorem eventually_entropy_budget :
    ∀ᶠ n : ℕ in atTop,
      (∑ j ∈ Finset.range (4 * fingerprintLimit n + 1), n.choose j) <
        degree n ^ fingerprintLimit n := by
  filter_upwards [eventually_fingerprint_parameters] with n hn
  exact ContainerEntropy.four_uniform_budget n (fingerprintLimit n) hn.1 hn.2.1

/-- Each container has only `O(n log(n)^(3/8))` candidate sets. -/
theorem eventually_container_size_le :
    ∀ᶠ n : ℕ in atTop,
      ((2 * fingerprintLimit n * degree n : ℕ) : ℝ) ≤ sparseSizeBound 32 n := by
  filter_upwards [eventually_fingerprint_parameters] with n hn
  have helln : fingerprintLimit n ≤ n := by omega
  have h := ContainerEntropy.container_size_le n (fingerprintLimit n) hn.1 helln
  have hpow : ((logSize n) ^ (1 / 8 : ℝ)) ^ (3 : ℕ) =
      (logSize n) ^ (3 / 8 : ℝ) := by
    rw [← Real.rpow_mul_natCast (logSize_pos n).le]
    norm_num
  have hratio : ((n : ℝ) / fingerprintLimit n) ^ (3 : ℕ) ≤
      (logSize n) ^ (3 / 8 : ℝ) := by
    rw [← hpow]
    exact pow_le_pow_left₀ (by positivity) hn.2.2.2 3
  exact h.trans (mul_le_mul_of_nonneg_left hratio (by positivity))

/-- The actual integer bound on the number of fingerprints has a sublinear
logarithm at the selected schedule. -/
theorem eventually_fingerprint_log_le :
    ∀ᶠ n : ℕ in atTop,
      Real.log ((degree n ^ fingerprintLimit n : ℕ) : ℝ) ≤
        16 * (n : ℝ) * fingerprintRate n := by
  filter_upwards [eventually_fingerprint_parameters,
    logSize_tendsto_atTop.eventually (eventually_ge_atTop 2)] with n hn hL
  have hLp : 0 < logSize n := logSize_pos n
  have hroot : 1 ≤ (logSize n) ^ (1 / 8 : ℝ) :=
    Real.one_le_rpow (by linarith) (by norm_num)
  have hlognonneg : 0 ≤ Real.log (logSize n) := Real.log_nonneg (by linarith)
  have hlog : Real.log ((n : ℝ) / fingerprintLimit n + 1) ≤
      2 * Real.log (logSize n) := by
    calc
      _ ≤ Real.log (2 * (logSize n) ^ (1 / 8 : ℝ)) := by
        apply Real.log_le_log (by positivity)
        linarith [hn.2.2.2]
      _ = Real.log 2 + (1 / 8 : ℝ) * Real.log (logSize n) := by
        rw [Real.log_mul (by norm_num) (ne_of_gt (Real.rpow_pos_of_pos hLp _)), Real.log_rpow hLp]
      _ ≤ 2 * Real.log (logSize n) := by
        have := Real.log_le_log (by norm_num : (0 : ℝ) < 2) hL
        linarith
  calc
    _ ≤ 4 * (fingerprintLimit n : ℝ) * Real.log ((n : ℝ) / fingerprintLimit n + 1) :=
      ContainerEntropy.fingerprint_log_le n (fingerprintLimit n) hn.1
    _ ≤ 4 * (fingerprintLimit n : ℝ) * (2 * Real.log (logSize n)) :=
      mul_le_mul_of_nonneg_left hlog (by positivity)
    _ ≤ 4 * (2 * ((n : ℝ) / (logSize n) ^ (1 / 8 : ℝ))) *
        (2 * Real.log (logSize n)) := by
      gcongr
      exact hn.2.2.1
    _ = _ := by unfold fingerprintRate; ring

/-- Variable budget for the sequential exact-cover encoding: five variables
per selected set plus one per universe element. -/
noncomputable def encodedSize (n : ℕ) : ℕ :=
  5 * (2 * fingerprintLimit n * degree n) + n

theorem eventually_encodedSize_bound :
    ∀ᶠ n : ℕ in atTop, n ≤ encodedSize n ∧
      (encodedSize n : ℝ) ≤ sparseSizeBound 161 n := by
  filter_upwards [eventually_container_size_le,
    logSize_tendsto_atTop.eventually (eventually_ge_atTop 1)] with n hn hL
  refine ⟨by unfold encodedSize; omega, ?_⟩
  have hpow : 1 ≤ (logSize n) ^ (3 / 8 : ℝ) :=
    Real.one_le_rpow hL (by norm_num)
  have hlin : (n : ℝ) ≤ (n : ℝ) * (logSize n) ^ (3 / 8 : ℝ) := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg n)
  have hcast : (encodedSize n : ℝ) =
      5 * ((2 * fingerprintLimit n * degree n : ℕ) : ℝ) + (n : ℝ) := by
    simp only [encodedSize, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
  rw [hcast]
  unfold sparseSizeBound at hn ⊢
  nlinarith

/-- The runtime envelope now has no free sparse-size hypotheses: it uses
the explicit integer container schedule and its proved encoding budget. -/
theorem scheduled_runtime_subexponential (A B : ℝ) (D : ℕ) :
    (fun n => Real.log (runtimeBound A B D n (encodedSize n))) =o[atTop]
      (fun n : ℕ => (n : ℝ)) :=
  runtimeBound_subexponential 161 (by norm_num) encodedSize
    eventually_encodedSize_bound A B D

theorem scheduled_sudoku_exponent_isLittleO_cells (A B D E : ℝ) :
    (fun b : ℕ => A * ((4 * (b : ℝ) ^ 4) * fingerprintRate (4 * b ^ 4)) +
      B * satExponent (encodedSize (4 * b ^ 4)) + D * logSize (4 * b ^ 4) +
      E * Real.log ((b : ℝ) + 1)) =o[atTop] (fun b : ℕ => (b : ℝ) ^ 4) :=
  sudoku_combined_exponent_isLittleO_cells 161 (by norm_num) encodedSize
    eventually_encodedSize_bound A B D E

end Sudoku.IntegerContainerSchedule
