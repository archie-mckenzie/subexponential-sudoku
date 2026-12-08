import Sudoku.NatLogLogBounds
import Sudoku.ContainerEntropy
import Sudoku.SparsifierRuntime

/-!
# A computable, slowly growing container schedule

All integer parameters use natural-number logarithms and division. Thus
their definitions can be executed without comparing real logarithms.
This slower schedule still gives a subexponential analytic budget; it does
not claim that an uninstrumented implementation meets that budget.
-/

namespace Sudoku.ComputableContainerSchedule

open Filter Asymptotics
open scoped Topology BigOperators
open SparseSchedule SparsifierRuntime

def scale (n : ℕ) : ℕ := NatLogLogBounds.scale n
def fingerprintLimit (n : ℕ) : ℕ := n / scale n + 1
def degree (n : ℕ) : ℕ := ContainerEntropy.degree n (fingerprintLimit n)
def encodedSize (n : ℕ) : ℕ := 5 * (2 * fingerprintLimit n * degree n) + n

theorem scale_pos (n : ℕ) : 0 < scale n := NatLogLogBounds.scale_pos n

theorem scale_tendsto_atTop : Tendsto scale atTop atTop :=
  NatLogLogBounds.scale_tendsto_atTop

theorem fingerprintLimit_pos (n : ℕ) : 0 < fingerprintLimit n := by
  unfold fingerprintLimit
  exact Nat.succ_pos _

theorem eventually_scale_le_size : ∀ᶠ n : ℕ in atTop, scale n ≤ n := by
  filter_upwards [NatLogLogBounds.eventually_scale_le_log_rpow,
    logSize_tendsto_atTop.eventually (eventually_ge_atTop 1),
    (polylog_div_size_tendsto_zero 1).eventually_lt_const zero_lt_one,
    eventually_gt_atTop (0 : ℕ)] with n hscale hL hratio hn
  have hroot : (logSize n) ^ (1 / 8 : ℝ) ≤ logSize n := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le hL (by norm_num : (1 / 8 : ℝ) ≤ 1)
  have hLn : logSize n ≤ (n : ℝ) := by
    exact ((div_lt_one (Nat.cast_pos.mpr hn)).mp
      (by simpa only [pow_one] using hratio)).le
  exact_mod_cast hscale.trans (hroot.trans hLn)

theorem fingerprintLimit_le_twice_ratio (n : ℕ) (hscale : scale n ≤ n) :
    (fingerprintLimit n : ℝ) ≤ 2 * ((n : ℝ) / scale n) := by
  have hp : (0 : ℝ) < scale n := Nat.cast_pos.mpr (scale_pos n)
  have hdiv : ((n / scale n : ℕ) : ℝ) ≤ (n : ℝ) / scale n := by
    rw [le_div_iff₀ hp]
    exact_mod_cast Nat.div_mul_le_self n (scale n)
  have hone : 1 ≤ (n : ℝ) / scale n := by
    rw [le_div_iff₀ hp]
    simpa only [one_mul] using (Nat.cast_le.mpr hscale : (scale n : ℝ) ≤ n)
  simp only [fingerprintLimit, Nat.cast_add, Nat.cast_one]
  linarith

/-- The small-universe DP also has a sublinear exponent, since its target
universe has at most four times this fingerprint limit. -/
theorem fingerprintLimit_isLittleO :
    (fun n => (fingerprintLimit n : ℝ)) =o[atTop] (fun n : ℕ => (n : ℝ)) := by
  have hinv : Tendsto (fun n => (scale n : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp
      (tendsto_natCast_atTop_atTop.comp scale_tendsto_atTop)
  have hsmall : (fun n : ℕ => (n : ℝ) * (scale n : ℝ)⁻¹) =o[atTop]
      (fun n : ℕ => (n : ℝ)) := by
    simpa only [one_mul, mul_one, mul_comm] using
      ((isLittleO_one_iff ℝ).mpr hinv).mul_isBigO
        (isBigO_refl (fun n : ℕ => (n : ℝ)) atTop)
  have hO : (fun n => (fingerprintLimit n : ℝ)) =O[atTop]
      (fun n : ℕ => 2 * ((n : ℝ) * (scale n : ℝ)⁻¹)) := by
    apply IsBigO.of_norm_eventuallyLE
    filter_upwards [eventually_scale_le_size] with n hn
    simpa only [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _),
      div_eq_mul_inv] using fingerprintLimit_le_twice_ratio n hn
  exact hO.trans_isLittleO (hsmall.const_mul_left 2)

theorem ratio_le_scale (n : ℕ) : (n : ℝ) / fingerprintLimit n ≤ scale n := by
  have hmod := Nat.mod_lt n (scale_pos n)
  have hsplit := Nat.mod_add_div n (scale n)
  have hlt : n < scale n * fingerprintLimit n := by
    unfold fingerprintLimit
    nlinarith
  rw [div_le_iff₀ (Nat.cast_pos.mpr (fingerprintLimit_pos n))]
  have hcast : (n : ℝ) ≤ (scale n : ℝ) * fingerprintLimit n := by
    exact_mod_cast hlt.le
  exact hcast

theorem eventually_fingerprint_parameters :
    ∀ᶠ n : ℕ in atTop, 0 < fingerprintLimit n ∧ 4 * fingerprintLimit n ≤ n := by
  filter_upwards [scale_tendsto_atTop.eventually (eventually_ge_atTop 8),
    eventually_ge_atTop (8 : ℕ)] with n hs hn
  refine ⟨fingerprintLimit_pos n, ?_⟩
  have hdiv := Nat.div_mul_le_self n (scale n)
  have hprod : 8 * (n / scale n) ≤ n := by nlinarith
  unfold fingerprintLimit
  by_cases hz : n / scale n = 0
  · omega
  · have : 1 ≤ n / scale n := by omega
    omega

theorem eventually_entropy_budget :
    ∀ᶠ n : ℕ in atTop,
      (∑ j ∈ Finset.range (4 * fingerprintLimit n + 1), n.choose j) <
        degree n ^ fingerprintLimit n := by
  filter_upwards [eventually_fingerprint_parameters] with n hn
  exact ContainerEntropy.four_uniform_budget n (fingerprintLimit n) hn.1 hn.2

theorem container_size_le_scale (n : ℕ) (hsmall : fingerprintLimit n ≤ n) :
    ((2 * fingerprintLimit n * degree n : ℕ) : ℝ) ≤
      32 * (n : ℝ) * (scale n : ℝ) ^ 3 := by
  have h := ContainerEntropy.container_size_le n (fingerprintLimit n)
    (fingerprintLimit_pos n) hsmall
  exact h.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) (ratio_le_scale n) 3) (by positivity))

theorem eventually_container_size_le :
    ∀ᶠ n : ℕ in atTop,
      ((2 * fingerprintLimit n * degree n : ℕ) : ℝ) ≤ sparseSizeBound 32 n := by
  filter_upwards [eventually_fingerprint_parameters,
    NatLogLogBounds.eventually_scale_cube_le] with n hn hscale
  have h := container_size_le_scale n (by omega)
  exact h.trans (mul_le_mul_of_nonneg_left hscale (by positivity))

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

noncomputable def fingerprintRate (n : ℕ) : ℝ :=
  Real.log ((scale n : ℝ) + 1) / scale n

theorem fingerprintRate_tendsto_zero : Tendsto fingerprintRate atTop (𝓝 0) :=
  MeasurementBudget.tendsto_log_succ_div.comp scale_tendsto_atTop

theorem eventually_fingerprint_log_le :
    ∀ᶠ n : ℕ in atTop,
      Real.log ((degree n ^ fingerprintLimit n : ℕ) : ℝ) ≤
        8 * (n : ℝ) * fingerprintRate n := by
  filter_upwards [eventually_scale_le_size] with n hn
  have hlog : Real.log ((n : ℝ) / fingerprintLimit n + 1) ≤
      Real.log ((scale n : ℝ) + 1) := by
    apply Real.log_le_log (by positivity)
    linarith [ratio_le_scale n]
  have hnonneg : 0 ≤ Real.log ((scale n : ℝ) + 1) :=
    Real.log_nonneg (by have := Nat.cast_nonneg (α := ℝ) (scale n); linarith)
  calc
    _ ≤ 4 * (fingerprintLimit n : ℝ) *
        Real.log ((n : ℝ) / fingerprintLimit n + 1) :=
      ContainerEntropy.fingerprint_log_le n (fingerprintLimit n) (fingerprintLimit_pos n)
    _ ≤ 4 * (fingerprintLimit n : ℝ) * Real.log ((scale n : ℝ) + 1) :=
      mul_le_mul_of_nonneg_left hlog (by positivity)
    _ ≤ 4 * (2 * ((n : ℝ) / scale n)) * Real.log ((scale n : ℝ) + 1) := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (fingerprintLimit_le_twice_ratio n hn) (by norm_num))
        hnonneg
    _ = _ := by unfold fingerprintRate; ring

theorem fingerprint_log_isLittleO :
    (fun n => Real.log ((degree n ^ fingerprintLimit n : ℕ) : ℝ)) =o[atTop]
      (fun n : ℕ => (n : ℝ)) := by
  have hsmall : (fun n : ℕ => (n : ℝ) * fingerprintRate n) =o[atTop]
      (fun n : ℕ => (n : ℝ)) := by
    simpa only [one_mul, mul_one, mul_comm] using
      ((isLittleO_one_iff ℝ).mpr fingerprintRate_tendsto_zero).mul_isBigO
        (isBigO_refl (fun n : ℕ => (n : ℝ)) atTop)
  have hO : (fun n => Real.log ((degree n ^ fingerprintLimit n : ℕ) : ℝ)) =O[atTop]
      (fun n : ℕ => 8 * ((n : ℝ) * fingerprintRate n)) := by
    apply IsBigO.of_norm_eventuallyLE
    filter_upwards [eventually_fingerprint_log_le] with n hn
    have hp : 0 < degree n ^ fingerprintLimit n :=
      pow_pos (ContainerEntropy.degree_pos _ _) _
    have hlog : 0 ≤ Real.log ((degree n ^ fingerprintLimit n : ℕ) : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (show 1 ≤ degree n ^ fingerprintLimit n by omega))
    rw [Real.norm_eq_abs, abs_of_nonneg hlog]
    simpa only [mul_assoc] using hn
  exact hO.trans_isLittleO (hsmall.const_mul_left 8)

theorem satExponent_isLittleO :
    (fun n => satExponent (encodedSize n)) =o[atTop] (fun n : ℕ => (n : ℝ)) :=
  sparse_satExponent_isLittleO 161 (by norm_num) encodedSize eventually_encodedSize_bound

theorem combined_exponent_isLittleO (A B D : ℝ) :
    (fun n : ℕ => A * Real.log ((degree n ^ fingerprintLimit n : ℕ) : ℝ) +
      B * satExponent (encodedSize n) + D * logSize n) =o[atTop]
      (fun n : ℕ => (n : ℝ)) := by
  have hlog : logSize =o[atTop] (fun n : ℕ => (n : ℝ)) := by
    apply (isLittleO_iff_tendsto' ?_).mpr
    · simpa only [pow_one] using polylog_div_size_tendsto_zero 1
    · filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn hz
      exact False.elim ((ne_of_gt (Nat.cast_pos.mpr hn)) hz)
  exact ((fingerprint_log_isLittleO.const_mul_left A).add
    (satExponent_isLittleO.const_mul_left B)).add (hlog.const_mul_left D)

/-- This displayed cost envelope uses the computable integer schedule.
Identifying an implementation's step count with this envelope is separate. -/
noncomputable def runtimeBound (A B : ℝ) (D : ℕ) (n : ℕ) : ℝ :=
  Real.exp (A * Real.log ((degree n ^ fingerprintLimit n : ℕ) : ℝ) +
    B * satExponent (encodedSize n)) * ((n : ℝ) + 16) ^ D

theorem log_runtimeBound (A B : ℝ) (D n : ℕ) :
    Real.log (runtimeBound A B D n) =
      A * Real.log ((degree n ^ fingerprintLimit n : ℕ) : ℝ) +
      B * satExponent (encodedSize n) + (D : ℝ) * logSize n := by
  unfold runtimeBound logSize
  rw [Real.log_mul (ne_of_gt (Real.exp_pos _)) (by positivity),
    Real.log_exp, Real.log_pow]

theorem runtimeBound_subexponential (A B : ℝ) (D : ℕ) :
    (fun n => Real.log (runtimeBound A B D n)) =o[atTop]
      (fun n : ℕ => (n : ℝ)) := by
  simpa only [log_runtimeBound] using combined_exponent_isLittleO A B D

theorem runtimeBound_eventually_le_exp (A B : ℝ) (D : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, runtimeBound A B D n ≤ Real.exp (ε * (n : ℝ)) := by
  filter_upwards [(runtimeBound_subexponential A B D).bound hε] with n hn
  have hpos : 0 < runtimeBound A B D n := by unfold runtimeBound; positivity
  have hlog : Real.log (runtimeBound A B D n) ≤ ε * (n : ℝ) := by
    have h := (le_abs_self (Real.log (runtimeBound A B D n))).trans hn
    simpa only [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)] using h
  simpa only [Real.exp_log hpos] using Real.exp_le_exp.mpr hlog

theorem sudoku_exponent_isLittleO_cells (A B D E : ℝ) :
    (fun b : ℕ => A * Real.log ((degree (4 * b ^ 4) ^ fingerprintLimit (4 * b ^ 4) : ℕ) : ℝ) +
      B * satExponent (encodedSize (4 * b ^ 4)) + D * logSize (4 * b ^ 4) +
      E * Real.log ((b : ℝ) + 1)) =o[atTop] (fun b : ℕ => (b : ℝ) ^ 4) := by
  have hp : Tendsto (fun b : ℕ => b ^ 4) atTop atTop :=
    tendsto_pow_atTop (by decide : 4 ≠ 0)
  have hs : Tendsto (fun b : ℕ => 4 * b ^ 4) atTop atTop :=
    tendsto_atTop_mono (fun b => by omega) hp
  have h := (combined_exponent_isLittleO A B D).comp_tendsto hs
  have h' : (fun b : ℕ => A * Real.log
      ((degree (4 * b ^ 4) ^ fingerprintLimit (4 * b ^ 4) : ℕ) : ℝ) +
      B * satExponent (encodedSize (4 * b ^ 4)) + D * logSize (4 * b ^ 4)) =o[atTop]
      (fun b : ℕ => (b : ℝ) ^ 4) := by
    apply IsLittleO.of_const_mul_right (c := (4 : ℝ))
    simpa only [Function.comp_def, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using h
  exact h'.add (log_succ_isLittleO_cells.const_mul_left E)

end Sudoku.ComputableContainerSchedule
