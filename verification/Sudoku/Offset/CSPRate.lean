import Sudoku.ContainerEntropy
import Sudoku.SparseSchedule
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.Nat.Sqrt

/-!
# A square-root logarithm schedule for the binary CSP reduction

The integer schedule is executable. The last inequality combines the
fingerprint count with the exponent of the sparse Boolean CSP algorithm of
Koana, Kumabe and Nederlof (arXiv:2612.05927, Theorem 2.2). That algorithm's
machine and its runtime are external to this module.
-/

namespace Sudoku.Frontier.CSPRate

open Filter Asymptotics SparseSchedule
open scoped Topology

def scale (n : ℕ) : ℕ := (Nat.log 2 (n + 16)).sqrt + 1
def fingerprint (n : ℕ) : ℕ := n / scale n + 1
def degree (n : ℕ) : ℕ := ContainerEntropy.degree n (fingerprint n)

/-- The universe has four elements per Sudoku cell. -/
def averageBound (n : ℕ) : ℕ := 128 * scale n ^ 3

noncomputable def exponent (n : ℕ) : ℝ :=
  (n : ℝ) * (Real.log (logSize n) / Real.sqrt (logSize n))

theorem scale_pos (n : ℕ) : 0 < scale n := Nat.succ_pos _
theorem fingerprint_pos (n : ℕ) : 0 < fingerprint n := Nat.succ_pos _

private theorem logSize_pos (n : ℕ) : 0 < logSize n :=
  Real.log_pos (by have := Nat.cast_nonneg (α := ℝ) n; linarith)

private theorem logb_repr (n : ℕ) :
    Real.logb 2 ((n + 16 : ℕ) : ℝ) = logSize n / Real.log 2 := by
  simp [Real.logb, logSize]

theorem sqrt_le_scale (n : ℕ) : Real.sqrt (logSize n) ≤ scale n := by
  let k := Nat.log 2 (n + 16)
  have hfloor := Nat.lt_floor_add_one (R := ℝ) (Real.logb 2 ((n + 16 : ℕ) : ℝ))
  rw [← Nat.cast_ofNat (n := 2) (R := ℝ), Real.natFloor_logb_natCast] at hfloor
  change Real.logb 2 ((n + 16 : ℕ) : ℝ) < (k : ℝ) + 1 at hfloor
  rw [logb_repr] at hfloor
  have hlog := (div_lt_iff₀ (by exact Real.log_pos (by norm_num : (1:ℝ) < 2))).mp hfloor
  have hk : (k : ℝ) + 1 ≤ (scale n : ℝ) ^ 2 := by
    change (k : ℝ) + 1 ≤ ((k.sqrt + 1 : ℕ) : ℝ)^2
    exact_mod_cast (Nat.succ_le_of_lt (Nat.lt_succ_sqrt' k))
  apply (Real.sqrt_le_iff).2
  refine ⟨Nat.cast_nonneg _, ?_⟩
  have htwo : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  have hmul := mul_le_mul_of_nonneg_left htwo (show 0 ≤ (k : ℝ)+1 by positivity)
  linarith

/-- Eventually both the integer scale and its successor fit under the
natural logarithm. This suffices for the logarithmic digit bound. -/
theorem eventually_scale_succ_le :
    ∀ᶠ n : ℕ in atTop, (scale n : ℝ) + 1 ≤ logSize n := by
  filter_upwards [logSize_tendsto_atTop.eventually (eventually_ge_atTop 16)] with n hn
  let k := Nat.log 2 (n+16)
  have hlog := Real.natLog_le_logb (n+16) 2
  change (k : ℝ) ≤ Real.logb 2 ((n+16 : ℕ) : ℝ) at hlog
  rw [logb_repr, le_div_iff₀ (Real.log_pos (by norm_num : (1:ℝ) < 2))] at hlog
  have hs : (k.sqrt : ℝ) ^ 2 ≤ (k : ℝ) := by exact_mod_cast Nat.sqrt_le' k
  have htwo : (1:ℝ)/2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hmul := mul_le_mul_of_nonneg_left htwo (Nat.cast_nonneg (α := ℝ) k)
  change ((k.sqrt + 1 : ℕ) : ℝ) + 1 ≤ _
  push_cast
  nlinarith [sq_nonneg ((k.sqrt : ℝ)-2)]

private theorem eventually_scale_le_self : ∀ᶠ n : ℕ in atTop, scale n ≤ n := by
  filter_upwards [eventually_scale_succ_le,
    (polylog_div_size_tendsto_zero 1).eventually_lt_const zero_lt_one,
    eventually_gt_atTop (0:ℕ)] with n hs hl hn
  rw [pow_one, div_lt_one (Nat.cast_pos.mpr hn)] at hl
  exact_mod_cast (show (scale n : ℝ) ≤ n by linarith)

theorem fingerprint_admissible : ∀ᶠ n : ℕ in atTop, 4 * fingerprint n ≤ n := by
  filter_upwards [logSize_tendsto_atTop.eventually (eventually_ge_atTop 64),
    eventually_ge_atTop (8:ℕ)] with n hL hn
  have hs := sqrt_le_scale n
  have h8 : (8:ℝ) ≤ Real.sqrt (logSize n) := by
    rw [Real.le_sqrt (by norm_num) (logSize_pos n).le]
    linarith
  have hs8 : 8 ≤ scale n := by exact_mod_cast h8.trans hs
  have hq := Nat.div_mul_le_self n (scale n)
  have hq' := Nat.mul_le_mul_left (n / scale n) hs8
  unfold fingerprint
  omega

theorem eventually_fingerprint_le_cells :
    ∀ᶠ b : ℕ in atTop, fingerprint (4*b^4) ≤ b^4 := by
  have hp : Tendsto (fun b : ℕ => b^4) atTop atTop := tendsto_pow_atTop (by decide)
  have hu : Tendsto (fun b : ℕ => 4*b^4) atTop atTop :=
    tendsto_atTop_mono (fun b => by omega) hp
  filter_upwards [hu.eventually fingerprint_admissible] with b hb
  change 4 * fingerprint (4*b^4) ≤ 4*b^4 at hb
  omega

private theorem ratio_le (n : ℕ) : (n : ℝ) / fingerprint n ≤ scale n := by
  rw [div_le_iff₀ (Nat.cast_pos.mpr (fingerprint_pos n))]
  have h := Nat.mod_add_div n (scale n)
  have hm := Nat.mod_lt n (scale_pos n)
  exact_mod_cast (show n ≤ scale n * fingerprint n by unfold fingerprint; nlinarith)

theorem container_size (n : ℕ) (h : fingerprint n ≤ n) :
    ((2 * fingerprint n * degree n : ℕ) : ℝ) ≤ 32 * (n : ℝ) * (scale n : ℝ)^3 :=
  (ContainerEntropy.container_size_le n _ (fingerprint_pos n) h).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (ratio_le n) 3) (by positivity))

set_option maxHeartbeats 800000 in
theorem fingerprint_bound : ∀ᶠ n : ℕ in atTop,
    Real.log ((degree n ^ fingerprint n : ℕ) : ℝ) ≤ 8 * exponent n := by
  filter_upwards [eventually_scale_le_self, eventually_scale_succ_le] with n hs hL
  have hroot := sqrt_le_scale n
  have hp := Real.sqrt_pos.2 (logSize_pos n)
  have hsn : (0:ℝ) < scale n := Nat.cast_pos.mpr (scale_pos n)
  have hs' : (scale n : ℝ) ≤ n := by exact_mod_cast hs
  have hq : (↑(n / scale n) : ℝ) ≤ n / (scale n : ℝ) := by
    rw [le_div_iff₀ hsn]; exact_mod_cast Nat.div_mul_le_self n (scale n)
  have hf : (fingerprint n : ℝ) ≤ 2 * (n / Real.sqrt (logSize n)) := by
    have h1 : 1 ≤ (n : ℝ) / scale n := (one_le_div hsn).mpr hs'
    have h2 := div_le_div_of_nonneg_left (Nat.cast_nonneg (α := ℝ) n) hp hroot
    unfold fingerprint; push_cast; linarith only [hq, h1, h2]
  have harg : 0 < (n : ℝ) / fingerprint n + 1 :=
    add_pos_of_nonneg_of_pos (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) zero_lt_one
  have hl := Real.log_le_log harg ((add_le_add (ratio_le n) (le_refl (1 : ℝ))).trans hL)
  have hll : 0 ≤ Real.log (logSize n) := Real.log_nonneg (by linarith [hsn])
  calc
    _ ≤ 4 * (fingerprint n : ℝ) * Real.log ((n : ℝ) / fingerprint n + 1) :=
      ContainerEntropy.fingerprint_log_le n _ (fingerprint_pos n)
    _ ≤ 4 * (fingerprint n : ℝ) * Real.log (logSize n) :=
      mul_le_mul_of_nonneg_left hl (by positivity)
    _ ≤ 4 * (2 * (n / Real.sqrt (logSize n))) * Real.log (logSize n) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hf (by norm_num)) hll
    _ = _ := by unfold exponent; ring

/-- The average candidate degree of a surviving branch on an actual Sudoku
board is bounded even when a particular cell has many candidates. -/
theorem sudoku_container_average {b : ℕ} (h : fingerprint (4*b^4) ≤ 4*b^4) :
    2 * fingerprint (4*b^4) * degree (4*b^4) ≤ b^4 * averageBound (4*b^4) := by
  have hc := container_size (4*b^4) h
  have hr : ((2 * fingerprint (4*b^4) * degree (4*b^4) : ℕ) : ℝ) ≤
      (b^4 * averageBound (4*b^4) : ℕ) := by
    simp only [averageBound, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow] at hc ⊢
    linarith
  exact_mod_cast hr

/-- The bit-length of the bound on mean candidate degree is doubly logarithmic. -/
theorem average_clog_bound : ∀ᶠ n : ℕ in atTop,
    ((Nat.clog 2 (averageBound n) : ℕ) : ℝ) + 2 ≤ 24 * Real.log (logSize n) := by
  filter_upwards [eventually_scale_succ_le,
    (Real.tendsto_log_atTop.comp logSize_tendsto_atTop).eventually
      (eventually_ge_atTop 1)] with n hs hlog
  change 1 ≤ Real.log (logSize n) at hlog
  have hp : (0 : ℝ) < scale n := Nat.cast_pos.mpr (scale_pos n)
  have hsl := Real.log_le_log hp (by linarith : (scale n : ℝ) ≤ logSize n)
  have ha : (averageBound n : ℝ) = (2:ℝ)^7 * (scale n : ℝ)^3 := by
    simp [averageBound]; norm_num
  have hapos : 0 < (averageBound n : ℝ) := by rw [ha]; positivity
  have ha1 : 1 ≤ (averageBound n : ℝ) := by exact_mod_cast
    (show 1 ≤ averageBound n by unfold averageBound; exact Nat.succ_le_of_lt (by have h := scale_pos n; positivity))
  have hb : 0 ≤ Real.logb 2 (averageBound n) :=
    Real.logb_nonneg (by norm_num) ha1
  have hc := Nat.ceil_lt_add_one hb
  rw [← Nat.cast_ofNat (n := 2) (R := ℝ), Real.natCeil_logb_natCast] at hc
  have har : Real.log (averageBound n) = 7 * Real.log 2 + 3 * Real.log (scale n) := by
    rw [ha, Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    norm_num
  change ((Nat.clog 2 (averageBound n) : ℕ) : ℝ) < Real.log (averageBound n) / Real.log 2 + 1 at hc
  have h2 : (1:ℝ)/2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have harg : ((Nat.clog 2 (averageBound n) : ℕ) : ℝ) - 1 <
      Real.log (averageBound n) / Real.log 2 := by linarith
  rw [lt_div_iff₀ (Real.log_pos (by norm_num : (1:ℝ) < 2)), har] at harg
  have hprod := mul_le_mul_of_nonneg_left h2
    (Nat.cast_nonneg (α := ℝ) (Nat.clog 2 (averageBound n)))
  nlinarith [Real.log_two_lt_d9]

/-- With at least one bit per cell, this is the total log-cost
of the branch count and the CSP backend's stated exponential term. -/
theorem fingerprint_and_csp_bound (C : ℝ) (_hC : 0 ≤ C) : ∀ᶠ n : ℕ in atTop,
    ∀ m : ℕ, n ≤ 4*m → (m : ℝ) ≤ C * n * Real.log (logSize n) →
      Real.log ((degree n ^ fingerprint n : ℕ) : ℝ) + m / Real.sqrt (Real.log m) ≤
        (8 + 2*C) * exponent n := by
  filter_upwards [fingerprint_bound, eventually_ge_atTop (64:ℕ)] with n hf hn m hnm hm
  have hn' : (64:ℝ) ≤ n := by exact_mod_cast hn
  have hnm' : (n:ℝ) ≤ 4*m := by exact_mod_cast hnm
  have hm' : (0:ℝ) < m := by linarith
  have hlm := Real.log_pos (show (1:ℝ) < m by linarith)
  have hsq : (n:ℝ)+16 ≤ (m:ℝ)^2 := by nlinarith [sq_nonneg ((m:ℝ)-4)]
  have hl := Real.log_le_log (show 0 < (n:ℝ)+16 by positivity) hsq
  rw [Real.log_pow] at hl
  have hL : logSize n ≤ 2 * Real.log m := by simpa only [logSize, Nat.cast_ofNat] using hl
  have hroot : Real.sqrt (logSize n) ≤ 2 * Real.sqrt (Real.log m) := by
    apply (Real.sqrt_le_iff).2
    exact ⟨by positivity, by nlinarith [Real.sq_sqrt hlm.le]⟩
  have hmdiv : (m : ℝ) / Real.sqrt (Real.log m) ≤ 2 * C * exponent n := by
    rw [div_le_iff₀ (Real.sqrt_pos.mpr hlm)]
    unfold exponent
    have hr : 0 < Real.sqrt (logSize n) := Real.sqrt_pos.2 (logSize_pos n)
    have hfactor : 1 ≤ 2 * Real.sqrt (Real.log m) / Real.sqrt (logSize n) :=
      (one_le_div hr).2 hroot
    have hnonneg : 0 ≤ C * (n:ℝ) * Real.log (logSize n) := (Nat.cast_nonneg m).trans hm
    have h':= mul_le_mul_of_nonneg_left hfactor hnonneg
    rw [mul_one] at h'
    exact hm.trans (h'.trans_eq (by ring))
  linarith

/-- Substituting the concrete bit bound of the variable-length cell encoding. -/
theorem sudoku_branch_budget : ∀ᶠ b : ℕ in atTop, ∀ m : ℕ,
    b^4 ≤ m → m ≤ b^4 * (Nat.clog 2 (averageBound (4*b^4)) + 2) →
      Real.log ((degree (4*b^4) ^ fingerprint (4*b^4) : ℕ) : ℝ) +
        m / Real.sqrt (Real.log m) ≤ 20 * exponent (4*b^4) := by
  have hp : Tendsto (fun b : ℕ => b^4) atTop atTop := tendsto_pow_atTop (by decide)
  have hu : Tendsto (fun b : ℕ => 4*b^4) atTop atTop :=
    tendsto_atTop_mono (fun b => by omega) hp
  filter_upwards [hu.eventually (fingerprint_and_csp_bound 6 (by norm_num)),
    hu.eventually average_clog_bound] with b hg hl m hm hupp
  have hm' : (m : ℝ) ≤ (b^4 : ℕ) * (((Nat.clog 2 (averageBound (4*b^4)) : ℕ) : ℝ) + 2) := by
    exact_mod_cast hupp
  have hsize : (m:ℝ) ≤ 6 * ((4*b^4 : ℕ) : ℝ) * Real.log (logSize (4*b^4)) := by
    change ((Nat.clog 2 (averageBound (4*b^4)) : ℕ) : ℝ) + 2 ≤ 24 * Real.log (logSize (4*b^4)) at hl
    have hle := mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α := ℝ) (b^4))
    push_cast at hle hm' ⊢
    nlinarith only [hm', hle]
  exact (hg m (by omega) hsize).trans_eq (by ring)

theorem exponent_sublinear : exponent =o[atTop] (fun n : ℕ => (n : ℝ)) := by
  have ht := (isLittleO_one_iff ℝ).2 degreeRatio_tendsto_zero
  change (fun n : ℕ => (n:ℝ) * degreeRatio n) =o[atTop] (fun n : ℕ => (n : ℝ))
  simpa only [mul_one] using
    (isBigO_refl (fun n : ℕ => (n : ℝ)) atTop).mul_isLittleO ht

end Sudoku.Frontier.CSPRate
