import Sudoku.Offset.CSPRate
import Sudoku.Digits.Bounds.NativeAlgebra
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics

/-! Runtime accounting for a reduction doubling the block side. A supplied
bound on the number of board-processing steps enters as a hypothesis. -/
namespace Sudoku.Frontier.DensityScale

open Filter Asymptotics SparseSchedule
open scoped Topology

/-- The KKN logarithmic runtime benchmark with four requirements per cell. -/
noncomputable def benchmark (b : ℕ) : ℝ := CSPRate.exponent (4*b^4)
noncomputable abbrev logTime (T : ℕ → ℕ) (b : ℕ) : ℝ := Real.log ((T b : ℝ)+1)

private theorem positive_log (n : ℕ) : 0 < logSize n :=
  Real.log_pos (by linarith [Nat.cast_nonneg (α := ℝ) n])

private theorem dilation_log : (fun n : ℕ => logSize (16*n)) ~[atTop] logSize := by
  rw [isEquivalent_iff_tendsto_one (logSize_tendsto_atTop.eventually_ne_atTop 0)]
  have hlim := (tendsto_const_nhds (x := Real.log 16)).div_atTop logSize_tendsto_atTop
  have high : Tendsto (fun n : ℕ => 1 + Real.log 16 / logSize n) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1:ℝ))).add hlim
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds high
  · filter_upwards with n
    change 1 ≤ logSize (16*n) / logSize n
    rw [le_div_iff₀ (positive_log n), one_mul]
    apply Real.log_le_log (by positivity)
    push_cast
    linarith [Nat.cast_nonneg (α := ℝ) n]
  · filter_upwards with n
    change logSize (16*n) / logSize n ≤ _
    rw [div_le_iff₀ (positive_log n), add_mul, one_mul, div_mul_cancel₀ _ (positive_log n).ne']
    calc logSize (16*n) ≤ Real.log (16*((n:ℝ)+16)) := by
           apply Real.log_le_log (by positivity)
           push_cast
           linarith
         _ = _ := by rw [Real.log_mul (by norm_num) (by positivity), logSize, add_comm]

private theorem dilution : (fun n : ℕ => CSPRate.exponent (16*n)) ~[atTop]
    (fun n : ℕ => 16 * CSPRate.exponent n) := by
  have hd := dilation_log.log logSize_tendsto_atTop
  have hs := IsEquivalent.rpow (r := (1:ℝ)/2) (fun n => (positive_log n).le) dilation_log
  have hn : (fun n : ℕ => 16*(n:ℝ)) ~[atTop] (fun n : ℕ => 16*(n:ℝ)) := IsEquivalent.refl
  have h := hn.mul (hd.div hs)
  change (fun n : ℕ => (16*(n:ℝ)) * (Real.log (logSize (16*n)) / (logSize (16*n))^((1:ℝ)/2))) ~[atTop]
    (fun n : ℕ => (16*(n:ℝ)) * (Real.log (logSize n) / (logSize n)^((1:ℝ)/2))) at h
  simpa only [CSPRate.exponent, Nat.cast_mul, Nat.cast_ofNat, Real.sqrt_eq_rpow, mul_assoc] using h

private theorem large_size : Tendsto (fun b : ℕ => 4*b^4) atTop atTop :=
  tendsto_atTop_mono (fun b : ℕ => show b^4 ≤ 4*b^4 by omega) (tendsto_pow_atTop (by decide))

/-- At twice the block side, the benchmark is asymptotic to sixteen times
its original value. -/
theorem dilation : (fun b : ℕ => benchmark (2*b)) ~[atTop] (fun b : ℕ => 16 * benchmark b) := by
  have h := dilution.comp_tendsto large_size
  change (fun b : ℕ => CSPRate.exponent (4*(2*b)^4)) ~[atTop] _
  convert h using 1
  · ext b
    change CSPRate.exponent (4*(2*b)^4) = CSPRate.exponent (16*(4*b^4))
    congr 1
    ring
  · rfl

private theorem polylog_small : logSize =o[atTop] CSPRate.exponent := by
  have hsmall : (fun n : ℕ => (logSize n)^2) =o[atTop] (fun n : ℕ => (n:ℝ)) := by
    apply (isLittleO_iff_tendsto' ?_).2 (polylog_div_size_tendsto_zero 2)
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    simp [hn.ne']
  have hdiv : logSize =o[atTop] (fun n : ℕ => (n:ℝ)/logSize n) := by
    refine (hsmall.mul_isBigO (isBigO_refl (fun n : ℕ => (logSize n)⁻¹) atTop)).congr' ?_ ?_
    · filter_upwards with n
      simp [pow_two, (positive_log n).ne']
    · filter_upwards with n
      simp [div_eq_mul_inv]
  apply hdiv.trans_isBigO (IsBigO.of_norm_eventuallyLE ?_)
  filter_upwards [logSize_tendsto_atTop.eventually_ge_atTop 1,
    (Real.tendsto_log_atTop.comp logSize_tendsto_atTop).eventually_ge_atTop 1] with n hL hD
  have hpos := positive_log n
  change 1 ≤ Real.log (logSize n) at hD
  rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (Nat.cast_nonneg n) hpos.le)]
  calc (n:ℝ)/logSize n ≤ (n:ℝ)/Real.sqrt (logSize n) :=
         div_le_div_of_nonneg_left (Nat.cast_nonneg _) (Real.sqrt_pos.mpr hpos)
           (Real.sqrt_le_self_iff.mpr (Or.inr hL))
       _ ≤ CSPRate.exponent n := by
         unfold CSPRate.exponent
         rw [← mul_div_assoc]
         exact div_le_div_of_nonneg_right (le_mul_of_one_le_right (Nat.cast_nonneg _) hD) (Real.sqrt_nonneg _)

/-- Logarithmic time for arbitrary polynomial board processing is negligible. -/
theorem polynomial {P : ℕ → ℕ} (c d : ℕ) (hp : ∀ᶠ b : ℕ in atTop, P b ≤ c*(b+1)^d) :
    logTime P =o[atTop] benchmark := by
  let L := fun b : ℕ => logSize (4*b^4)
  have one : (fun _ : ℕ => (1:ℝ)) =O[atTop] L := by
    apply IsBigO.of_norm_eventuallyLE
    filter_upwards with b
    change ‖(1 : ℝ)‖ ≤ Real.log (((4*b^4 : ℕ) : ℝ) + 16)
    rw [norm_one, Real.le_log_iff_exp_le (by positivity)]
    linarith [Real.exp_one_lt_three, Nat.cast_nonneg (α := ℝ) (4*b^4)]
  have base : NativeAlgebra.Budget L id := by
    apply IsBigO.of_norm_eventuallyLE
    filter_upwards with b
    have h : b ≤ 4*b^4 := (Nat.le_self_pow (by decide : 4 ≠ 0) b).trans (by omega)
    change ‖Real.log ((b:ℝ)+1)‖ ≤ Real.log (((4*b^4 : ℕ) : ℝ)+16)
    have hpos : 0 ≤ Real.log ((b:ℝ)+1) := Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) b])
    rw [Real.norm_eq_abs, abs_of_nonneg hpos]
    apply Real.log_le_log (by positivity)
    linarith [Nat.cast_le (α := ℝ) |>.mpr h]
  have hb := ((NativeAlgebra.Budget.const one c).mul
    ((base.add (NativeAlgebra.Budget.const one 1)).pow_all one d)).mono hp
  exact hb.trans_isLittleO (polylog_small.comp_tendsto large_size)

/-- Any little-o improvement on the doubled boards carries to the original
size under the stated polynomial cost for board preparation and recovery. -/
theorem transfer {T P R : ℕ → ℕ} (hfast : logTime T =o[atTop] benchmark)
    (c d : ℕ) (hp : ∀ᶠ b : ℕ in atTop, P b ≤ c*(b+1)^d)
    (hcost : ∀ᶠ b : ℕ in atTop, R b ≤ P b + T (2*b)) :
    logTime R =o[atTop] benchmark := by
  have htop : Tendsto (fun b : ℕ => 2*b) atTop atTop :=
    tendsto_atTop_mono (fun b : ℕ => show b ≤ 2*b by omega) tendsto_id
  have dil : (fun b : ℕ => benchmark (2*b)) =O[atTop] benchmark :=
    dilation.isBigO.trans ((isBigO_refl benchmark atTop).const_mul_left 16)
  have cost := (polynomial c d hp).add ((hfast.comp_tendsto htop).trans_isBigO dil)
  apply (IsBigO.of_norm_eventuallyLE ?_).trans_isLittleO cost
  filter_upwards [hcost] with b hb
  change ‖Real.log ((R b:ℝ)+1)‖ ≤ Real.log ((P b:ℝ)+1) + Real.log ((T (2*b):ℝ)+1)
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) (R b)]))]
  apply le_trans _ (RecoveryProgramRuntime.log_add_le (P b) (T (2*b)))
  apply Real.log_le_log (by positivity)
  exact_mod_cast Nat.add_le_add_right hb 1

end Sudoku.Frontier.DensityScale
