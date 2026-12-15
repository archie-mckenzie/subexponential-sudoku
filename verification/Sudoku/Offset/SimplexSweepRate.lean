import Sudoku.Offset.PackedExceptionSchedule

/-! Uniform bounds for the branch phase that cuts down the maximum
degree after the canonical container sweep. -/
namespace Sudoku.Frontier.SimplexSweepRate

open Filter Asymptotics SparseSchedule
open private log_bounds from Sudoku.Digits.Bounds.LeafRateDigitSchedule

def L (n : ℕ) := Nat.log 2 (n+16) + 1
def cutoff (b : ℕ) := L (4*b^4) ^ 8
def fuel (b : ℕ) := (4*b^4) / L (4*b^4) ^ 2 + 1

private theorem sizes : Tendsto (fun b : ℕ => 4*b^4) atTop atTop :=
  tendsto_atTop_mono (fun b => show b^4 ≤ 4*b^4 by omega) (tendsto_pow_atTop (by decide))

theorem log_le (n : ℕ) : logSize n ≤ 2 * (L n:ℝ) := by
  refine (log_bounds n).2.trans ?_
  exact_mod_cast (show 4 * LeafRateDigitSchedule.halfLog n ≤ 2 * L n by
    unfold LeafRateDigitSchedule.halfLog L
    omega)

theorem L_le (n : ℕ) : (L n:ℝ) ≤ 4 * logSize n := by
  have h : L n ≤ 4 * LeafRateDigitSchedule.halfLog n := by
    have hp := LeafRateDigitSchedule.halfLog_pos n
    unfold LeafRateDigitSchedule.halfLog L at *
    omega
  exact (show (L n:ℝ) ≤ 4 * LeafRateDigitSchedule.halfLog n by exact_mod_cast h).trans
    (mul_le_mul_of_nonneg_left (log_bounds n).1 (by norm_num))

private theorem cap {n : ℕ} (large : 16 ≤ logSize n)
    (size : ((2 * PackedExceptionSchedule.ell n * PackedExceptionSchedule.degree n : ℕ) : ℝ)
      ≤ 32 * n * logSize n ^ 3) :
    2 * PackedExceptionSchedule.ell n * PackedExceptionSchedule.degree n ≤
      L n ^ 8 * (n / L n ^ 2 + 1) := by
  have hl : 8 ≤ L n := by exact_mod_cast (show (8:ℝ) ≤ L n by linarith [log_le n])
  have hsmall : 2 * PackedExceptionSchedule.ell n * PackedExceptionSchedule.degree n ≤
      32 * n * (2*L n)^3 := by
    have := size.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by linarith) (log_le n) 3) (by positivity))
    exact_mod_cast this
  have hpow : 256 ≤ L n ^ 3 :=
    le_trans (by decide : 256 ≤ 8^3) (Nat.pow_le_pow_left hl 3)
  have div : n ≤ L n ^ 2 * (n / L n ^ 2 + 1) := by
    have hm := Nat.mod_lt n (show 0 < L n ^ 2 from pow_pos (by omega) _)
    have hd := Nat.mod_add_div n (L n ^ 2)
    rw [Nat.mul_add,Nat.mul_one]
    omega
  calc
    _ ≤ _ := hsmall
    _ = 256 * L n ^ 3 * n := by ring
    _ ≤ L n ^ 3 * L n ^ 3 * (L n ^ 2 * (n / L n ^ 2 + 1)) :=
      Nat.mul_le_mul (Nat.mul_le_mul_right _ hpow) div
    _ = _ := by ring

theorem eventually_capacity : ∀ᶠ b : ℕ in atTop,
    2 * PackedExceptionSchedule.ell (4*b^4) * PackedExceptionSchedule.degree (4*b^4) ≤
      cutoff b * fuel b := by
  filter_upwards [sizes.eventually (logSize_tendsto_atTop.eventually_ge_atTop 16),
    sizes.eventually PackedExceptionSchedule.capacity] with b hl hs
  exact cap hl hs

private theorem log_count_bound (b : ℕ) :
    Real.log ((((b^6+1)^fuel b : ℕ):ℝ)) ≤
      8 * ((4*b^4 : ℕ):ℝ) / logSize (4*b^4) + 2 * logSize (4*b^4) := by
  let n := 4*b^4
  have h : Real.log (((b^6+1:ℕ):ℝ)) ≤ 2 * logSize n := by
    have le : ((b^6+1:ℕ):ℝ) ≤ ((n:ℝ)+16)^2 := by
      have aux : ((b^6+1:ℕ):ℝ) ≤ ((b:ℝ)^4 + 16)^2 := by
        have he : (b:ℝ)^6 ≤ (b:ℝ)^8 := by
          exact_mod_cast (show b^6 ≤ b^8 by
            by_cases hb : b = 0
            · simp [hb]
            · exact Nat.pow_le_pow_right (by omega) (by decide))
        push_cast
        nlinarith only [he, pow_nonneg (Nat.cast_nonneg (α:=ℝ) b) 4]
      apply aux.trans
      dsimp [n]
      push_cast
      gcongr
      linarith [pow_nonneg (Nat.cast_nonneg (α:=ℝ) b) 4]
    simpa only [logSize,Real.log_pow,Nat.cast_ofNat] using
      Real.log_le_log (by positivity : 0 < (((b^6+1:ℕ):ℝ))) le
  let x := logSize n
  have xp : 0 < x := Real.log_pos (by linarith [Nat.cast_nonneg (α:=ℝ) n])
  have hl : x ^ 2 ≤ 4 * ((L n ^ 2 : ℕ):ℝ) := by
    push_cast
    have := pow_le_pow_left₀ xp.le (log_le n) 2
    linarith
  have hv : ((n / L n ^ 2 : ℕ):ℝ) * ((L n ^ 2 : ℕ):ℝ) ≤ n := by
    exact_mod_cast Nat.div_mul_le_self n (L n ^ 2)
  have hcost : ((n / L n ^ 2 : ℕ):ℝ) * (2*x) ≤ 8 * n / x := by
    rw [le_div_iff₀ xp]
    linarith only [hv,mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α:=ℝ) (n/L n ^ 2))]
  rw [Nat.cast_pow,Real.log_pow]
  apply (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α:=ℝ) (fuel b))).trans
  change ((n / L n ^ 2 + 1 : ℕ):ℝ) * (2*x) ≤ 8 * n / x + 2 * x
  rw [Nat.cast_add,Nat.cast_one,add_mul,one_mul]
  exact add_le_add_left hcost _

private theorem rate :
    (fun n : ℕ => 8 * (n:ℝ) / logSize n + 2 * logSize n)
      =o[atTop] CSPRate.exponent := by
  apply IsLittleO.of_bound
  intro ε hε
  filter_upwards [logSize_tendsto_atTop.eventually_ge_atTop 2,
    (Real.tendsto_log_atTop.comp logSize_tendsto_atTop).eventually_ge_atTop 1,
    (Real.tendsto_sqrt_atTop.comp logSize_tendsto_atTop).eventually_ge_atTop (10/ε),
    (polylog_div_size_tendsto_zero 2).eventually_lt_const zero_lt_one,
    eventually_gt_atTop (0:ℕ)] with n hl hd hs hp hn
  let x := logSize n
  have hx : 0 < x := by change 2 ≤ x at hl; linarith
  have hxp := Real.sqrt_pos.mpr hx
  change 1 ≤ Real.log x at hd
  change 10 / ε ≤ Real.sqrt x at hs
  have hsq : x^2 ≤ n := ((div_lt_one (Nat.cast_pos.mpr hn)).mp hp).le
  have ten : 10 * Real.sqrt x ≤ ε * x := by
    have h := mul_le_mul_of_nonneg_right ((div_le_iff₀ hε).mp hs) hxp.le
    nlinarith only [h, congrArg (fun q : ℝ => ε*q) (Real.sq_sqrt hx.le)]
  have upper : 8 * n / x + 2*x ≤ 10 * (n:ℝ) / x := by
    rw [le_div_iff₀ hx,add_mul,div_mul_cancel₀ _ hx.ne']
    linarith
  change ‖8*(n:ℝ)/x + 2*x‖ ≤ ε * ‖(n:ℝ)*(Real.log x/Real.sqrt x)‖
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity),Real.norm_eq_abs]
  refine upper.trans ?_
  calc
    _ = (n:ℝ) * (10/x) := by ring
    _ ≤ (n:ℝ) * (ε / Real.sqrt x) :=
      mul_le_mul_of_nonneg_left ((div_le_div_iff₀ hx hxp).mpr ten) (Nat.cast_nonneg _)
    _ = ε * ((n:ℝ) * (1/Real.sqrt x)) := by ring
    _ ≤ ε * ((n:ℝ) * (Real.log x/Real.sqrt x)) := by gcongr
    _ ≤ _ := mul_le_mul_of_nonneg_left (le_abs_self _) hε.le

theorem branch_small :
    (fun b : ℕ => Real.log ((((b^6+1)^fuel b:ℕ):ℝ))) =o[atTop]
      fun b : ℕ => CSPRate.exponent (4*b^4) := by
  apply IsBigO.trans_isLittleO _ (rate.comp_tendsto sizes)
  apply IsBigO.of_norm_eventuallyLE
  filter_upwards with b
  have nonneg := Real.log_nonneg (show 1 ≤ ((((b^6+1)^fuel b : ℕ):ℝ)) by
    exact_mod_cast Nat.one_le_pow (fuel b) (b^6+1) (by omega))
  rw [Real.norm_eq_abs,abs_of_nonneg nonneg]
  exact log_count_bound b

end Sudoku.Frontier.SimplexSweepRate
