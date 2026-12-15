import Sudoku.Offset.RefinedScale
import Sudoku.Offset.RefinedBalance

/-! Fingerprint lengths and container sizes for the log-log compensated digit schedule. -/

namespace Sudoku.Frontier.RefinedScale

open Filter SparseSchedule
open scoped Topology

private theorem valid_of_scale {n s : ℕ} (hn : 8 ≤ n) (hs : 8 ≤ s) :
    4 * (n / s + 1) ≤ n := by
  have := Nat.div_mul_le_self n s
  have := Nat.mul_le_mul_left (n / s) hs
  omega

private theorem ratio_le_scale (n s : ℕ) (hs : 0 < s) :
    (n : ℝ) / (n / s + 1 : ℕ) ≤ s := by
  rw [div_le_iff₀ (Nat.cast_pos.mpr (Nat.succ_pos _))]
  have := Nat.mod_lt n hs
  have := Nat.mod_add_div n s
  exact_mod_cast (show n ≤ s * (n / s + 1) by nlinarith)

private theorem fingerprint_log_le_of_bounds (n s : ℕ) {x c : ℝ} (hs : 0 < s)
    (hx : 0 < x) (hscale : x ≤ c * s) (hupper : (s : ℝ) ≤ logSize n)
    (hL : 2 ≤ logSize n) (hLn : logSize n ≤ n) :
    Real.log ((ContainerEntropy.degree n (n / s + 1) ^ (n / s + 1) : ℕ) : ℝ) ≤
      16 * c * n * Real.log (logSize n) / x := by
  let e := n / s + 1
  have hs' : (0 : ℝ) < s := Nat.cast_pos.mpr hs
  have hdiv : ((n / s : ℕ) : ℝ) ≤ (n : ℝ) / s := by
    rw [le_div_iff₀ hs']
    exact_mod_cast Nat.div_mul_le_self n s
  have hone : 1 ≤ (n : ℝ) / s := (le_div_iff₀ hs').mpr (by simpa using hupper.trans hLn)
  have he : (e : ℝ) ≤ 2 * (n / (s : ℝ)) := by
    dsimp [e]
    push_cast
    linarith
  have hd : (n : ℝ) / s ≤ c * n / x := by
    rw [div_le_div_iff₀ hs' hx]
    have h := mul_le_mul_of_nonneg_left hscale (Nat.cast_nonneg (α:=ℝ) n)
    linarith
  have hl : Real.log ((n : ℝ) / e + 1) ≤ 2 * Real.log (logSize n) := by
    have hr := (ratio_le_scale n s hs).trans hupper
    change (n : ℝ) / e ≤ logSize n at hr
    calc
      _ ≤ Real.log (logSize n ^ 2) := Real.log_le_log (by positivity) (by nlinarith)
      _ = _ := by rw [Real.log_pow]; norm_num
  have hlp : 0 ≤ Real.log (logSize n) := Real.log_nonneg (by linarith)
  calc
    _ ≤ 4 * (e : ℝ) * Real.log ((n : ℝ) / e + 1) :=
      ContainerEntropy.fingerprint_log_le _ _ (Nat.succ_pos _)
    _ ≤ 4 * (e : ℝ) * (2 * Real.log (logSize n)) :=
      mul_le_mul_of_nonneg_left hl (by positivity)
    _ ≤ 4 * (2 * (c * (n : ℝ) / x)) * (2 * Real.log (logSize n)) :=
      mul_le_mul_of_nonneg_right (by linarith : 4 * (e : ℝ) ≤ _) (by positivity)
    _ = _ := by ring

/-- The compensated schedule is eventually admissible for four-uniform containers. -/
theorem eventually_valid (k : ℕ) (hk : 0 < k) :
    ∀ᶠ n : ℕ in atTop, 0 < ell k n ∧ 4 * ell k n ≤ n := by
  filter_upwards [(scale_tendsto k hk).eventually_ge_atTop 8, eventually_ge_atTop (8 : ℕ)]
    with n hs hn
  exact ⟨ell_pos k n, valid_of_scale hn hs⟩

theorem eventually_container_size_le (k : ℕ) (hk : 0 < k) : ∀ᶠ n : ℕ in atTop,
    2 * ell k n * degree k n ≤ 32 * n * y k n ^ (3*k) := by
  filter_upwards [eventually_valid k hk] with n hn
  have h := (ContainerEntropy.container_size_le n (ell k n) hn.1 (by omega)).trans
    (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (ratio_le_scale n _ (scale_pos k n)) 3) (by positivity))
  rw [scale, Nat.cast_pow, ← pow_mul, Nat.mul_comm k 3] at h
  exact_mod_cast h

/-- The rounded schedule pays the entropy charge of the continuous balance, up to a fixed
digit-count-dependent factor. -/
theorem eventually_fingerprint_log_le (k : ℕ) (_hk : 0 < k) : ∀ᶠ n : ℕ in atTop,
    Real.log ((degree k n ^ ell k n : ℕ) : ℝ) ≤
      (16*200^k : ℝ) * n * RefinedBalance.rate k (logSize n) := by
  let a := LeafRateDigits.gain k
  have ha : 0 ≤ a := by dsimp [a, LeafRateDigits.gain]; positivity
  filter_upwards [eventually_scale_bounds k,
    (Real.tendsto_log_atTop.comp logSize_tendsto_atTop).eventually_ge_atTop 1,
    (Real.tendsto_sqrt_atTop.comp logSize_tendsto_atTop).eventually_ge_atTop (8^k),
    logSize_tendsto_atTop.eventually_ge_atTop 2,
    (polylog_div_size_tendsto_zero 1).eventually_lt_const zero_lt_one,
    eventually_gt_atTop (0 : ℕ)] with n hb hD hroot hL hLn hn
  change 1 ≤ Real.log (logSize n) at hD
  change 8^k ≤ Real.sqrt (logSize n) at hroot
  have hL' : 0 < logSize n := by linarith
  have hD' : 0 < Real.log (logSize n) := by linarith
  have hsize : logSize n ≤ (n : ℝ) :=
    ((div_lt_one (Nat.cast_pos.mpr hn)).mp (by simpa only [pow_one] using hLn)).le
  let x := (logSize n)^a / (Real.log (logSize n))^(2*a)
  have hx : 0 < x := div_pos (Real.rpow_pos_of_pos hL' _) (Real.rpow_pos_of_pos hD' _)
  have hxroot : x ≤ Real.sqrt (logSize n) := by
    calc
      _ ≤ (logSize n)^a := div_le_self (Real.rpow_nonneg hL'.le _)
        (Real.one_le_rpow hD (by linarith : 0 ≤ 2*a))
      _ ≤ _ := by
        rw [Real.sqrt_eq_rpow]
        exact Real.rpow_le_rpow_of_exponent_le (by linarith) (LeafRateDigits.gain_lt_half _).le
  have hupper : (scale k n : ℝ) ≤ logSize n := by
    calc
      _ ≤ 8^k * x := hb.1
      _ ≤ Real.sqrt (logSize n) * Real.sqrt (logSize n) :=
        mul_le_mul hroot hxroot hx.le (Real.sqrt_nonneg _)
      _ = _ := Real.mul_self_sqrt hL'.le
  apply (fingerprint_log_le_of_bounds n (scale k n) (scale_pos k n) hx hb.2 hupper hL hsize).trans_eq
  rw [← RefinedBalance.entropy_identity k (by linarith : 1 < logSize n)]
  change _ / x = _ * (_ / x)
  ring

end Sudoku.Frontier.RefinedScale
