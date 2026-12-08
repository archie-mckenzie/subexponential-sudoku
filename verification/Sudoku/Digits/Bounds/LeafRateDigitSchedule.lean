import Mathlib.Analysis.Complex.ExponentialBounds
import Sudoku.NatLogLogBounds
import Sudoku.ContainerEntropy
import Mathlib.Analysis.SpecialFunctions.Pow.NthRootLemmas

/-! For a fixed digit count `k`, an integral root controls the fingerprint scale
`y^k` and the radix needed for the leaf variables. All parameter functions use
only natural-number arithmetic. -/

namespace Sudoku.LeafRateDigitSchedule

open Filter SparseSchedule
open scoped Topology

def power (k : ℕ) : ℕ := 2*k + 6
noncomputable def gain (k : ℕ) : ℝ := (k : ℝ) / (power k : ℝ)
def halfLog (n : ℕ) : ℕ := Nat.log 2 (n + 16) / 2
def y (k n : ℕ) : ℕ := Nat.nthRoot (power k) (halfLog n)
def scale (k n : ℕ) : ℕ := y k n ^ k
def ell (k n : ℕ) : ℕ := n / scale k n + 1
def degree (k n : ℕ) : ℕ := ContainerEntropy.degree n (ell k n)

theorem power_pos (k : ℕ) : 0 < power k := by unfold power; omega
theorem halfLog_pos (n : ℕ) : 0 < halfLog n := by
  have hi : 4 ≤ Nat.log 2 (n + 16) := Nat.le_log_of_pow_le (by decide) (by norm_num)
  unfold halfLog
  omega

private theorem log_bounds (n : ℕ) : (halfLog n : ℝ) ≤ logSize n ∧
    logSize n ≤ 4 * (halfLog n : ℝ) := by
  let i := Nat.log 2 (n + 16)
  have hli : (i : ℝ) * Real.log 2 ≤ logSize n := by
    have h := Real.natLog_le_logb (n + 16) 2
    simp only [Real.logb, Nat.cast_ofNat, Nat.cast_add] at h
    exact (le_div_iff₀ (Real.log_pos (by norm_num))).mp h
  have hhi : logSize n < ((i : ℝ) + 1) * Real.log 2 := by
    have h := Nat.lt_floor_add_one (Real.logb (2 : ℝ) (n + 16 : ℕ))
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.natFloor_logb_natCast] at h
    simp only [Real.logb, Nat.cast_ofNat, Nat.cast_add] at h
    exact (div_lt_iff₀ (Real.log_pos (by norm_num))).mp h
  have hik : 2 * halfLog n ≤ i ∧ i ≤ 2 * halfLog n + 1 := by unfold halfLog; dsimp [i]; omega
  have hiku : 2 * (halfLog n : ℝ) ≤ i := by exact_mod_cast hik.1
  have hikl : (i : ℝ) ≤ 2 * halfLog n + 1 := by exact_mod_cast hik.2
  have hil : (0 : ℝ) ≤ i := Nat.cast_nonneg _
  have hkl : (1 : ℝ) ≤ halfLog n := by exact_mod_cast halfLog_pos n
  constructor
  · nlinarith only [hiku, hli, mul_nonneg hil (show 0 ≤ Real.log 2 - 1/2 by linarith [Real.log_two_gt_d9])]
  · nlinarith only [hhi, hikl, hkl, mul_nonneg (show 0 ≤ (i : ℝ) + 1 by positivity)
        (show 0 ≤ 1 - Real.log 2 by linarith [Real.log_two_lt_d9])]

theorem y_pos (k n : ℕ) : 0 < y k n := by
  have h : halfLog n < (y k n + 1) ^ power k := Nat.lt_pow_nthRoot_add_one (power_pos k).ne' _
  by_contra! hz
  have hy : y k n = 0 := by omega
  simp [hy] at h
  have := halfLog_pos n
  omega

theorem y_pow_le (k n : ℕ) : (y k n : ℝ) ^ power k ≤ logSize n := by
  apply le_trans _ (log_bounds n).1
  exact_mod_cast (Nat.pow_nthRoot_le (a := halfLog n) (Or.inl (power_pos k).ne'))

private theorem log_le_y_pow (k n : ℕ) : logSize n ≤ (8 * (y k n : ℝ)) ^ power k := by
  have h : halfLog n < (y k n + 1) ^ power k := Nat.lt_pow_nthRoot_add_one (power_pos k).ne' _
  have hr : (halfLog n : ℝ) ≤ ((y k n : ℝ) + 1) ^ power k := by exact_mod_cast h.le
  have hy : (1 : ℝ) ≤ y k n := by exact_mod_cast y_pos k n
  have h4 := le_self_pow₀ (by norm_num : 1 ≤ (4 : ℝ)) (power_pos k).ne'
  calc
    _ ≤ 4 * (halfLog n : ℝ) := (log_bounds n).2
    _ ≤ 4 * (2 * (y k n : ℝ)) ^ power k := by
      gcongr
      exact hr.trans (pow_le_pow_left₀ (by positivity) (by linarith) _)
    _ ≤ 4 ^ power k * (2 * (y k n : ℝ)) ^ power k := by gcongr
    _ = _ := by rw [← mul_pow]; ring_nf

theorem sandwich (k n : ℕ) :
    (y k n : ℝ) ≤ (logSize n) ^ (1 / (power k : ℝ)) ∧
    (logSize n) ^ (1 / (power k : ℝ)) ≤ 8 * (y k n : ℝ) := by
  have hl := (Nat.cast_pos.mpr (halfLog_pos n)).trans_le (log_bounds n).1
  have hd : (0 : ℝ) < power k := Nat.cast_pos.mpr (power_pos k)
  have hid : ((logSize n) ^ (1/(power k:ℝ))) ^ (power k) = logSize n := by
    rw [← Real.rpow_mul_natCast hl.le, one_div_mul_cancel hd.ne', Real.rpow_one]
  constructor
  · by_contra! ht
    have h := pow_lt_pow_left₀ ht (Real.rpow_nonneg hl.le _) (power_pos k).ne'
    rw [hid] at h
    exact h.not_ge (y_pow_le k n)
  · by_contra! ht
    have h := pow_lt_pow_left₀ ht (by positivity) (power_pos k).ne'
    rw [hid] at h
    exact h.not_ge (log_le_y_pow k n)

theorem scale_pos (k n : ℕ) : 0 < scale k n := pow_pos (y_pos k n) _
theorem ell_pos (k n : ℕ) : 0 < ell k n := Nat.succ_pos _

theorem scale_sandwich (k n : ℕ) :
    (scale k n : ℝ) ≤ logSize n ^ gain k ∧
    logSize n ^ gain k ≤ 8 ^ k * (scale k n : ℝ) := by
  have hl := (Nat.cast_pos.mpr (halfLog_pos n)).trans_le (log_bounds n).1
  have hid : ((logSize n) ^ (1/(power k:ℝ))) ^ k = logSize n ^ gain k := by
    rw [← Real.rpow_mul_natCast hl.le]
    congr 1
    unfold gain
    ring
  have h := sandwich k n
  simpa only [scale, Nat.cast_pow, mul_pow, hid] using
    And.intro (pow_le_pow_left₀ (Nat.cast_nonneg _) h.1 k)
      (pow_le_pow_left₀ (Real.rpow_nonneg hl.le _) h.2 k)

theorem scale_tendsto (k : ℕ) (hk : 0 < k) : Tendsto (scale k) atTop atTop := by
  apply tendsto_atTop.2
  intro j
  have ha : 0 < gain k := div_pos (Nat.cast_pos.mpr hk) (Nat.cast_pos.mpr (power_pos k))
  have h := (tendsto_rpow_atTop ha).comp logSize_tendsto_atTop
  filter_upwards [h.eventually_ge_atTop (8^k * (j : ℝ))] with n hn
  have h' : (8 : ℝ)^k * j ≤ 8^k * (scale k n : ℝ) := hn.trans (scale_sandwich k n).2
  exact_mod_cast (le_of_mul_le_mul_left h' (by positivity))

theorem eventually_valid (k : ℕ) (hk : 0 < k) :
    ∀ᶠ n : ℕ in atTop, 0 < ell k n ∧ 4 * ell k n ≤ n := by
  filter_upwards [(scale_tendsto k hk).eventually_ge_atTop 8, eventually_ge_atTop (8 : ℕ)]
    with n hs hn
  have hdiv := Nat.div_mul_le_self n (scale k n)
  have hp := Nat.mul_le_mul_left (n / scale k n) hs
  refine ⟨ell_pos k n, ?_⟩
  unfold ell
  omega

private theorem ratio_le (k n : ℕ) : (n : ℝ) / ell k n ≤ scale k n := by
  rw [div_le_iff₀ (Nat.cast_pos.mpr (ell_pos k n))]
  have hr := Nat.mod_lt n (scale_pos k n)
  have hd := Nat.mod_add_div n (scale k n)
  exact_mod_cast (show n ≤ scale k n * ell k n by unfold ell; nlinarith)

theorem eventually_container_size_le (k : ℕ) (hk : 0 < k) : ∀ᶠ n : ℕ in atTop,
    2 * ell k n * degree k n ≤ 32 * n * (y k n) ^ (3*k) := by
  filter_upwards [eventually_valid k hk] with n hn
  have h := (ContainerEntropy.container_size_le n (ell k n) (ell_pos k n) (by omega)).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (ratio_le k n) 3) (by positivity))
  rw [scale, Nat.cast_pow, ← pow_mul, Nat.mul_comm k 3] at h
  exact_mod_cast h

theorem eventually_fingerprint_log_le (k : ℕ) (_hk : 0 < k) : ∀ᶠ n : ℕ in atTop,
    Real.log ((degree k n ^ ell k n : ℕ) : ℝ) ≤
      (16 * 8^k : ℝ) * n * Real.log (logSize n) / (logSize n) ^ gain k := by
  filter_upwards [logSize_tendsto_atTop.eventually_ge_atTop 2,
    (polylog_div_size_tendsto_zero 1).eventually_lt_const zero_lt_one,
    eventually_gt_atTop (0 : ℕ)] with n hL hsmall hn
  have hL' : 0 < logSize n := by linarith
  let x := (logSize n) ^ gain k
  have hx : 0 < x := Real.rpow_pos_of_pos hL' _
  have ha : gain k ≤ 1 := by
    unfold gain
    rw [div_le_one (Nat.cast_pos.mpr (power_pos k))]
    exact_mod_cast (show k ≤ power k by unfold power; omega)
  have hxL : x ≤ logSize n := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ logSize n) ha
  have hLn : logSize n ≤ (n : ℝ) := by
    exact ((div_lt_one (Nat.cast_pos.mpr hn)).mp (by simpa only [pow_one] using hsmall)).le
  have hs : (0:ℝ) < scale k n := Nat.cast_pos.mpr (scale_pos k n)
  have hsb : (scale k n : ℝ) ≤ n := (scale_sandwich k n).1.trans (hxL.trans hLn)
  have hdiv : ((n / scale k n : ℕ) : ℝ) ≤ (n : ℝ) / scale k n := by
    rw [le_div_iff₀ hs]
    exact_mod_cast Nat.div_mul_le_self n (scale k n)
  have hone : 1 ≤ (n : ℝ) / scale k n := (le_div_iff₀ hs).mpr (by simpa using hsb)
  have he : (ell k n : ℝ) ≤ 2 * (n / (scale k n : ℝ)) := by
    unfold ell
    push_cast
    linarith
  have hd : (n : ℝ) / scale k n ≤ 8^k * (n : ℝ) / x := by
    rw [div_le_div_iff₀ hs hx]
    have h := mul_le_mul_of_nonneg_left (scale_sandwich k n).2 (Nat.cast_nonneg (α:=ℝ) n)
    dsimp [x]
    linarith
  have hl : Real.log ((n : ℝ) / ell k n + 1) ≤ 2 * Real.log (logSize n) := by
    have hr := (ratio_le k n).trans ((scale_sandwich k n).1.trans hxL)
    calc
      _ ≤ Real.log (logSize n ^ 2) := Real.log_le_log (by positivity) (by nlinarith)
      _ = _ := by rw [Real.log_pow]; norm_num
  have hlp : 0 ≤ Real.log (logSize n) := Real.log_nonneg (by linarith)
  calc
    _ ≤ 4 * (ell k n : ℝ) * Real.log ((n : ℝ) / ell k n + 1) :=
      ContainerEntropy.fingerprint_log_le _ _ (ell_pos _ _)
    _ ≤ 4 * (ell k n : ℝ) * (2 * Real.log (logSize n)) :=
      mul_le_mul_of_nonneg_left hl (by positivity)
    _ ≤ 4 * (2 * (8^k * (n : ℝ) / x)) * (2 * Real.log (logSize n)) :=
      mul_le_mul_of_nonneg_right (by linarith : 4 * (ell k n : ℝ) ≤ _) (by positivity)
    _ = _ := by dsimp [x]; ring

end Sudoku.LeafRateDigitSchedule
