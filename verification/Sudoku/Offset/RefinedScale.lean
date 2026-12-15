import Sudoku.Offset.RefinedInput
import Sudoku.Offset.RefinedBalanceDefs
import Sudoku.Digits.Bounds.LeafRateDigitSchedule

/-! A fixed-width schedule obtained by taking an integer root *after* the
iterated-logarithm correction. The root controls both the fingerprint scale
and the radix used to encode each leaf. -/

namespace Sudoku.Frontier.RefinedScale

open Filter SparseSchedule
open LeafRateDigitSchedule (power power_pos)
open scoped Topology

def y (k n : ℕ) : ℕ := Nat.nthRoot (power k) (input n)
def scale (k n : ℕ) : ℕ := y k n ^ k
def ell (k n : ℕ) : ℕ := n / scale k n + 1
def degree (k n : ℕ) : ℕ := ContainerEntropy.degree n (ell k n)

theorem y_pos (k n : ℕ) : 0 < y k n := by
  have h : input n < (y k n + 1) ^ power k := Nat.lt_pow_nthRoot_add_one (power_pos k).ne' _
  by_contra! hz
  have hy : y k n = 0 := by omega
  simp [hy] at h
  have := input_pos n
  omega

theorem scale_pos (k n : ℕ) : 0 < scale k n := pow_pos (y_pos k n) _
theorem ell_pos (k n : ℕ) : 0 < ell k n := Nat.succ_pos _

theorem eventually_y_bounds (k : ℕ) : ∀ᶠ n : ℕ in atTop,
    (y k n : ℝ) ≤ 8 * (base n) ^ (1 / (power k : ℝ)) ∧
    (base n) ^ (1 / (power k : ℝ)) ≤ 200 * (y k n : ℝ) := by
  filter_upwards [eventually_input_bounds] with n hn
  let x := (base n) ^ (1 / (power k : ℝ))
  have hx : 0 ≤ x := Real.rpow_nonneg (base_nonneg n) _
  have hd : (0 : ℝ) < power k := Nat.cast_pos.mpr (power_pos k)
  have hid : x ^ power k = base n := by
    dsimp [x]
    rw [← Real.rpow_mul_natCast (base_nonneg n), one_div_mul_cancel hd.ne', Real.rpow_one]
  have hr : (y k n : ℝ) ^ power k ≤ input n := by
    exact_mod_cast (Nat.pow_nthRoot_le (a := input n) (Or.inl (power_pos k).ne'))
  have hr' : (input n : ℝ) ≤ ((y k n : ℝ) + 1) ^ power k := by
    exact_mod_cast (Nat.lt_pow_nthRoot_add_one (power_pos k).ne' (input n)).le
  have hy : (1 : ℝ) ≤ y k n := by exact_mod_cast y_pos k n
  constructor
  · change (y k n : ℝ) ≤ 8 * x
    apply le_of_not_gt
    intro ht
    have h := pow_lt_pow_left₀ ht (by positivity) (power_pos k).ne'
    rw [mul_pow, hid] at h
    have h8 := le_self_pow₀ (by norm_num : 1 ≤ (8 : ℝ)) (power_pos k).ne'
    exact h.not_ge (hr.trans (hn.1.trans (mul_le_mul_of_nonneg_right h8 (base_nonneg n))))
  · change x ≤ 200 * (y k n : ℝ)
    apply le_of_not_gt
    intro ht
    have h := pow_lt_pow_left₀ ht (by positivity) (power_pos k).ne'
    rw [hid] at h
    apply h.not_ge
    calc
      base n ≤ 100 * (input n : ℝ) := hn.2
      _ ≤ 100 * (2 * (y k n : ℝ)) ^ power k := by
        gcongr
        exact hr'.trans (pow_le_pow_left₀ (by positivity) (by linarith) _)
      _ ≤ 100 ^ power k * (2 * (y k n : ℝ)) ^ power k :=
        mul_le_mul_of_nonneg_right (le_self_pow₀ (by norm_num) (power_pos k).ne') (by positivity)
      _ = _ := by rw [← mul_pow]; ring_nf

private theorem root_pow_scale (k n : ℕ) (hL : 1 ≤ logSize n) :
    ((base n) ^ (1 / (power k : ℝ))) ^ k = RefinedBalance.scale k (logSize n) := by
  rw [← Real.rpow_mul_natCast (base_nonneg n)]
  have ha : 1 / (power k : ℝ) * k = LeafRateDigits.gain k := by
    simp only [power, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, LeafRateDigits.gain]
    ring
  rw [ha]
  unfold base RefinedBalance.scale
  rw [Real.div_rpow (by linarith) (by positivity), ← Real.rpow_two (Real.log (logSize n)),
    ← Real.rpow_mul (Real.log_nonneg hL)]

theorem eventually_scale_bounds (k : ℕ) : ∀ᶠ n : ℕ in atTop,
    (scale k n : ℝ) ≤ 8 ^ k * RefinedBalance.scale k (logSize n) ∧
    RefinedBalance.scale k (logSize n) ≤ 200 ^ k * (scale k n : ℝ) := by
  filter_upwards [eventually_y_bounds k, logSize_tendsto_atTop.eventually_ge_atTop 1] with n h hL
  simpa only [scale, Nat.cast_pow, mul_pow, root_pow_scale k n hL] using
    And.intro (pow_le_pow_left₀ (Nat.cast_nonneg _) h.1 k)
      (pow_le_pow_left₀ (Real.rpow_nonneg (base_nonneg n) _) h.2 k)

theorem scale_tendsto (k : ℕ) (hk : 0 < k) : Tendsto (scale k) atTop atTop := by
  apply tendsto_atTop.2
  intro j
  have hp : 0 < 1 / (power k : ℝ) := one_div_pos.mpr (Nat.cast_pos.mpr (power_pos k))
  have h := (tendsto_rpow_atTop hp).comp base_tendsto
  filter_upwards [h.eventually_ge_atTop (200 * (j : ℝ)), eventually_y_bounds k] with n hn hy
  have h' : 200 * (j : ℝ) ≤ 200 * (y k n : ℝ) := hn.trans hy.2
  have hj : j ≤ y k n := by exact_mod_cast (show (j : ℝ) ≤ y k n by linarith)
  exact hj.trans (Nat.le_self_pow hk.ne' _)

/-- The variable charge in a digit leaf depends on the cube of the rounded root. -/
theorem eventually_y_cube_le (k : ℕ) (hk : 0 < k) : ∀ᶠ n : ℕ in atTop,
    (y k n : ℝ) ^ 3 ≤ 512 * (RefinedBalance.scale k (logSize n)) ^ (3 / (k : ℝ)) := by
  filter_upwards [eventually_y_bounds k, logSize_tendsto_atTop.eventually_ge_atTop 1] with n h hL
  let x := (base n) ^ (1 / (power k : ℝ))
  have hx : 0 ≤ x := Real.rpow_nonneg (base_nonneg n) _
  have hk' : (k : ℝ) ≠ 0 := (Nat.cast_pos.mpr hk).ne'
  have he : (x ^ k) ^ (3 / (k : ℝ)) = x ^ 3 := by
    rw [← Real.rpow_natCast x k, ← Real.rpow_mul hx,
      show (k : ℝ) * (3 / (k : ℝ)) = 3 by field_simp]
    exact Real.rpow_natCast x 3
  rw [← root_pow_scale k n hL]
  change (y k n : ℝ) ^ 3 ≤ 512 * (x ^ k) ^ (3 / (k : ℝ))
  rw [he]
  calc
    _ ≤ (8 * x) ^ 3 := pow_le_pow_left₀ (Nat.cast_nonneg _) h.1 _
    _ = _ := by ring

end Sudoku.Frontier.RefinedScale
