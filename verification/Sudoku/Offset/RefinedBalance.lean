import Sudoku.Offset.RefinedBalanceDefs

/-! At fixed digit width, the entropy term costs one logarithm and the SAT
term costs two. Paying attention to this difference gives a smaller certified
exponent than balancing just the powers of the input logarithm. -/

namespace Sudoku.Frontier.RefinedBalance

open Filter Asymptotics SparseSchedule
open scoped Topology
open LeafRateDigits (gain)

theorem scale_pos (k : ℕ) {L : ℝ} (hL : 1 < L) : 0 < scale k L := by
  have hD := Real.log_pos hL
  have h := zero_lt_one.trans hL
  unfold scale
  positivity

theorem rate_pos (k : ℕ) {L : ℝ} (hL : 1 < L) : 0 < rate k L := by
  have hD := Real.log_pos hL
  have h := zero_lt_one.trans hL
  unfold rate
  positivity

theorem entropy_identity (k : ℕ) {L : ℝ} (hL : 1 < L) :
    Real.log L / scale k L = rate k L := by
  unfold scale rate
  rw [Real.rpow_add (Real.log_pos hL), Real.rpow_one, div_div_eq_mul_div]

theorem sat_identity (k : ℕ) (hk : 0 < k) {L : ℝ} (hL : 1 < L) :
    (scale k L) ^ (3 / (k : ℝ)) * (Real.log L)^2 / Real.sqrt L = rate k L := by
  let a := gain k
  let z := 3 / (k : ℝ)
  let D := Real.log L
  have h := zero_lt_one.trans hL
  have hd : 0 < D := Real.log_pos hL
  have hk' : 0 < (k : ℝ) := Nat.cast_pos.mpr hk
  have ha : a * z + a = 1/2 := by
    dsimp [a, z, gain]
    field_simp
    ring
  have hroot : Real.sqrt L = L^(a*z) * L^a := by
    rw [← Real.rpow_add h, Real.sqrt_eq_rpow, ha]
  have hlog : D^2 = D^((2*a)*z) * D^(1+2*a) := by
    rw [← Real.rpow_add hd, show (2*a)*z + (1+2*a) = 2 by linarith only [ha],
      Real.rpow_two]
  change (L^a / D^(2*a))^z * D^2 / Real.sqrt L = D^(1+2*a) / L^a
  rw [Real.div_rpow (Real.rpow_nonneg h.le _) (Real.rpow_nonneg hd.le _),
    ← Real.rpow_mul h.le, ← Real.rpow_mul hd.le, hroot, hlog]
  field_simp

theorem cost_scale_le (k : ℕ) (hk : 0 < k) {L : ℝ} (hL : 2 ≤ L)
    (hd : 1 ≤ Real.log L) : cost k L (scale k L) ≤ 3 * rate k L := by
  have h1 : 1 < L := by linarith
  have ha := LeafRateDigits.gain_pos k hk
  have hs : scale k L ≤ L := by
    apply le_trans (div_le_self (Real.rpow_nonneg (by linarith : 0 ≤ L) _)
      (Real.one_le_rpow hd (by positivity : 0 ≤ 2 * gain k)))
    simpa using Real.rpow_le_rpow_of_exponent_le h1.le
      (show gain k ≤ 1 by linarith [LeafRateDigits.gain_lt_half k])
  have hsp := scale_pos k h1
  have hlog : Real.log (scale k L + 1) ≤ 2 * Real.log L := by
    have hle : scale k L + 1 ≤ L^2 := by nlinarith [sq_nonneg (L - 2)]
    simpa [Real.log_pow] using Real.log_le_log (by linarith) hle
  unfold cost
  rw [sat_identity k hk h1, ← entropy_identity k h1]
  linarith only [div_le_div_of_nonneg_right hlog hsp.le,
    show 2 * Real.log L / scale k L = 2 * (Real.log L / scale k L) by ring]

/-- At the same fixed digit count the new bound saves a diverging factor. -/
theorem rate_isLittleO (k : ℕ) :
    (fun n => rate k (logSize n)) =o[atTop] LeafRateDigits.rate k := by
  let δ := 1 - 2 * gain k
  have hp : 0 < δ := by dsimp [δ]; linarith [LeafRateDigits.gain_lt_half k]
  have ht := (tendsto_rpow_neg_atTop hp).comp (Real.tendsto_log_atTop.comp logSize_tendsto_atTop)
  have ho := ((isLittleO_one_iff ℝ).mpr ht).mul_isBigO (isBigO_refl (LeafRateDigits.rate k) atTop)
  refine ho.congr' ?_ ?_
  · filter_upwards [logSize_tendsto_atTop.eventually_gt_atTop 1] with n hn
    change (Real.log (logSize n))^(-δ) * ((Real.log (logSize n))^2 / _) = _
    rw [← mul_div_assoc, ← Real.rpow_two, ← Real.rpow_add (Real.log_pos hn),
      show -δ + 2 = 1 + 2 * gain k by dsimp [δ]; ring]
    rfl
  · filter_upwards with n
    simp

end Sudoku.Frontier.RefinedBalance
