import Sudoku.Offset.SimplexRateAsymptotic
import Sudoku.Offset.SimplexRateTarget

/-! The finite dyadic budget also has an explicit upper scale for every
sufficiently large board side. -/
namespace Sudoku.Frontier.SimplexRateAsymptotic

open Filter Asymptotics SparseSchedule
open private one_log from Sudoku.Offset.SimplexRateAsymptotic

theorem factor_bound {b k M C : ℕ} (hb : 0 < b) (hk : 1 ≤ k)
    (lo : 16 * 2^(2*k) ≤ b.log2) (hi : b.log2 < 64 * 2^(2*k))
    (hm : M ≤ C * b^4) :
    (M : ℝ) / 2^k * ((k.sqrt : ℝ)+1) * ((k.log2 : ℝ)+1) ≤
      (160 * C:ℝ) * SimplexRate.target b := by
  let L := logSize (4*b^4)
  let D := Real.log L
  obtain ⟨ha,hz⟩ := log_bounds hb lo hi
  change (k:ℝ) ≤ D at ha
  change Real.sqrt L ≤ 20 * 2^k at hz
  have hl : 0 < L := Real.log_pos
    (by have := Nat.cast_nonneg (α := ℝ) (4*b^4); linarith)
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hd : 0 < D := by linarith
  have hs : (k.sqrt:ℝ) + 1 ≤ 2 * Real.sqrt D := by
    have h : (k.sqrt:ℝ) ≤ Real.sqrt D := by
      rw [Real.le_sqrt (by positivity) hd.le]
      exact (show (k.sqrt:ℝ)^2 ≤ k by exact_mod_cast Nat.sqrt_le' k).trans ha
    have h₁ : 1 ≤ Real.sqrt D := by
      rw [Real.le_sqrt (by norm_num) hd.le, one_pow]
      exact hk'.trans ha
    linarith
  have hg : (k.log2:ℝ)+1 ≤ 4 * Real.log (2+D) := by
    have h₁ := Real.log_le_log (by norm_num : (0:ℝ) < 2)
      (show 2 ≤ 2+D by linarith)
    have h₂ := Real.log_le_log (by linarith : (0:ℝ) < k)
      (show (k:ℝ) ≤ 2+D by linarith)
    linarith [one_log hk, Real.log_two_gt_d9]
  have hh : (M:ℝ) / 2^k ≤ (C:ℝ)*b^4 * (20 / Real.sqrt L) := by
    have h₁ : (M:ℝ) ≤ (C:ℝ)*b^4 := by exact_mod_cast hm
    rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (Real.sqrt_pos_of_pos hl)]
    exact (mul_le_mul h₁ hz (by positivity) (by positivity)).trans_eq (mul_assoc _ _ _).symm
  change _ ≤ 160 * (C:ℝ) * ((b:ℝ)^4 * Real.sqrt (D/L) * Real.log (2+D))
  rw [Real.sqrt_div hd.le]
  exact (mul_le_mul (mul_le_mul hh hs (by positivity) (by positivity)) hg
    (by positivity) (by positivity)).trans_eq (by ring)

theorem factor (k M : ℕ → ℕ) (C : ℕ)
    (hlo : ∀ᶠ b in atTop, 16 * 2^(2*k b) ≤ b.log2)
    (hhi : ∀ᶠ b in atTop, b.log2 < 64 * 2^(2*k b))
    (hm : ∀ᶠ b in atTop, M b ≤ C * b^4) :
    (fun b => (M b : ℝ) / 2^(k b) * (((k b).sqrt : ℝ)+1) * (((k b).log2 : ℝ)+1))
      =O[atTop] SimplexRate.target := by
  apply IsBigO.of_bound (160 * C : ℝ)
  filter_upwards [hlo,hhi,hm,eventually_gt_atTop (0:ℕ),
    (grows k hhi).eventually_ge_atTop 1] with b lo hi m hb hk
  rw [Real.norm_of_nonneg (by positivity), Real.norm_eq_abs]
  exact (factor_bound hb hk lo hi m).trans (mul_le_mul_of_nonneg_left
    (le_abs_self _) (by positivity))

end Sudoku.Frontier.SimplexRateAsymptotic
