import Sudoku.Offset.SimplexRateCompare
import Sudoku.Offset.SimplexRateFactor
import Sudoku.Offset.SimplexSweepSharp
import Sudoku.Offset.SimplexRateOverhead

/-! Explicit logarithmic estimate for the full sparse-board search.
The polynomial work and the extra factors for expanding a local ring
operation are included in the same order bound. -/
namespace Sudoku.Frontier.SimplexRate
open SimplexSize SimplexRateFinal Filter Asymptotics
noncomputable section

private theorem factor_of_board (N : ℕ → ℕ) (D : ℕ)
    (hN : ∀ᶠ b in atTop, N b ≤ D*b^4) :
    (fun b => (N b : ℝ) / 2^(kOf b) * (((kOf b).sqrt : ℝ)+1) * (((kOf b).log2 : ℝ)+1))
      =O[atTop] target := by
  have h : ∀ᶠ b : ℕ in atTop, 16 ≤ b.log2 := by
    filter_upwards [eventually_ge_atTop (2^16 : ℕ)] with b hb
    exact (Nat.le_log2 (by omega)).mpr hb
  exact SimplexRateAsymptotic.factor kOf N D (h.mono fun _ hb => (log_bounds hb).1)
    (h.mono fun _ hb => (log_bounds hb).2) hN

theorem base_sharp : (fun b => (baseBits (kOf b) b : ℝ)) =O[atTop] target := by
  have h := factor_of_board (fun b => b^4) 1 (by simp)
  refine IsBigO.trans ?_ (h.const_mul_left (2:ℝ))
  apply IsBigO.of_norm_eventuallyLE
  filter_upwards with b
  have h' : ((b^4 / 2^(kOf b) : ℕ) : ℝ) ≤ ((b^4 : ℕ) : ℝ) / (2:ℝ)^(kOf b) := by
    rw [le_div_iff₀ (by positivity)]
    exact_mod_cast Nat.div_mul_le_self (b^4) (2^(kOf b))
  rw [Real.norm_of_nonneg (by positivity)]
  unfold baseBits
  rw [Nat.cast_mul, Nat.cast_ofNat]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  exact h'.trans ((le_mul_of_one_le_right (by positivity) (by simp)).trans
    (le_mul_of_one_le_right (by positivity) (by simp)))

theorem cubic_sharp : (fun b : ℕ => (b:ℝ)^3) =O[atTop] target := by
  refine IsBigO.trans ?_ base_sharp
  apply IsBigO.of_norm_eventuallyLE
  filter_upwards [eventually_ge_atTop (2^16 : ℕ)] with b hb
  have hl : 16 ≤ b.log2 := (Nat.le_log2 (by omega)).mpr hb
  have h : b^3 ≤ baseBits (kOf b) b :=
    (base_arith (log_bounds hl).1).trans (Nat.le_mul_of_pos_left _ (by decide : 0 < 2))
  rw [Real.norm_of_nonneg (by positivity)]
  exact_mod_cast h

theorem bits_sharp (C : ℕ) (hc : 64 ≤ C) :
    (fun b => (bits C (kOf b) (M C (kOf b) b) (baseBits (kOf b) b):ℝ))
      =O[atTop] target := by
  have h := factor_of_board (fun b => M C (kOf b) b) 9 (padded C hc)
  refine IsBigO.trans ?_ ((base_sharp).add
    (h.const_mul_left (((4*C+320)*C : ℕ) : ℝ)))
  apply IsBigO.of_norm_eventuallyLE
  filter_upwards with b
  rw [Real.norm_of_nonneg (by positivity)]
  exact compare C (kOf b) (M C (kOf b) b) (baseBits (kOf b) b)

private theorem calls_sharp (C : ℕ) (hc : 64 ≤ C) :
    (fun b => Real.log (((2^bits C (kOf b) (M C (kOf b) b)
      (baseBits (kOf b) b) : ℕ):ℝ)+1)) =O[atTop] target := by
  refine IsBigO.trans ?_ (((bits_sharp C hc).const_mul_left (Real.log 2)).add SimplexSweepSharp.rate)
  apply IsBigO.of_norm_eventuallyLE
  filter_upwards with b
  let e := bits C (kOf b) (M C (kOf b) b) (baseBits (kOf b) b)
  have one : (1:ℝ) ≤ 2^e := one_le_pow₀ (by norm_num)
  have wp : (1:ℝ) ≤ SimplexSweep.work b := by exact_mod_cast SimplexSweep.work_pos b
  rw [Real.norm_of_nonneg (Real.log_nonneg (le_add_of_nonneg_left (Nat.cast_nonneg _)))]
  change Real.log (((2^e : ℕ):ℝ)+1) ≤ Real.log 2 * e + Real.log ((SimplexSweep.work b:ℝ)+1)
  rw [mul_comm (Real.log 2), ← Real.log_pow, ← Real.log_mul (by positivity) (by positivity)]
  push_cast
  exact Real.log_le_log (by positivity) (by nlinarith)

theorem polynomial_sharp (C : ℕ) (hc : 64 ≤ C) (d : ℕ) :
    (fun b => Real.log (((b^d * whole C b : ℕ):ℝ)+1)) =O[atTop] target := by
  refine IsBigO.trans ?_ ((SimplexSweepSharp.rate.const_mul_left ((d+2:ℕ):ℝ)).add (calls_sharp C hc))
  apply IsBigO.of_norm_eventuallyLE
  filter_upwards with b
  rw [Real.norm_of_nonneg (Real.log_nonneg (le_add_of_nonneg_left (Nat.cast_nonneg _)))]
  exact log_allMasks b (2^bits C (kOf b) (M C (kOf b) b) (baseBits (kOf b) b)) d

theorem whole_sharp (C : ℕ) (hc : 64 ≤ C) :
    (fun b => Real.log ((whole C b:ℝ)+1)) =O[atTop] target := by
  simpa only [pow_zero, one_mul] using polynomial_sharp C hc 0

theorem expanded_sharp (C : ℕ) (hc : 64 ≤ C) (c d : ℕ) :
    (fun b => Real.log ((expanded C c d b:ℝ)+1)) =O[atTop] target := by
  have hp := polynomial_sharp C hc d
  refine IsBigO.trans ?_ ((cubic_sharp.const_mul_left ((c:ℝ)*Real.log 2)).add hp)
  apply IsBigO.of_norm_eventuallyLE
  filter_upwards with b
  rw [Real.norm_of_nonneg (Real.log_nonneg (le_add_of_nonneg_left (Nat.cast_nonneg _)))]
  let z := b^d * whole C b
  change Real.log (((2^(c*b^3)*z : ℕ):ℝ)+1) ≤
     (c:ℝ)*Real.log 2*(b:ℝ)^3 + Real.log ((z:ℝ)+1)
  have e : (c:ℝ)*Real.log 2*(b:ℝ)^3 = ((c*b^3:ℕ):ℝ)*Real.log 2 := by push_cast; ring
  rw [e, ← Real.log_pow, ← Real.log_mul (by positivity) (by positivity), mul_add, mul_one,
    Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  exact Real.log_le_log (by positivity)
    (add_le_add le_rfl (one_le_pow₀ (by norm_num)))

theorem bounded_sharp (C : ℕ) (hc : 64 ≤ C) (c d : ℕ) (cost : ℕ → ℕ)
    (bound : ∀ᶠ b in atTop, cost b ≤ expanded C c d b) :
    (fun b => Real.log ((cost b:ℝ)+1)) =O[atTop] target := by
  refine IsBigO.trans ?_ (expanded_sharp C hc c d)
  apply IsBigO.of_norm_eventuallyLE
  filter_upwards [bound] with b hb
  rw [Real.norm_of_nonneg (Real.log_nonneg (le_add_of_nonneg_left (Nat.cast_nonneg _)))]
  exact Real.log_le_log (by positivity) (add_le_add (Nat.cast_le.mpr hb) le_rfl)

end
end Sudoku.Frontier.SimplexRate
