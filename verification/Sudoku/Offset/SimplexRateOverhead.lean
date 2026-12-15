import Sudoku.Offset.SimplexRateLeaf
import Sudoku.Offset.SimplexRateFinal

/-! Allow an additional fixed power of 2^(b^3) per charged operation.
This can pay, for example, for nested Taylor arithmetic and polynomial
array processing when expanding the operations on the compressed rings. -/
namespace Sudoku.Frontier.SimplexRate
open SimplexSize SimplexRateFinal Filter Asymptotics
noncomputable section

def whole (C b : ℕ) := total C b (baseBits (kOf b) b)

theorem whole_rate (C : ℕ) (hc : 64 ≤ C) :
    (fun b => Real.log ((whole C b:ℝ)+1)) =o[atTop]
      (fun b => CSPRate.exponent (4*b^4)) :=
  SimplexRateFinal.rate C hc _ base_rate

theorem cubic_rate : (fun b : ℕ => (b:ℝ)^3) =o[atTop]
    (fun b => CSPRate.exponent (4*b^4)) := by
  refine IsBigO.trans_isLittleO ?_ base_rate
  apply IsBigO.of_norm_eventuallyLE
  filter_upwards [eventually_ge_atTop (2^16 : ℕ)] with b hb
  have hl : 16 ≤ b.log2 := (Nat.le_log2 (by omega)).mpr hb
  have h : b^3 ≤ baseBits (kOf b) b :=
    (base_arith (log_bounds hl).1).trans (Nat.le_mul_of_pos_left _ (by decide : 0 < 2))
  rw [Real.norm_of_nonneg (by positivity)]
  exact_mod_cast h

def expanded (C c d b : ℕ) := 2^(c*b^3) * (b^d * whole C b)

theorem expanded_rate (C : ℕ) (hc : 64 ≤ C) (c d : ℕ) :
    (fun b => Real.log ((expanded C c d b:ℝ)+1)) =o[atTop]
      (fun b => CSPRate.exponent (4*b^4)) := by
  have hp := polynomial_rate C hc _ base_rate d
  refine IsBigO.trans_isLittleO ?_ ((cubic_rate.const_mul_left ((c:ℝ)*Real.log 2)).add hp)
  apply IsBigO.of_norm_eventuallyLE
  filter_upwards with b
  rw [Real.norm_of_nonneg (Real.log_nonneg (by
    have := Nat.cast_nonneg (α := ℝ) (expanded C c d b); linarith))]
  let z := b^d * whole C b
  change Real.log (((2^(c*b^3)*z : ℕ):ℝ)+1) ≤
     (c:ℝ)*Real.log 2*(b:ℝ)^3 + Real.log ((z:ℝ)+1)
  have e : (c:ℝ)*Real.log 2*(b:ℝ)^3 = ((c*b^3:ℕ):ℝ)*Real.log 2 := by push_cast; ring
  rw [e, ← Real.log_pow, ← Real.log_mul (by positivity) (by positivity), mul_add, mul_one,
    Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  exact Real.log_le_log (by positivity)
    (add_le_add le_rfl (one_le_pow₀ (by norm_num)))

theorem bounded_rate (C : ℕ) (hc : 64 ≤ C) (c d : ℕ) (cost : ℕ → ℕ)
    (bound : ∀ᶠ b in atTop, cost b ≤ expanded C c d b) :
    (fun b => Real.log ((cost b:ℝ)+1)) =o[atTop]
      (fun b => CSPRate.exponent (4*b^4)) := by
  refine IsBigO.trans_isLittleO ?_ (expanded_rate C hc c d)
  apply IsBigO.of_norm_eventuallyLE
  filter_upwards [bound] with b hb
  rw [Real.norm_of_nonneg (Real.log_nonneg (by
    have := Nat.cast_nonneg (α := ℝ) (cost b); linarith))]
  exact Real.log_le_log (by positivity) (add_le_add (Nat.cast_le.mpr hb) le_rfl)

end
end Sudoku.Frontier.SimplexRate
