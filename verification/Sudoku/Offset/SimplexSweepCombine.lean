import Sudoku.Offset.SimplexSweepRate

/-! Combining the weighted enumeration and the degree truncation budgets,
including arbitrary polynomial overhead in both factors and the block side. -/
namespace Sudoku.Frontier.SimplexSweepCombine

open Filter Asymptotics
open private enumeration_pos from Sudoku.Offset.PackedExceptionSchedule

theorem small (c d : ℕ) (W : ℕ → ℕ)
    (bound : ∀ᶠ b : ℕ in atTop, W b ≤ c * ((b+1) *
      PackedExceptionSchedule.enumeration (4*b^4) * ((b^6+1) ^ SimplexSweepRate.fuel b)) ^ d) :
    (fun b : ℕ => Real.log ((W b:ℝ)+1)) =o[atTop] (fun b => CSPRate.exponent (4*b^4)) := by
  let P (b : ℕ) := c * (b+1)^d
  let E (b : ℕ) := PackedExceptionSchedule.enumeration (4*b^4)
  let R (b : ℕ) := (b^6+1) ^ SimplexSweepRate.fuel b
  have hn : Tendsto (fun b : ℕ => 4*b^4) atTop atTop :=
    tendsto_atTop_mono (fun b => show b^4 ≤ 4*b^4 by omega) (tendsto_pow_atTop (by decide))
  have pc := DensityScale.polynomial (P := P) c d (Eventually.of_forall (fun _ => le_rfl))
  have ec := (PackedExceptionSchedule.enumeration_small.comp_tendsto hn).const_mul_left (d:ℝ)
  have rc := SimplexSweepRate.branch_small.const_mul_left (d:ℝ)
  apply IsBigO.trans_isLittleO _ ((pc.add ec).add rc)
  apply IsBigO.of_norm_eventuallyLE
  filter_upwards [bound] with b hb
  have he : 1 ≤ (E b:ℝ) := by exact_mod_cast (enumeration_pos _)
  have hr : 1 ≤ (R b:ℝ) := by
    exact_mod_cast Nat.one_le_pow (SimplexSweepRate.fuel b) (b^6+1) (by omega)
  have hp : (W b:ℝ) ≤ (P b:ℝ) * ((E b:ℝ) ^ d * (R b:ℝ) ^ d) := by
    have hN : W b ≤ P b * (E b ^ d * R b ^ d) := by
      apply hb.trans_eq
      dsimp [P,E,R]
      rw [mul_pow, mul_pow]
      ring
    exact_mod_cast hN
  have hs : (W b:ℝ) + 1 ≤ ((P b:ℝ)+1) * ((E b:ℝ) ^ d * (R b:ℝ) ^ d) := by
    rw [add_mul, one_mul]
    exact add_le_add hp (one_le_mul_of_one_le_of_one_le (one_le_pow₀ he) (one_le_pow₀ hr))
  have ep : 0 < (E b:ℝ) := zero_lt_one.trans_le he
  have rp : 0 < (R b:ℝ) := zero_lt_one.trans_le hr
  have hlog := Real.log_le_log (by positivity : 0 < (W b:ℝ)+1) hs
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_pow, Real.log_pow, ← add_assoc] at hlog
  rw [Real.norm_eq_abs,abs_of_nonneg (Real.log_nonneg (by
    linarith [Nat.cast_nonneg (α:=ℝ) (W b)] : (1:ℝ) ≤ (W b:ℝ)+1))]
  exact hlog

end Sudoku.Frontier.SimplexSweepCombine
