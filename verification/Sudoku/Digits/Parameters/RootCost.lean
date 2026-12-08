import OAI.Algorithms.SubexponentialSAT.PowerPrograms
import OAI.Algorithms.SubexponentialSAT.ArithmeticExpressionSupport
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring

/-! Cost of one increment, power computation, and conditional replacement
in the integer root loop. The exponent is fixed in the parameter program. -/

namespace Sudoku.Frontier.DigitParamRootCost

open OAI.Algorithms.SubexponentialSAT

def coeff (e : ℕ) : ℕ :=
  100 + 100 * e * (e + 2) +
    (e + 1) * (16 * e.bits.length + 16) + 3 + 9 * e.bits.length + 8 +
    100 * (e + 3)

theorem bound (e b q v : ℕ) (u : List Bool) (hu : u.length ≤ b + 2)
    (hv : v ≤ 1 + e * u.length) :
    100*(b+2)^2 + PowerPrograms.runtimeBound u e.bits + 9*e.bits.length + 8 +
        100*(q+b+u.length+v+1) ≤ coeff e * (q+b+2)^2 := by
  let L := q+b+2
  have hL : 2 ≤ L := by dsimp [L]; omega
  have hb : b+2 ≤ L := by dsimp [L]; omega
  have hu' := hu.trans hb
  have hsq : L ≤ L^2 := by nlinarith
  have htwo : 1 ≤ L^2 := by omega
  have hi : u.length + 1 ≤ 2*L := by omega
  have hj : 2+(e+1)*u.length ≤ (e+2)*L := by
    have he := Nat.mul_le_mul_left (e+1) hu'
    nlinarith only [he, hL]
  have hpow : e * (50 * (u.length+1) * (2+(e+1)*u.length)) ≤
      (100*e*(e+2))*L^2 := by
    calc
      _ ≤ e * (50 * (2*L) * ((e+2)*L)) := by gcongr
      _ = _ := by ring
  have hs : q+b+u.length+v+1 ≤ (e+3)*L^2 := by
    apply le_trans _ (Nat.mul_le_mul_left _ hsq)
    have he := Nat.mul_le_mul_left e hu'
    have heq : L = q+b+2 := rfl
    nlinarith only [he, heq, hv, hu', hL]
  have lift (a : ℕ) : a ≤ a * L^2 := by simpa using Nat.mul_le_mul_left a htwo
  unfold PowerPrograms.runtimeBound PowerPrograms.workBound PowerPrograms.callbackBound
  rw [ArithmeticExpressionSupport.bits_value]
  change _ ≤ coeff e * L^2
  have h := Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
    (Nat.add_le_add (Nat.mul_le_mul_left 100 (Nat.pow_le_pow_left hb 2))
      (Nat.add_le_add (Nat.add_le_add hpow (lift ((e+1)*(16*e.bits.length+16)))) (lift 3)))
      (lift (9*e.bits.length))) (lift 8))
    (Nat.mul_le_mul_left 100 hs)
  exact h.trans_eq (by unfold coeff; ring)

end Sudoku.Frontier.DigitParamRootCost
