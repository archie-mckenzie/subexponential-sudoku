import Mathlib.Analysis.SpecialFunctions.Pow.NthRootLemmas
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! A bounded tabulation can compute quotient and integer root by counting
the positive integers whose product or power stays below the input. -/

namespace Sudoku.Frontier.DigitWireAdvancedArithmetic

private theorem count_prefix (x z : ℕ) (hz : z ≤ x) :
    (∑ i : Fin x, if i.val + 1 ≤ z then 1 else 0) = z := by
  rw [Fin.sum_univ_eq_sum_range fun i => if i + 1 ≤ z then (1 : ℕ) else 0,
    Finset.sum_boole]
  have h : (Finset.range x).filter (fun i => i + 1 ≤ z) = Finset.range z := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  simp [h]

theorem count_div (x y : ℕ) (hy : 0 < y) :
    (∑ i : Fin x, if (i.val + 1) * y ≤ x then 1 else 0) = x / y := by
  simp_rw [← Nat.le_div_iff_mul_le hy]
  exact count_prefix x _ (Nat.div_le_self x y)

theorem count_root (k x : ℕ) (hk : 0 < k) :
    (∑ i : Fin x, if (i.val + 1) ^ k ≤ x then 1 else 0) = Nat.nthRoot k x := by
  simp_rw [← Nat.le_nthRoot_iff hk.ne']
  exact count_prefix x _ ((Nat.le_self_pow hk.ne' _).trans (Nat.pow_nthRoot_le (.inl hk.ne')))

end Sudoku.Frontier.DigitWireAdvancedArithmetic
