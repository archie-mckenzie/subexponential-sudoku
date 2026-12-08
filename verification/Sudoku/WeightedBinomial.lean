import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Basic.Real.Basic

/-!
# A generating-function bound for small subsets

Weighting a subset of cardinality at most `r` by `t^r`, for `0 ≤ t ≤ 1`,
can only decrease its usual generating-function weight. This provides the
elementary combinatorial input to the container entropy bound.
-/

namespace Sudoku.WeightedBinomial

open scoped BigOperators

theorem weighted_partial_sum_le (n r : ℕ) (hr : r ≤ n) (t : ℝ)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (∑ j ∈ Finset.range (r + 1), (n.choose j : ℝ)) * t ^ r ≤ (1 + t) ^ n := by
  calc
    _ = ∑ j ∈ Finset.range (r + 1), (n.choose j : ℝ) * t ^ r :=
      Finset.sum_mul _ _ _
    _ ≤ ∑ j ∈ Finset.range (r + 1), (n.choose j : ℝ) * t ^ j := by
      apply Finset.sum_le_sum
      intro j hj
      have hjr : j ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one ht0 ht1 hjr) (Nat.cast_nonneg _)
    _ ≤ ∑ j ∈ Finset.range (n + 1), (n.choose j : ℝ) * t ^ j := by
      apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.succ_le_succ hr))
      intro j _ _
      exact mul_nonneg (Nat.cast_nonneg _) (pow_nonneg ht0 _)
    _ = (t + 1) ^ n := by
      rw [add_pow]
      simp only [one_pow, mul_one]
      apply Finset.sum_congr rfl
      intro j _
      exact mul_comm _ _
    _ = (1 + t) ^ n := by rw [add_comm t 1]

end Sudoku.WeightedBinomial
