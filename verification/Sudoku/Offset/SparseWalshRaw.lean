import Mathlib

/-! Uniqueness of polynomial reconstruction from jets of uniform order. -/
namespace Sudoku.Frontier.SparseWalshRaw

open Finset Polynomial

theorem uniqueFromJets (s : Finset ℚ) (h : ℕ) {f g : ℚ[X]}
    (hf : f.natDegree < s.card * h) (hg : g.natDegree < s.card * h)
    (agree : ∀ t ∈ s, (X - C t)^h ∣ f - g) : f = g := by
  by_contra hn
  have nz := sub_ne_zero.mpr hn
  have le : s.card * h ≤ (f-g).natDegree := by
    calc
      _ = ∑ _t ∈ s, h := by simp
      _ ≤ ∑ t ∈ s, (f-g).roots.count t := by
        refine sum_le_sum fun t ht => ?_
        rw [count_roots, le_rootMultiplicity_iff nz]
        exact agree t ht
      _ ≤ ∑ t ∈ s ∪ (f-g).roots.toFinset, (f-g).roots.count t :=
        sum_le_sum_of_subset (subset_union_left)
      _ = (f-g).roots.card :=
        Multiset.sum_count_eq_card fun t ht => mem_union_right _ (Multiset.mem_toFinset.mpr ht)
      _ ≤ _ := card_roots' _
  exact (not_lt_of_ge le) ((natDegree_sub_le _ _).trans_lt (max_lt hf hg))

end Sudoku.Frontier.SparseWalshRaw
