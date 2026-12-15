import Sudoku.Offset.SparseWalshMinor

/-! Expanding the inherited part of the determinant preserves a uniform bound on
the degrees of minors of the active block. The coefficient ring can include
marker polynomials and the earlier truncated interpolation variables. -/

namespace Sudoku.Frontier.SimplexAuxDegree

open Matrix Polynomial Finset

variable {I A K : Type} [CommRing K]

private theorem active {J : Type} (p : J → I ⊕ A) (hp : Function.Injective p)
    (ha : ¬ ∃ i a, p i = .inr a) :
    ∃ v : J → I, Function.Injective v ∧ p = Sum.inl ∘ v := by
  have ht (i : J) : ∃ j, p i = .inl j := by
    cases h : p i with
    | inl j => exact ⟨j,rfl⟩
    | inr a => exact (ha ⟨i,a,h⟩).elim
  choose v hv using ht
  exact ⟨v, fun i j e => hp (by rw [hv, hv, e]), funext hv⟩

private theorem term (z f : K[X]) (r D : ℕ)
    (hz : z.natDegree = 0) (hf : f.natDegree ≤ D) :
    (((-1)^r * z * f : K[X])).natDegree ≤ D := by
  apply natDegree_mul_le.trans
  apply (Nat.add_le_add natDegree_mul_le hf).trans
  have hn := natDegree_C ((-1 : K)^r)
  simpa [hz] using hn

variable (M : Matrix (I ⊕ A) (I ⊕ A) K[X]) (D : ℕ)
    (hr : ∀ i j, (M (.inr i) j).natDegree = 0)
    (hc : ∀ i j, (M i (.inr j)).natDegree = 0)
    (hm : ∀ (J : Type) [Fintype J] [DecidableEq J] (p q : J → I),
      Function.Injective p → Function.Injective q →
      (Matrix.of fun i j => M (.inl (p i)) (.inl (q j))).det.natDegree ≤ D)

include hr hc hm

private theorem finite (n : ℕ) (p q : Fin n → I ⊕ A)
    (hp : Function.Injective p) (hq : Function.Injective q) :
    (M.submatrix p q).det.natDegree ≤ D := by
  induction n with
  | zero => simp
  | succ n ih =>
    by_cases h : ∃ i a, p i = .inr a
    · obtain ⟨i, a, e⟩ := h
      rw [det_succ_row _ i]
      refine natDegree_sum_le_of_forall_le _ _ fun j _ =>
        term _ _ _ _ (by rw [submatrix_apply, e, hr]) ?_
      exact ih (p ∘ i.succAbove) (q ∘ j.succAbove)
        (hp.comp Fin.succAbove_right_injective) (hq.comp Fin.succAbove_right_injective)
    by_cases k : ∃ j b, q j = .inr b
    · obtain ⟨j, b, e⟩ := k
      rw [det_succ_column _ j]
      refine natDegree_sum_le_of_forall_le _ _ fun i _ =>
        term _ _ _ _ (by rw [submatrix_apply, e, hc]) ?_
      exact ih (p ∘ i.succAbove) (q ∘ j.succAbove)
        (hp.comp Fin.succAbove_right_injective) (hq.comp Fin.succAbove_right_injective)
    obtain ⟨v, hv, rfl⟩ := active p hp h
    obtain ⟨w, hw, rfl⟩ := active q hq k
    exact hm _ v w hv hw

/-- Every minor of the full matrix has the same degree bound. -/
theorem minor {J : Type} [Fintype J] [DecidableEq J] (p q : J → I ⊕ A)
    (hp : Function.Injective p) (hq : Function.Injective q) :
    (M.submatrix p q).det.natDegree ≤ D := by
  let e := (Fintype.equivFin J).symm
  rw [← Matrix.det_submatrix_equiv_self e]
  exact finite M D hr hc hm _ (p ∘ e) (q ∘ e) (hp.comp e.injective) (hq.comp e.injective)

/-- In particular the determinant used at a recursive call has degree ≤ D. -/
theorem full [Fintype I] [Fintype A] [DecidableEq I] [DecidableEq A] :
    M.det.natDegree ≤ D :=
  minor M D hr hc hm id id Function.injective_id Function.injective_id

end Sudoku.Frontier.SimplexAuxDegree
