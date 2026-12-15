import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Pi

/-! Splitting auxiliary rows and columns. A permutation determines both
assignments, even if some entries on that permutation vanish. An auxiliary
row meeting an auxiliary column is always assigned to the false child. -/

namespace Sudoku.Frontier.SimplexColorExpand
open Finset Matrix

variable {K I A : Type*} [CommRing K]

def block (M : Matrix (I ⊕ A) (I ⊕ A) K) (c : I → Bool) (a b : A → Bool) :
    Matrix (I ⊕ A) (I ⊕ A) K :=
  Matrix.of fun i j => match i, j with
    | .inl x, .inl y => if c x = c y then M i j else 0
    | .inl x, .inr t => if c x = b t then M i j else 0
    | .inr s, .inl y => if a s = c y then M i j else 0
    | .inr s, .inr t => if a s = false ∧ b t = false then M i j else 0

theorem cross (M : Matrix (I ⊕ A) (I ⊕ A) K) (c : I → Bool) (a b : A → Bool)
    {i j : I ⊕ A} (h : Sum.elim c a i ≠ Sum.elim c b j) :
    block M c a b i j = 0 := by
  cases i <;> cases j <;> simp only [Sum.elim_inl, Sum.elim_inr, block, Matrix.of_apply] at *
  all_goals apply ite_eq_right
  all_goals first | exact h | exact fun h' => h (h'.1.trans h'.2.symm)

private def shade (c : I → Bool) : I ⊕ A → Bool := Sum.elim c (fun _ => false)

private def rowColor (c : I → Bool) (σ : Equiv.Perm (I ⊕ A)) (s : A) :=
  shade c (σ.symm (.inr s))

private def colColor (c : I → Bool) (σ : Equiv.Perm (I ⊕ A)) (t : A) :=
  shade c (σ (.inr t))

private theorem hit (M : Matrix (I ⊕ A) (I ⊕ A) K) (c : I → Bool)
    (h : ∀ i j, c i ≠ c j → M (.inl i) (.inl j) = 0)
    (σ : Equiv.Perm (I ⊕ A)) (j : I ⊕ A) :
    block M c (rowColor c σ) (colColor c σ) (σ j) j = M (σ j) j := by
  have aux (i j : I ⊕ A) (e : σ j = i) :
      block M c (rowColor c σ) (colColor c σ) i j = M i j := by
    have f : σ.symm i = j := σ.symm_apply_eq.mpr e.symm
    cases i <;> cases j <;> simp [block, rowColor, colColor, shade, e, f]
    intro hn
    exact (h _ _ hn).symm
  exact aux _ _ rfl

variable [Fintype I] [Fintype A]

private theorem wrongRow (M : Matrix (I ⊕ A) (I ⊕ A) K) (c : I → Bool)
    (σ : Equiv.Perm (I ⊕ A)) (a b : A → Bool) (ha : a ≠ rowColor c σ) :
    (∏ j, block M c a b (σ j) j) = 0 := by
  have : ∃ s, a s ≠ rowColor c σ s := Function.ne_iff.mp ha
  obtain ⟨s, hs⟩ := this
  apply prod_eq_zero (mem_univ (σ.symm (.inr s)))
  rw [σ.apply_symm_apply]
  unfold rowColor at hs
  cases e : σ.symm (.inr s) <;> simp [e, shade] at hs <;> simp [block,hs]

private theorem wrongCol (M : Matrix (I ⊕ A) (I ⊕ A) K) (c : I → Bool)
    (σ : Equiv.Perm (I ⊕ A)) (a b : A → Bool) (hb : b ≠ colColor c σ) :
    (∏ j, block M c a b (σ j) j) = 0 := by
  obtain ⟨t, ht⟩ := Function.ne_iff.mp hb
  apply prod_eq_zero (mem_univ (.inr t))
  unfold colColor at ht
  cases e : σ (.inr t) <;> simp only [e, shade, Sum.elim_inl, Sum.elim_inr] at ht
  · simp [block, Ne.symm ht]
  · simp [block, ht]

variable [DecidableEq I] [DecidableEq A]

theorem expand (M : Matrix (I ⊕ A) (I ⊕ A) K) (c : I → Bool)
    (h : ∀ i j, c i ≠ c j → M (.inl i) (.inl j) = 0) :
    M.det = ∑ a : A → Bool, ∑ b : A → Bool, (block M c a b).det := by
  simp_rw [Matrix.det_apply]
  conv_rhs =>
    enter [2, a]
    rw [sum_comm]
  rw [sum_comm (s := (univ : Finset (A → Bool)))]
  refine sum_congr rfl fun σ _ => ?_
  rw [sum_eq_single (rowColor c σ)]
  · rw [sum_eq_single (colColor c σ)]
    · simp_rw [hit M c h σ]
    · intro b _ hb
      rw [wrongCol M c σ _ b hb, smul_zero]
    · simp
  · intro a _ ha
    refine sum_eq_zero fun b _ => ?_
    rw [wrongRow M c σ a b ha, smul_zero]
  · simp

end Sudoku.Frontier.SimplexColorExpand
