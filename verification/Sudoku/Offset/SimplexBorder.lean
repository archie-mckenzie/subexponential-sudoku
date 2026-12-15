import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Data.Fintype.Powerset

/-! The expansion of a low-rank update by bordered determinants.
Directions of combined cost at least the truncation order disappear. -/
namespace Sudoku.Frontier.SimplexBorder
open Matrix Finset
variable {R I D : Type*} [CommRing R] [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]

def border (A : Matrix I I R) (U : Matrix I D R) (V : Matrix D I R) (s : Finset D) :
    Matrix (I ⊕ ↥s) (I ⊕ ↥s) R :=
  Matrix.fromBlocks A (U.submatrix id Subtype.val) (-(V.submatrix Subtype.val id)) 0

section
variable (x : I → I ⊕ D → R) (u v : D → I ⊕ D → R)

private def work (t s : Finset D) : Matrix (I ⊕ D) (I ⊕ D) R :=
  Matrix.of (Sum.elim x fun d =>
    if d ∈ t then u d + v d else if d ∈ s then u d else v d)

private theorem split (t s : Finset D) (hs : Disjoint t s) :
    (work x u v t s).det =
      ∑ b ∈ t.powerset, (work x u v ∅ (b ∪ s)).det := by
  induction t using Finset.induction_on generalizing s with
  | empty => simp
  | @insert d t hd ih =>
    obtain ⟨hds,h⟩ := Finset.disjoint_insert_left.mp hs
    have hw :
        work x u v (insert d t) s =
          (work x u v t s).updateRow (.inr d) (u d + v d) := by
      ext (i|j) k
      · simp [work, updateRow_apply]
      · by_cases hj : j = d
        · subst j; simp [work]
        · simp [work, updateRow_apply, hj]
    have hw' :
        (work x u v t s).updateRow (.inr d) (u d) =
          work x u v t (insert d s) := by
      ext (i|j) k
      · simp [work, updateRow_apply]
      · by_cases hj : j = d
        · subst j; simp [work, hd]
        · simp [work, updateRow_apply, hj]
    have hv : (work x u v t s).updateRow (.inr d) (v d) = work x u v t s := by
      exact (show v d = (work x u v t s) (.inr d) by ext; simp [work, hd, hds]) ▸
        updateRow_eq_self (work x u v t s) (.inr d)
    rw [hw,det_updateRow_add, hw', hv, add_comm, sum_powerset_insert hd, ih s h,
      ih (insert d s) (by simp [hd,h])]
    simp [Finset.insert_union,Finset.union_insert]
end

theorem add_rows (x : I → I ⊕ D → R) (u v : D → I ⊕ D → R) :
    (Matrix.of (Sum.elim x fun d => u d + v d)).det =
       ∑ s : Finset D, (Matrix.of (Sum.elim x fun d => if d ∈ s then u d else v d)).det := by
  simpa [work] using split x u v univ ∅ (by simp)


section
variable (A : Matrix I I R) (U : Matrix I D R) (V : Matrix D I R)

private def top (i : I) : I ⊕ D → R := Sum.elim (A i) (U i)
private def left (d : D) : I ⊕ D → R := Sum.elim (fun i => -V d i) (fun _ => 0)
private def right (d : D) : I ⊕ D → R :=
  Sum.elim (fun _ => 0) (fun d' => if d = d' then 1 else 0)

private theorem selected (s : Finset D) :
    (Matrix.of (Sum.elim (top A U) fun d => if d ∈ s then left V d else right d)).det =
      (border A U V s).det := by
  let J := {d // d ∉ s}
  let e : (I ⊕ ↥s) ⊕ J ≃ I ⊕ D :=
    (Equiv.sumAssoc I _ _).trans (Equiv.sumCongr (Equiv.refl _) (Equiv.sumCompl (· ∈ s)))
  let W : Matrix (I ⊕ ↥s) J R := Matrix.of fun i d =>
    Sum.elim (fun a => U a d.1) (fun _ => 0) i
  let M : Matrix (I ⊕ D) (I ⊕ D) R :=
    Matrix.of (Sum.elim (top A U) fun d => if d ∈ s then left V d else right d)
  have rep : M.submatrix e e = Matrix.fromBlocks (border A U V s) W 0 1 := by
    ext ((i|i)|i) ((j|j)|j)
    all_goals simp [M, e, W, border, top, left, right, J, Matrix.one_apply, Subtype.ext_iff]
    all_goals simp only [ite_eq_right i.property, Sum.elim_inl, Sum.elim_inr]
    have hne : i.val ≠ j.val := fun h => i.property (h.symm ▸ j.property)
    simp [hne]
  change M.det = _
  rw [← det_submatrix_equiv_self e, rep, det_fromBlocks_zero₂₁, det_one, mul_one]

theorem expand :
    (A + U * V).det = ∑ s : Finset D, (border A U V s).det := by
  have hm : Matrix.fromBlocks A U (-V) (1 : Matrix D D R) =
      Matrix.of (Sum.elim (top A U) fun d => left V d + right d) := by
    ext (i|i) (j|j) <;> simp [top,left,right,Matrix.one_apply]
  have h := Matrix.det_fromBlocks_one₂₂ A U (-V)
  rw [Matrix.mul_neg,sub_neg_eq_add,hm, add_rows] at h
  rw [← h]
  exact sum_congr rfl fun s _ => selected A U V s


omit [Fintype D] in
/-- Every selected direction contributes its factor to the determinant. -/
theorem divisible (ε : R) (cost : D → ℕ)
    (div : ∀ i d, ε ^ (cost d) ∣ U i d) (s : Finset D) :
    ε ^ (∑ d ∈ s, cost d) ∣ (border A U V s).det := by
  choose Q hQ using div
  let f : I ⊕ ↥s → R := Sum.elim (fun _ => 1) (fun d => ε ^ cost d.1)
  let M := border A (Matrix.of Q) V s
  have mat : border A U V s = Matrix.of (fun i j => f j * M i j) := by
    ext (i|i) (j|j) <;> simp [M,f,border,hQ]
  have pf : (∏ i, f i) = ε ^ (∑ d ∈ s, cost d) := by
    rw [Fintype.prod_sum_type]
    simp [f, prod_pow_eq_pow_sum]
    rw [sum_attach s cost]
  rw [mat, det_mul_row, pf]
  exact dvd_mul_right _ _

theorem truncated (ε : R) (H : ℕ) (cost : D → ℕ)
    (nil : ε ^ H = 0) (div : ∀ i d, ε ^ (cost d) ∣ U i d) :
    (A + U * V).det =
      ∑ s ∈ univ.filter (fun s : Finset D => (∑ d ∈ s, cost d) < H), (border A U V s).det := by
  rw [expand]
  symm
  refine sum_subset (filter_subset _ _) fun s hs hn => ?_
  have h : H ≤ ∑ d ∈ s, cost d := le_of_not_gt fun h => hn (mem_filter.mpr ⟨hs,h⟩)
  have dv := (pow_dvd_pow ε h).trans (divisible A U V ε cost div s)
  rwa [nil,zero_dvd_iff] at dv

end

end Sudoku.Frontier.SimplexBorder
