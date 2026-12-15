import Sudoku.Offset.SimplexOffsetBits
import Sudoku.Offset.SimplexOffsetPayload
import Sudoku.Offset.SimplexOffsetRecovery

/-!
Exact root matrix for offset routing, with arbitrary finite monomial
coordinates. The requests can be selected independently in each row.
Primary equality fixes the whole word, while the packet preserves the
monomial index. Secondary equality fixes the tag by packet separation.
-/
namespace Sudoku.Frontier.SimplexOffset.Buckets

open SimplexOffsetBits SimplexOffsetRecovery Polynomial
open scoped Classical
noncomputable section

variable {I J R A P Q : Type} {K u : ℕ}
  (d : Buckets J R (Word u × A) P Q K)
  (owner : R → Word u) (mask : P → Word u)

def hamming (l : J) : ℕ := wt (d.coord l).1

def kernel (r : R) (g : Word u × A) : ℚ :=
  if g.2 = (d.coord (d.tgt r)).2
  then bitKernel (owner r) (mask (d.packet r)) g.1
  else 0

def matrix (pick : I → R) (f : I → J) : Matrix I I ℚ[X] :=
  Matrix.of fun i l => d.entry (d.kernel owner mask) (pick i) (f l)

theorem matrix_factor [Fintype A] [Fintype P] (pick : I → R) (f : I → J) :
    d.matrix owner mask pick f =
      (d.rows (d.kernel owner mask) * d.lift).submatrix pick f := by
  ext i l : 1
  exact (d.factor _ _ _).symm

variable (align : ∀ r, mask (d.packet r) =
    SimplexOffsetBits.xor (owner r) (d.coord (d.tgt r)).1)

include align in
theorem kernel_diag (r : R) :
    d.kernel owner mask r (d.coord (d.tgt r)) ^ 2 = 1 := by
  have h := SimplexOffsetBits.diag (owner r) (mask (d.packet r))
  rw [align, xor_cancel] at h
  simpa [kernel,align] using h

include align in
theorem kernel_support (r : R) (l : J) (h : d.kernel owner mask r (d.coord l) ≠ 0) :
    d.hamming l ≤ d.hamming (d.tgt r) ∧
    (d.hamming l = d.hamming (d.tgt r) → d.coord l = d.coord (d.tgt r)) := by
  have ha : (d.coord l).2 = (d.coord (d.tgt r)).2 := by
    by_contra hn
    simp [kernel,hn] at h
  rw [kernel, ite_eq_left ha] at h
  have h₁ := SimplexOffsetBits.below _ _ _ h
  have h₂ := SimplexOffsetBits.strict _ _ _ h
  rw [align, xor_cancel] at h₁ h₂
  exact ⟨h₁, fun he => Prod.ext (h₂ he) ha⟩

theorem entry_support (r : R) (l : J)
    (h : d.entry (d.kernel owner mask) r l ≠ 0) :
    d.hit (d.packet r) (d.tag l) ∧ d.kernel owner mask r (d.coord l) ≠ 0 := by
  unfold entry at h
  split at h
  · rename_i hh
    refine ⟨hh, fun he => ?_⟩
    exact h (by simp [he])
  · contradiction

include align in
/-- This is the two-marker hypothesis of the determinant extractor.
The relabeling f allows a native padded column type with an arbitrary
balanced assignment into packet coordinates. -/
theorem triangular (pick : I → R) (f : I ↪ J) (v : I → I)
    (valid : ∀ i, d.tgt (pick i) = f (v i)) :
    Triangular (d.hamming ∘ f) (d.targetDegree ∘ f) v (d.matrix owner mask pick f) := by
  constructor
  · intro i
    obtain ⟨hh,he⟩ := d.requested (pick i)
    refine ⟨_,d.kernel_diag owner mask align (pick i),?_⟩
    simp only [matrix,Matrix.of_apply,Function.comp_apply,← valid,entry,ite_eq_left hh,he]
  · intro i l h
    obtain ⟨_,hn⟩ := d.entry_support owner mask (pick i) (f l) h
    rw [Function.comp_apply,Function.comp_apply,← valid]
    exact (d.kernel_support owner mask align _ _ hn).1
  · intro i l h he hne
    obtain ⟨hh,hn⟩ := d.entry_support owner mask (pick i) (f l) h
    rw [Function.comp_apply,Function.comp_apply,← valid] at he
    have hc := (d.kernel_support owner mask align _ _ hn).2 he
    have ne : f l ≠ d.tgt (pick i) := by
      rw [valid]
      exact fun h' => hne (f.injective h')
    refine ⟨_,d.kernel owner mask (pick i) (d.coord (f l)),d.strict _ _ hc hh ne,?_⟩
    simp only [matrix, Matrix.of_apply, entry, ite_eq_left hh]

include align in
theorem recover_term [Fintype I] (pick : I → R) (f : I ↪ J) (v : I → I)
    (valid : ∀ i, d.tgt (pick i) = f (v i)) :
    ((marked (d.hamming ∘ f) v (d.matrix owner mask pick f)).coeff
      (∑ i, d.hamming (f i))).coeff (2 * ∑ i, d.targetDegree (f i)) =
      if Function.Injective v then 1 else 0 := by
  exact extract (d.triangular owner mask align pick f v valid)

end
end Sudoku.Frontier.SimplexOffset.Buckets
