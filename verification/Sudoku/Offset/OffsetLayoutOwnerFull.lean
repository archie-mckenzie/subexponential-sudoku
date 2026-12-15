import Sudoku.Offset.OffsetLayoutOwner
import Sudoku.Offset.OffsetLayoutTables
import Sudoku.Offset.SimplexOffsetExtend

/-! A complete table of owner indices for original and padded rows,
together with their target-word membership flags. A dummy contributes
exactly one flag, at its prescribed index in the quota assignment. -/
namespace Sudoku.Frontier.Offset.Layout
open InputIndices OffsetPre SimplexOffsetBits
open SimplexOffsetDegrees (label owners)
open SimplexOffsetExtend (augment)
open Kernel (wordEquiv)

noncomputable def owner {p u : ℕ} (b : ℕ) (a : Fin p → Fin (2^u)) :
    Cell b ⊕ Fin p → Word u :=
  Sum.elim (fun c => label (Word u) c.1.1) (wordEquiv u ∘ a)

private theorem ownerCell {b p u : ℕ} (a : Fin p → Fin (2^u)) (c : Cell b) :
    ((wordEquiv u).symm (owner b a (.inl c))).val =
      (cellEquiv b c).val / b^2 / b % 2^u := by
  rw [Owner.cellRow, Owner.band]
  exact ((label_iff c.1.1 ((wordEquiv u).symm (owner b a (.inl c)))).mp
    (Equiv.apply_symm_apply _ _).symm).symm

variable {ι : Type} {B b p u : ι → ℕ} {x : ι → Bits}

theorem ownerFull (a : ∀ i, Fin (p i) → Fin (2^u i))
    (hb : Fast B x (fun i => unary (b i)))
    (hw : Fast B x (fun i => unary (2^u i)))
    (ha : Fast B x (fun i => vec (p i) (fun j => unary (a i j).val))) :
    Fast B x (fun i => vec (b i^4+p i) (fun j =>
      unary ((wordEquiv (u i)).symm (owner (b i) (a i) ((idx (b i) (p i)).symm j))).val)) := by
  apply join (fun i c => unary ((wordEquiv (u i)).symm (owner (b i) (a i) c)).val)
  · apply Fast.vec _ (hb.pow 4)
    let π := fun j : Σ i, Fin (b i^4) => j.1
    have h := row (hb.pow 4)
    have base := h.fst.trans (hb.reindex π)
    apply (((h.snd.div (base.pow 2)).div base).mod (h.fst.trans (hw.reindex π))).congr
    rintro ⟨i,t⟩
    simp only [ownerCell, Equiv.apply_symm_apply, π]
  · simpa only [owner, Sum.elim_inr, Function.comp_apply, Equiv.symm_apply_apply] using ha

theorem ownersFull (a : ∀ i, Fin (p i) → Fin (2^u i))
    (hb : Fast B x (fun i => unary (b i)))
    (hw : Fast B x (fun i => unary (2^u i)))
    (hl : ∀ i, (x i).length = b i^6)
    (hp : Fast B x (fun i => unary (p i)))
    (ha : Fast B x (fun i => vec (p i) (fun j => unary (a i j).val))) :
    Fast B x (fun i => vec (b i^4+p i) (fun j =>
      vec (2^u i) (fun k =>
        [decide (wordEquiv (u i) k ∈ augment (owners (start (b i) (x i)) (Word (u i)))
          (wordEquiv (u i) ∘ a i) ((idx (b i) (p i)).symm j))]))) := by
  apply join (fun i c => vec (2^u i) (fun k =>
    [decide (wordEquiv (u i) k ∈ augment (owners (start (b i) (x i)) (Word (u i)))
      (wordEquiv (u i) ∘ a i) c)]))
  · exact ownerTable hb hw hl
  · apply Fast.vec _ hp
    let I := Σ i, Fin (p i)
    let π := fun j : I => j.1
    have h := row hp
    have hv := h.fst.trans (hw.reindex π)
    have had := (h.fst.trans (ha.reindex π)).get (j := fun j : I => j.2) h.snd
    apply Fast.vec _ hv
    let ρ := fun k : Σ j : I, Fin (2^u j.1) => k.1
    have g := row hv
    apply (g.snd.natEq (g.fst.trans (had.reindex ρ))).congr
    rintro ⟨⟨i,j⟩,k⟩
    simp only [augment, Sum.elim_inr, Finset.mem_singleton, Function.comp_apply,
      Equiv.apply_eq_iff_eq, Fin.ext_iff, π, ρ]

end Sudoku.Frontier.Offset.Layout
