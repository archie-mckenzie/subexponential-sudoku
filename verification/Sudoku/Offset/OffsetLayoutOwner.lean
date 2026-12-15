import Sudoku.Offset.OffsetLayoutOwnerBase
import Sudoku.Offset.OffsetLayoutLabel

/-! The same arithmetic label supplies the sparse request matrix and
the count to subtract from every word's quota of padded rows. -/
namespace Sudoku.Frontier.Offset.Layout
open InputIndices Finset OffsetPre SimplexOffsetBits
open SimplexOffsetDegrees (label owners rowCount)
open Kernel (wordEquiv)

private theorem ownerMatch {b u : ℕ} (x : Bits) (hl : x.length = b^6) (c : Cell b) (j : Fin (2^u)) :
    wordEquiv u j ∈ owners (start b x) (Word u) c ↔
      ∃ r : Fin (b^2), (x[(cellEquiv b c).val + b^4*r.val]?.getD false &&
        decide (r.val / b % 2^u = j.val)) = true := by
  simp only [owners,mem_image,mem_filter,colSymbol_mem_candidateEdge,label_iff,
    Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨⟨⟨r,t⟩,s⟩,⟨ha,hc,hs⟩,h⟩
    change c.1 = t at hc
    change c.2 = s at hs
    subst t s
    exact ⟨coordEquiv b r,(Owner.eligible x hl r c).mp ha, by rw [Owner.band]; exact h⟩
  · rintro ⟨r,ha,h⟩
    obtain ⟨r,rfl⟩ := (coordEquiv b).surjective r
    rw [Owner.band] at h
    exact ⟨((r,c.1),c.2),⟨(Owner.eligible x hl r c).mpr ha,rfl,rfl⟩,h⟩

private theorem count {u : ℕ} (b : ℕ) (j : Fin (2^u)) :
    rowCount b (wordEquiv u j) =
      (univ.filter fun t : Fin (b^4) => decide (t.val / b^2 / b % 2^u = j.val) = true).card := by
  unfold rowCount
  rw [card_filter, card_filter, ← Equiv.sum_comp (cellEquiv b)]
  apply sum_congr rfl
  intro c _
  simp only [label_iff, decide_eq_true_eq, Owner.cellRow, Owner.band]

variable {ι : Type} {B b u U : ι → ℕ} {x : ι → Bits}

theorem ownerTable (hb : Fast B x (fun i => unary (b i)))
    (hw : Fast B x (fun i => unary (2^u i)))
    (hl : ∀ i, (x i).length = b i^6) :
    Fast B x (fun i => vec (b i^4) (fun t => vec (2^u i) (fun j =>
      [decide (wordEquiv (u i) j ∈
        owners (start (b i) (x i)) (Word (u i)) ((cellEquiv (b i)).symm t))]))) := by
  apply Fast.vec _ (hb.pow 4)
  let I := Σ i, Fin (b i^4)
  let π := fun p : I => p.1
  have h := Owner.unpack (hb.pow 4)
  have h' := h.fst.trans (hw.reindex π)
  apply Fast.vec _ h'
  let ρ := fun p : Σ i : I, Fin (2^u i.1) => p.1
  have g := Owner.unpack h'
  have mask := g.fst.trans (h.fst.reindex ρ)
  apply (Owner.rowSearch (mask.trans (hb.reindex (π ∘ ρ)))
    (g.fst.trans (h'.reindex ρ)) (g.fst.trans (h.snd.reindex ρ)) g.snd mask).congr
  rintro ⟨⟨i,t⟩,j⟩
  congr 1
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq, ownerMatch (x i) (hl i), Equiv.apply_symm_apply]
  rfl

theorem quotaTable (hb : Fast B x (fun i => unary (b i)))
    (hw : Fast B x (fun i => unary (2^u i)))
    (hU : Fast B x (fun i => unary (U i))) :
    Fast B x (fun i => vec (2^u i) (fun j =>
      unary (U i - rowCount (b i) (wordEquiv (u i) j)))) := by
  apply Fast.vec _ hw
  let π := fun p : Σ i, Fin (2^u i) => p.1
  have h := Owner.unpack hw
  apply (Owner.quota (h.fst.trans (hb.reindex π)) (h.fst.trans (hw.reindex π)) h.snd
    (h.fst.trans (hU.reindex π))).congr
  rintro ⟨i,j⟩
  simp only [count,π]

end Sudoku.Frontier.Offset.Layout
