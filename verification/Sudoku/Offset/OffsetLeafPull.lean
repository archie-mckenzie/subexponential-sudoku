import Sudoku.Offset.OffsetLeafBase
import Sudoku.Offset.OffsetScalarPull

/-! The matrix and site queries are stable under extension of the input by
the rank of a live tuple. The extra word on the input port is preserved. -/
namespace Sudoku.Frontier.Offset.Leaf
open SimplexCall
variable {ι κ : Type} {B : ι → ℕ} {x : ι → Bits} {K : ι → Type} [∀ i, CommRing (K i)]
  {W : ι → Pool} {I A : ι → Type} [∀ i, Fintype (I i)] [∀ i, Fintype (A i)]
  {r : Scalar B x K} {ex : ∀ i, Sites (W i)} {eo : ∀ i, Options (W i)}
  {ei : ∀ i, Order (I i)} {ea : ∀ i, Order (A i)} {s : ∀ i, Finset (W i).X}
  {site : ∀ i, I i → (W i).X} {t : ∀ i j, (W i).OptionAt j → K i}
  {M : ∀ i, Pick (W i) → Matrix (I i ⊕ A i) (I i ⊕ A i) (K i)}

private theorem carry {y z v : ι → Bits} (h : Fast B y x)
    (g : Fast B (fun i => pair (x i) (v i)) z) :
    Fast B (fun i => pair (y i) (v i)) z := by
  have hv : Small B (fun i => (v i).length) := g.1.mono fun i => by
    simp only [pair_length]
    exact Nat.le_add_left _ _
  have idy := Fast.refl (h.1.pair hv)
  exact ((idy.fst.trans h).pair idy.snd).trans g

theorem Data.pull (d : Data r ex eo ei s site t)
    (f : κ → ι) {y : κ → Bits} (h : Fast (B ∘ f) y (x ∘ f)) :
    Data (W := fun j => W (f j)) (I := fun j => I (f j))
      (r.pull f h) (fun j => ex (f j)) (fun j => eo (f j)) (fun j => ei (f j))
      (fun j => s (f j)) (fun j => site (f j)) (fun j => t (f j)) where
  count := h.trans (d.count.reindex f)
  dim := h.trans (d.dim.reindex f)
  active := by
    let J := Ask (fun j => W (f j))
    exact carry (h.reindex fun j : J => j.1) (d.active.reindex fun j : J => ⟨f j.1,j.2⟩)
  options := by
    let J := Ask (fun j => W (f j))
    exact carry (h.reindex fun j : J => j.1) (d.options.reindex fun j : J => ⟨f j.1,j.2⟩)
  weights := by
    let J := AskOpt (fun j => W (f j))
    exact carry (h.reindex fun j : J => j.1) (d.weights.reindex fun j : J => ⟨f j.1,j.2⟩)
  owner := by
    let J := Σ j, I (f j)
    exact carry (h.reindex fun j : J => j.1) (d.owner.reindex fun j : J => ⟨f j.1,j.2⟩)

theorem MatrixData.pull (d : MatrixData r eo ei ea site M)
    (f : κ → ι) {y : κ → Bits} (h : Fast (B ∘ f) y (x ∘ f)) :
    MatrixData (W := fun j => W (f j)) (I := fun j => I (f j)) (A := fun j => A (f j))
      (r.pull f h) (fun j => eo (f j)) (fun j => ei (f j)) (fun j => ea (f j))
      (fun j => site (f j)) (fun j => M (f j)) where
  border := h.trans (d.border.reindex f)
  entry := by
    let J := AskMat (fun j => W (f j)) (fun j => I (f j)) (fun j => A (f j))
    exact carry (h.reindex fun j : J => j.1) (d.entry.reindex fun j : J => ⟨f j.1,j.2⟩)

end Sudoku.Frontier.Offset.Leaf
