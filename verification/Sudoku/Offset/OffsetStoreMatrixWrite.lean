import Sudoku.Offset.OffsetStoreMatrixPanel
namespace Sudoku.Frontier.Offset.Runner.Panel
open SimplexCall Leaf
noncomputable section
variable {ι : Type} {B : ι → ℕ} {x : ι → Bits}
  {K : ι → Type} [∀ i, CommRing (K i)]
  {W : ι → Pool} {I A : ι → Type} [∀ i, Fintype (I i)] [∀ i, Fintype (A i)]
  {ex : ∀ i, Sites (W i)} {eo : ∀ i, Options (W i)}
  {ei : ∀ i, Order (I i)} {ea : ∀ i, Order (A i)}
  {s : ∀ i, Finset (W i).X} {site : ∀ i, I i → (W i).X}
  {t : ∀ i j, (W i).OptionAt j → K i}
  {M : ∀ i, Pick (W i) → Matrix (I i ⊕ A i) (I i ⊕ A i) (K i)}
  {r : Scalar B x K}

theorem save (d : Leaf.Data r ex eo ei s site t) (h : MatrixData r eo ei ea site M) :
    Fast B x (fun i => table (r.rep i) (eo i) (ei i) (ea i) (site i) (M i)) := by
  have hn := Rank.sum_card d.dim h.border
  have hw := fast_count eo ei ea site d hn
  refine h.border.pair (fast_grid (values eo ei ea site M r.rep) hn hw ?_)
  let e := fun i => Rank.sum (ei i) (ea i)
  let C := Cells (width ei ea site)
  let pull : C → AskMat W I A := fun c =>
    ⟨c.1.1.1,assign (eo c.1.1.1) (site c.1.1.1) (e c.1.1.1 c.1.1.2) c.1.2,
      e c.1.1.1 c.1.1.2,e c.1.1.1 c.2⟩
  have use := h.entry.reindex pull
  have arg (c : C) :
      pair (x (pull c).1)
        (pair (unary (sumRank (ei (pull c).1) (ea (pull c).1) (pull c).2.2.1))
          (pair (unary (choice (eo (pull c).1) (site (pull c).1) (pull c).2.1 (pull c).2.2.1))
            (unary (sumRank (ei (pull c).1) (ea (pull c).1) (pull c).2.2.2)))) =
      pair (x c.1.1.1) (pair (unary c.1.1.2.val) (pair (unary c.1.2.val) (unary c.2.val))) :=
    congrArg (pair (x c.1.1.1)) (congrArg₂ pair
      (congrArg unary (sum_encode (ei c.1.1.1) (ea c.1.1.1) c.1.1.2))
      (congrArg₂ pair (congrArg unary (choice_assign (eo c.1.1.1) (site c.1.1.1)
        (e c.1.1.1 c.1.1.2) c.1.2))
        (congrArg unary (sum_encode (ei c.1.1.1) (ea c.1.1.1) c.2))))
  unfold Function.comp at use
  rw [funext arg] at use
  exact use

end
end Sudoku.Frontier.Offset.Runner.Panel
