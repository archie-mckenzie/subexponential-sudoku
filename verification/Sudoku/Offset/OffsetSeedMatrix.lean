import Sudoku.Offset.OffsetSeedMatrixBase
import Sudoku.Offset.OffsetKernelPacket

/-! The two initial determinants use the same matrix query program. -/
namespace Sudoku.Frontier.Offset.Seed
open SimplexCall
open Kernel (Datum Slots Port slot)
noncomputable section

variable {ι : Type} {B : ι → ℕ} {x : ι → Bits}
    {K P F I : ι → Type} [∀ i, CommRing (K i)] [∀ i, Fintype (I i)]
    {W : ι → Pool} {u h S J R : ι → ℕ} {r : Scalar B x K}
    {p : Port P} {f : Port F} {d : Datum K P F u h}

theorem matrix (s : Kernel.Shape B x u h S J R) (kern : Kernel.Inputs r p f d)
    (route : ∀ i, Route (W i) (I i) (P i) (F i) (u i) (h i) (S i) (J i))
    (eo : ∀ i, Leaf.Options (W i)) (ei : ∀ i, Leaf.Order (I i))
    (ea : ι → Leaf.Order Empty)
    (M : ∀ i, Pick (W i) → Matrix (I i ⊕ Empty) (I i ⊕ Empty) (K i))
    (fits : ∀ i, Fits (route i) (d i) (R i) (M i))
    (column : Fast (fun j : Σ i, I i => B j.1)
      (fun j => pair (x j.1) (unary (Leaf.rank (ei j.1) j.2)))
      (fun j => let z := (route j.1).col j.2
                pair (f j.1 z.1) (slot z.2)))
    (request : Fast (fun j : Σ i, Pick (W i) × I i => B j.1)
      (fun j => pair (x j.1) (pair (unary (Leaf.rank (ei j.1) j.2.2))
        (unary (Leaf.rank (eo j.1 ((route j.1).site j.2.2))
          (j.2.1 ((route j.1).site j.2.2))))))
      (fun j => let z := (route j.1).addr j.2.1 j.2.2
                pair (p j.1 z.1) (slot z.2))) :
    Leaf.MatrixData r eo ei ea (fun i => (route i).site) M := by
  refine matrix_of_access s.hu.1 (p := p) (f := f) (d := d) (R := R) ?_
    route eo ei ea M fits column request
  intro κ π env row col he hr hc
  exact (kern.pull π he).mat (s.pull π he) (z := row) (q := col) hr hc

end
end Sudoku.Frontier.Offset.Seed
