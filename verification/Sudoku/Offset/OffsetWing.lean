import Sudoku.Offset.OffsetWingExtend
import Sudoku.Offset.OffsetWingSplit

/-! One uniform program for accessing a selected child matrix. It
encodes neither a choice function on all sites nor a list of branches. -/
namespace Sudoku.Frontier.Offset.Wing
open SimplexCall Leaf SimplexBlockSplit SimplexColorPair
noncomputable section

variable {ι : Type} {B : ι → ℕ} {x : ι → Bits}
    {K : ι → Type} [∀ i, CommRing (K i)]
    {W : ι → Pool} {I A D : ι → Type}
    [∀ i, Fintype (I i)] [∀ i, Fintype (A i)] [∀ i, Fintype (D i)]
    [∀ i, DecidableEq (D i)]
    {r : Scalar B x K} {eo : ∀ i, Options (W i)}
    {ei : ∀ i, Order (I i)} {ea : ∀ i, Order (A i)} {ed : ∀ i, Order (D i)}
    {site : ∀ i, I i → (W i).X}
    {M : ∀ i, Pick (W i) → Matrix (I i ⊕ A i) (I i ⊕ A i) (K i)}
    {U : ∀ i, Pick (W i) → Matrix (I i ⊕ A i) (D i) (K i)}
    {V : ∀ i, Matrix (D i) (I i ⊕ A i) (K i)}

theorem wingWith_data (hm : MatrixData r eo ei ea site M)
    (hf : Factors r eo ei ea ed site U V)
    (hdim : Fast B x (fun i => unary (Fintype.card (I i))))
    (c : ∀ i, I i → Bool) (l : ∀ i, Finset (D i))
    (p : ∀ i, Pair (A i ⊕ ↥(l i))) (b : ι → Bool)
    (hc : Fast B x (fun i => List.ofFn (c i ∘ ei i)))
    (hl : Fast B x (fun i => List.ofFn (Rank.selected (l i) ∘ ed i)))
    (hr : Fast B x (fun i => List.ofFn ((p i).1.1 ∘ Border.aux (ea i) (ed i) (l i))))
    (hs : Fast B x (fun i => List.ofFn ((p i).1.2 ∘ Border.aux (ea i) (ed i) (l i))))
    (hb : Fast B x (fun i => [b i])) :
    MatrixData (I := fun i => Fiber (c i) (b i)) (A := fun i => Fiber (p i).1.1 (b i))
      r eo (fun i => Border.fiber (ei i) (c i) (b i))
      (fun i => Border.fiber (Border.aux (ea i) (ed i) (l i)) (p i).1.1 (b i))
      (fun i => site i ∘ Subtype.val)
      (fun i => wingWith (c i) (M i) (U i) (V i) (l i) (p i)
        (Border.matching (Border.aux (ea i) (ed i) (l i)) (p i)) (b i)) :=
  split (extend hm hf hdim l hl) c p b hc hr hs hb

end
end Sudoku.Frontier.Offset.Wing
