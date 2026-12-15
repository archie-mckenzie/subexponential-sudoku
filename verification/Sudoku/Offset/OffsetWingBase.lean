import Sudoku.Offset.OffsetRankSub
import Sudoku.Offset.OffsetLeafBase
import Sudoku.Offset.OffsetBorderAux
import Sudoku.Offset.OffsetBorderSplit

/-! Interfaces for the border extension and the split. Only the local
option number for the queried row reaches the left-factor program. -/
namespace Sudoku.Frontier.Offset.Wing
open SimplexCall Leaf
noncomputable section
variable {ι : Type} {B : ι → ℕ} {x : ι → Bits}
    {K : ι → Type} [∀ i, CommRing (K i)]
    {W : ι → Pool} {I A D : ι → Type}
    [∀ i, Fintype (I i)] [∀ i, Fintype (A i)] [∀ i, Fintype (D i)]

abbrev AskLeft (W : ι → Pool) (I A D : ι → Type) :=
  Σ i, Pick (W i) × (I i ⊕ A i) × D i

abbrev AskRight (I A D : ι → Type) :=
  Σ i, D i × (I i ⊕ A i)

structure Factors (r : Scalar B x K) (eo : ∀ i, Options (W i))
    (ei : ∀ i, Order (I i)) (ea : ∀ i, Order (A i)) (ed : ∀ i, Order (D i))
    (site : ∀ i, I i → (W i).X)
    (U : ∀ i, Pick (W i) → Matrix (I i ⊕ A i) (D i) (K i))
    (V : ∀ i, Matrix (D i) (I i ⊕ A i) (K i)) : Prop where
  left : Fast (fun j : AskLeft W I A D => B j.1)
    (fun j => pair (x j.1) (pair (unary (sumRank (ei j.1) (ea j.1) j.2.2.1))
      (pair (unary (choice (eo j.1) (site j.1) j.2.1 j.2.2.1))
        (unary (rank (ed j.1) j.2.2.2)))))
    (fun j => r.rep j.1 (U j.1 j.2.1 j.2.2.1 j.2.2.2))
  right : Fast (fun j : AskRight I A D => B j.1)
    (fun j => pair (x j.1) (pair (unary (rank (ed j.1) j.2.1))
      (unary (sumRank (ei j.1) (ea j.1) j.2.2))))
    (fun j => r.rep j.1 (V j.1 j.2.1 j.2.2))

theorem sumCases (ei : ∀ i, Order (I i)) (ea : ∀ i, Order (A i))
    {z : ∀ i, I i ⊕ A i} {out : ι → Bits}
    (hz : Fast B x (fun i => unary (sumRank (ei i) (ea i) (z i))))
    (hn : Fast B x (fun i => unary (Fintype.card (I i))))
    (left : ∀ {κ : Type} (π : κ → ι) (u : ∀ j, I (π j)), (∀ j, z (π j) = .inl (u j)) →
      Fast (B ∘ π) (x ∘ π) (fun j => unary (rank (ei (π j)) (u j))) →
      Fast (B ∘ π) (x ∘ π) (out ∘ π))
    (right : ∀ {κ : Type} (π : κ → ι) (v : ∀ j, A (π j)), (∀ j, z (π j) = .inr (v j)) →
      Fast (B ∘ π) (x ∘ π) (fun j => unary (rank (ea (π j)) (v j))) →
      Fast (B ∘ π) (x ∘ π) (out ∘ π)) :
    Fast B x out :=
  Rank.sumCases ei ea (z := z)
    (hz.congr fun _ => congrArg unary (Rank.sum_rank ..).symm) hn left right

end
end Sudoku.Frontier.Offset.Wing
