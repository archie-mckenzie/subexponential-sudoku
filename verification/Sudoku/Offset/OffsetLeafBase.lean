import Sudoku.Offset.OffsetScalar
import Sudoku.Offset.SimplexCallLive

/-! Input interface for the terminal contraction.  Each query is given
only the ranks shown in the input word. The logical choice of a complete
assignment in the matrix specification is not passed to a query program. -/
namespace Sudoku.Frontier.Offset.Leaf
open SimplexCall
open scoped Classical
noncomputable section

abbrev Order (I : Type) [Fintype I] := Fin (Fintype.card I) ≃ I
abbrev Options (W : Pool) := ∀ j, Order (W.OptionAt j)
abbrev Sites (W : Pool) := Order W.X

def rank {I : Type} [Fintype I] (e : Order I) (i : I) := (e.symm i).val

def sumRank {I A : Type} [Fintype I] [Fintype A] (ei : Order I) (ea : Order A) :
    I ⊕ A → ℕ := Sum.elim (rank ei) (fun a => Fintype.card I + rank ea a)

def choice {W : Pool} {I A : Type} (eo : Options W) (site : I → W.X) (a : Pick W) :
    I ⊕ A → ℕ := Sum.elim (fun i => rank (eo (site i)) (a (site i))) (fun _ => 0)

def flag {W : Pool} (s : Finset W.X) (j : W.X) := decide (j ∈ s)

variable {ι : Type} {B : ι → ℕ} {x : ι → Bits} {K : ι → Type} [∀ i, CommRing (K i)]
  {W : ι → Pool} {I A : ι → Type} [∀ i, Fintype (I i)] [∀ i, Fintype (A i)]

abbrev Ask (W : ι → Pool) := Σ i, (W i).X
abbrev AskOpt (W : ι → Pool) := Σ i, Σ j, (W i).OptionAt j
abbrev AskMat (W : ι → Pool) (I A : ι → Type) :=
  Σ i, Pick (W i) × (I i ⊕ A i) × (I i ⊕ A i)

structure Data (r : Scalar B x K) (ex : ∀ i, Sites (W i)) (eo : ∀ i, Options (W i))
    (ei : ∀ i, Order (I i)) (s : ∀ i, Finset (W i).X) (site : ∀ i, I i → (W i).X)
    (t : ∀ i j, (W i).OptionAt j → K i) : Prop where
  count : Fast B x (fun i => unary (Fintype.card (W i).X))
  dim : Fast B x (fun i => unary (Fintype.card (I i)))
  active : Fast (fun j : Ask W => B j.1)
    (fun j => pair (x j.1) (unary (rank (ex j.1) j.2)))
    (fun j => [flag (W := W j.1) (s j.1) j.2])
  options : Fast (fun j : Ask W => B j.1)
    (fun j => pair (x j.1) (unary (rank (ex j.1) j.2)))
    (fun j => unary (Fintype.card ((W j.1).OptionAt j.2)))
  weights : Fast (fun j : AskOpt W => B j.1)
    (fun j => pair (x j.1) (pair (unary (rank (ex j.1) j.2.1))
      (unary (rank (eo j.1 j.2.1) j.2.2))))
    (fun j => r.rep j.1 (t j.1 j.2.1 j.2.2))
  owner : Fast (fun j : Σ i, I i => B j.1)
    (fun j => pair (x j.1) (unary (rank (ei j.1) j.2)))
    (fun j => unary (rank (ex j.1) (site j.1 j.2)))

structure MatrixData (r : Scalar B x K) (eo : ∀ i, Options (W i))
    (ei : ∀ i, Order (I i)) (ea : ∀ i, Order (A i)) (site : ∀ i, I i → (W i).X)
    (M : ∀ i, Pick (W i) → Matrix (I i ⊕ A i) (I i ⊕ A i) (K i)) : Prop where
  border : Fast B x (fun i => unary (Fintype.card (A i)))
  entry : Fast (fun j : AskMat W I A => B j.1)
    (fun j => pair (x j.1) (pair (unary (sumRank (ei j.1) (ea j.1) j.2.2.1))
      (pair (unary (choice (eo j.1) (site j.1) j.2.1 j.2.2.1))
        (unary (sumRank (ei j.1) (ea j.1) j.2.2.2)))))
    (fun j => r.rep j.1 (M j.1 j.2.1 j.2.2.1 j.2.2.2))

end
end Sudoku.Frontier.Offset.Leaf
