import Sudoku.Offset.OffsetKernelInput
import Sudoku.Offset.OffsetLeafBase

/-! The initial two determinants have no border rows. A query about
an entry can then be answered with just the column and request lookups,
together with one evaluation of the kernel on the resulting slots. -/
namespace Sudoku.Frontier.Offset.Seed
open SimplexCall
open Kernel (Datum Slots Port slot)
noncomputable section

variable {ι : Type} {B : ι → ℕ} {x : ι → Bits}
    {K P F I : ι → Type} [∀ i, CommRing (K i)] [∀ i, Fintype (I i)]
    {W : ι → Pool} {u h S J R : ι → ℕ} {r : Scalar B x K}
    {p : Port P} {f : Port F} {d : Datum K P F u h}

/-- The supplied operation also works inside larger computations. -/
def ReadMain (r : Scalar B x K) (p : Port P) (f : Port F) (d : Datum K P F u h)
    (S J R : ι → ℕ) : Prop :=
  ∀ {κ : Type} (π : κ → ι) (env : κ → Bits)
    (row : ∀ j, P (π j) × Slots u h S J (π j))
    (col : ∀ j, F (π j) × Slots u h S J (π j)),
    Fast (B ∘ π) env (x ∘ π) →
    Fast (B ∘ π) env (fun j => pair (p (π j) (row j).1) (slot (row j).2)) →
    Fast (B ∘ π) env (fun j => pair (f (π j) (col j).1) (slot (col j).2)) →
    Fast (B ∘ π) env (fun j =>
      r.rep (π j) ((d (π j)).mat (S (π j)) (J (π j)) (R (π j)) (row j) (col j)))

def emptyIndex {X : Type} : X ⊕ Empty → X
  | .inl i => i
  | .inr z => nomatch z

private theorem inl_index {X : Type} (z : X ⊕ Empty) :
    Sum.inl (emptyIndex z) = z := by
  cases z with
  | inl => rfl
  | inr z => exact z.elim

private theorem matrix_inputs {κ : Type} {T : κ → ℕ} {a b c v : κ → Bits}
    (l : Small T (fun j => (pair (v j) (pair (a j) (b j))).length))
    (m : Small T (fun j => (pair (v j) (c j)).length)) :
    let env := fun j => pair (v j) (pair (a j) (pair (b j) (c j)))
    Fast T env env := by
  have t := Fast.refl l
  have t' := Fast.refl m
  exact Fast.refl (t.fst.length.pair
    (t.snd.fst.length.pair (t.snd.snd.length.pair t'.snd.length)))

theorem matrix_of_access (base : Small B (fun i => (x i).length))
    (read : ReadMain r p f d S J R)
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
  constructor
  · simpa only [Fintype.card_empty] using Fast.const base (unary 0)
  let Q := Leaf.AskMat W I (fun _ => Empty)
  let π : Q → ι := Sigma.fst
  let l (j : Q) := emptyIndex j.2.2.1
  let k (j : Q) := emptyIndex j.2.2.2
  let a (j : Q) := unary (Leaf.rank (ei j.1) (l j))
  let b (j : Q) := unary (Leaf.rank (eo j.1 ((route j.1).site (l j)))
    (j.2.1 ((route j.1).site (l j))))
  let c (j : Q) := unary (Leaf.rank (ei j.1) (k j))
  let env (j : Q) := pair (x j.1) (pair (a j) (pair (b j) (c j)))
  let row (j : Q) := (route j.1).addr j.2.1 (l j)
  let col (j : Q) := (route j.1).col (k j)
  have hm := request.reindex (fun j : Q => ⟨j.1,j.2.1,l j⟩)
  have hn := column.reindex (fun j : Q => ⟨j.1,k j⟩)
  have t : Fast (B ∘ π) env env := matrix_inputs (v := x ∘ π) (a := a) (b := b) (c := c)
    hm.1 hn.1
  have e := read π env row col t.fst
    ((t.fst.pair (t.snd.fst.pair t.snd.snd.fst)).trans hm)
    ((t.fst.pair t.snd.snd.snd).trans hn)
  have hh : env = (fun j : Q =>
      pair (x j.1) (pair (unary (Leaf.sumRank (ei j.1) (ea j.1) j.2.2.1))
        (pair (unary (Leaf.choice (eo j.1) (route j.1).site j.2.1 j.2.2.1))
          (unary (Leaf.sumRank (ei j.1) (ea j.1) j.2.2.2))))) := by
    funext j
    rcases j with ⟨i,w,(_|z),(_|y)⟩
    · rfl
    all_goals contradiction
  rw [hh] at e
  refine e.congr fun j => congrArg (r.rep j.1) ?_
  change _ = M j.1 j.2.1 j.2.2.1 j.2.2.2
  exact ((fits j.1).main j.2.1 (l j) (k j)).symm.trans
    (congrArg₂ (fun i z => M j.1 j.2.1 i z) (inl_index _) (inl_index _))

end
end Sudoku.Frontier.Offset.Seed
