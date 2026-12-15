import Sudoku.Offset.OffsetWingBase
import Sudoku.Offset.OffsetScalarPull

/-! Assemble both rectangular correction arrays from original-row queries.
An auxiliary row or column returns the encoding of zero. The query tape
contains one option number, independent of the number of inactive sites. -/
namespace Sudoku.Frontier.Offset.Wing
open SimplexCall Leaf
noncomputable section
variable {ι : Type} {B : ι → ℕ} {x : ι → Bits}
    {K R : ι → Type} [∀ i, CommRing (K i)] [∀ i, CommRing (R i)]
    {W : ι → Pool} {I A D : ι → Type}
    [∀ i, Fintype (I i)] [∀ i, Fintype (A i)] [∀ i, Fintype (D i)]
    {r₀ : Scalar B x R}
    {ex : ∀ i, Sites (W i)} {eo : ∀ i, Options (W i)}
    {ei : ∀ i, Order (I i)} {ea : ∀ i, Order (A i)} {ed : ∀ i, Order (D i)}
    {s : ∀ i, Finset (W i).X} {site : ∀ i, I i → (W i).X}
    {t : ∀ i j, (W i).OptionAt j → R i}
    {U : ∀ i, Pick (W i) → Matrix (I i ⊕ A i) (D i) (K i)}
    {V : ∀ i, Matrix (D i) (I i ⊕ A i) (K i)}

private theorem sizeRank (e : ∀ i, Order (D i)) (z : ∀ i, D i)
    (hd : Small B (fun i => Fintype.card (D i))) :
    Small B (fun i => (unary (rank (e i) (z i))).length) :=
  hd.mono (fun i => (unary_length _).trans_le ((e i).symm (z i)).isLt.le)

private theorem sizeSum (e : ∀ i, Order (I i)) (a : ∀ i, Order (A i)) (z : ∀ i, I i ⊕ A i)
    (hi : Small B (fun i => Fintype.card (I i)))
    (ha : Small B (fun i => Fintype.card (A i))) :
    Small B (fun i => (unary (sumRank (e i) (a i) (z i))).length) := by
  refine (hi.add ha).mono fun i => ?_
  rw [unary_length]
  cases z i with
  | inl u => exact ((e i).symm u).isLt.le.trans (Nat.le_add_right ..)
  | inr u => exact Nat.add_le_add_left ((a i).symm u).isLt.le _

omit [∀ i, Fintype (A i)] [∀ i, Fintype (D i)] in
private theorem sizeChoice (hdata : Leaf.Data r₀ ex eo ei s site t) :
    Small (fun j : AskLeft W I A D => B j.1)
      (fun j => (unary (choice (eo j.1) (site j.1) j.2.1 j.2.2.1)).length) := by
  obtain ⟨k,hk⟩ := hdata.options.small
  refine ⟨k,fun j => ?_⟩
  simp only [unary_length]
  cases j.2.2.1 with
  | inr u => exact Nat.zero_le _
  | inl u =>
    let w := site j.1 u
    exact ((eo j.1 w).symm (j.2.1 w)).isLt.le.trans (hk ⟨j.1,w⟩)

theorem localFactors (r : Scalar B x K) (hdata : Leaf.Data r₀ ex eo ei s site t)
    (hborder : Fast B x (fun i => unary (Fintype.card (A i))))
    (hdir : Fast B x (fun i => unary (Fintype.card (D i))))
    (hu : ∀ i a u v, U i a (.inr u) v = 0) (hv : ∀ i v u, V i v (.inr u) = 0)
    (hl : ∀ {κ : Type} (f : κ → ι) {y : κ → Bits}
        (a : ∀ j, Pick (W (f j))) (u : ∀ j, I (f j)) (v : ∀ j, D (f j))
        (hy : Fast (B ∘ f) y (x ∘ f)),
      Fast (B ∘ f) y (fun j => unary (rank (ei (f j)) (u j))) →
      Fast (B ∘ f) y (fun j =>
        unary (rank (eo (f j) (site (f j) (u j))) (a j (site (f j) (u j))))) →
      Fast (B ∘ f) y (fun j => unary (rank (ed (f j)) (v j))) →
      (r.pull f hy).Has (fun j => U (f j) (a j) (.inl (u j)) (v j)))
    (hr : ∀ {κ : Type} (f : κ → ι) {y : κ → Bits}
        (u : ∀ j, I (f j)) (v : ∀ j, D (f j)) (hy : Fast (B ∘ f) y (x ∘ f)),
      Fast (B ∘ f) y (fun j => unary (rank (ei (f j)) (u j))) →
      Fast (B ∘ f) y (fun j => unary (rank (ed (f j)) (v j))) →
      (r.pull f hy).Has (fun j => V (f j) (v j) (.inl (u j)))) :
    Factors r eo ei ea ed site U V where
  left := by
    let J := AskLeft W I A D
    let g : J → ι := Sigma.fst
    let z := fun j : J => j.2.2.1
    let d := fun j : J => j.2.2.2
    let a := fun j : J => j.2.1
    have sm := sizeSum (I := fun j => I (g j)) (A := fun j => A (g j)) (fun j => ei (g j)) (fun j => ea (g j))
      z (hdata.dim.small.reindex g) (hborder.small.reindex g)
    have sd := sizeRank (D := fun j => D (g j)) (fun j => ed (g j)) d (hdir.small.reindex g)
    have sc := sizeChoice (A := A) (D := D) hdata
    have inp := Fast.refl ((hdir.1.reindex g).pair (sm.pair (sc.pair sd)))
    apply sumCases (I := fun j => I (g j)) (A := fun j => A (g j)) (fun j => ei (g j)) (fun j => ea (g j))
      (z := z) inp.snd.fst (inp.fst.trans (hdata.dim.reindex g))
    · intro κ π u e h
      let f := g ∘ π
      have hc : Fast (B ∘ f) _ (fun j => unary
          (rank (eo (f j) (site (f j) (u j))) (a (π j) (site (f j) (u j))))) :=
        (inp.snd.snd.fst.reindex π).congr fun j => by
          change unary (choice (eo (f j)) (site (f j)) (a (π j)) (z (π j))) = _
          rw [e j]; rfl
      apply (hl f (fun j => a (π j)) u (fun j => d (π j)) (inp.fst.reindex π) h hc (inp.snd.snd.snd.reindex π)).congr
      intro j
      exact congrArg (fun w => r.rep (f j) (U (f j) (a (π j)) w (d (π j)))) (e j).symm
    · intro κ π u e _
      apply ((inp.fst.reindex π).trans (r.zero.reindex (g ∘ π))).congr
      intro j
      refine congrArg (r.rep (g (π j))) ?_
      change 0 = U (g (π j)) (a (π j)) (z (π j)) (d (π j))
      rw [e j,hu]
  right := by
    let J := AskRight I A D
    let g : J → ι := Sigma.fst
    let z := fun j : J => j.2.2
    let d := fun j : J => j.2.1
    have sm := sizeSum (I := fun j => I (g j)) (A := fun j => A (g j)) (fun j => ei (g j)) (fun j => ea (g j))
      z (hdata.dim.small.reindex g) (hborder.small.reindex g)
    have sd := sizeRank (D := fun j => D (g j)) (fun j => ed (g j)) d (hdir.small.reindex g)
    have inp := Fast.refl ((hdir.1.reindex g).pair (sd.pair sm))
    apply sumCases (I := fun j => I (g j)) (A := fun j => A (g j)) (fun j => ei (g j)) (fun j => ea (g j))
      (z := z) inp.snd.snd (inp.fst.trans (hdata.dim.reindex g))
    · intro κ π u e h
      let f := g ∘ π
      apply (hr f u (fun j => d (π j)) (inp.fst.reindex π) h (inp.snd.fst.reindex π)).congr
      intro j
      exact congrArg (fun w => r.rep (f j) (V (f j) (d (π j)) w)) (e j).symm
    · intro κ π u e _
      apply ((inp.fst.reindex π).trans (r.zero.reindex (g ∘ π))).congr
      intro j
      refine congrArg (r.rep (g (π j))) ?_
      change 0 = V (g (π j)) (d (π j)) (z (π j))
      rw [e j,hv]

end
end Sudoku.Frontier.Offset.Wing
