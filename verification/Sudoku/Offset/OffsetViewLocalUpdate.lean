import Sudoku.Offset.OffsetWingBase
import Sudoku.Offset.OffsetJet
import Sudoku.Offset.SimplexCallLift

/-! Replace the live square of an entry program at a Taylor node.
Only the local row option is available to the new square. All other
queries read the inherited entry and lift it into the Taylor ring. -/
namespace Sudoku.Frontier.Offset.Leaf
open SimplexCall SimplexJets

variable {ι : Type} {B : ι → ℕ} {x : ι → Bits} {K : ι → Type} [∀ i, CommRing (K i)]
    {W : ι → Pool} {I A : ι → Type} [∀ i, Fintype (I i)] [∀ i, Fintype (A i)]
    {eo : ∀ i, Options (W i)} {ei : ∀ i, Order (I i)} {ea : ∀ i, Order (A i)}
    {site : ∀ i, I i → (W i).X}
    {M : ∀ i, Pick (W i) → Matrix (I i ⊕ A i) (I i ⊕ A i) (K i)}

theorem MatrixData.jetUpdate (r : Scalar B x K) (hm : MatrixData r eo ei ea site M)
    (hdim : Fast B x (fun i => unary (Fintype.card (I i))))
    {H : ι → ℕ} (hh : Fast B x (fun i => unary (H i)))
    (R : ∀ i, Pick (W i) → Matrix (I i) (I i) (Jet (K i) (H i)))
    (hR : ∀ {κ : Type} (f : κ → ι) {y : κ → Bits} (a : ∀ j, Pick (W (f j)))
      (u v : ∀ j, I (f j)) (hy : Fast (B ∘ f) y (x ∘ f)),
      Fast (B ∘ f) y (fun j => unary (rank (ei (f j)) (u j))) →
      Fast (B ∘ f) y (fun j => unary (rank (eo (f j) (site (f j) (u j)))
        (a j (site (f j) (u j))))) →
      Fast (B ∘ f) y (fun j => unary (rank (ei (f j)) (v j))) →
      ((r.jet hh).pull f hy).Has (fun j => R (f j) (a j) (u j) (v j))) :
    MatrixData (r.jet hh) eo ei ea site (fun i a =>
      SimplexCall.update ((M i a).map (algebraMap (K i) (Jet (K i) (H i)))) (R i a)) := by
  refine ⟨hm.border, ?_⟩
  let J := AskMat W I A
  let p : J → ι := Sigma.fst
  let row : ∀ j : J, I (p j) ⊕ A (p j) := fun j => j.2.2.1
  let col : ∀ j : J, I (p j) ⊕ A (p j) := fun j => j.2.2.2
  let a : ∀ j : J, Pick (W (p j)) := fun j => j.2.1
  let y : J → Bits := fun j => pair (x (p j)) (pair (unary (sumRank (ei (p j)) (ea (p j)) (row j)))
    (pair (unary (choice (eo (p j)) (site (p j)) (a j) (row j)))
      (unary (sumRank (ei (p j)) (ea (p j)) (col j)))))
  let new := fun j : J => SimplexCall.update ((M (p j) (a j)).map
    (algebraMap (K (p j)) (Jet (K (p j)) (H (p j))))) (R (p j) (a j))
  have inp : Fast (B ∘ p) y y := Fast.refl hm.entry.1
  have dim := inp.fst.trans (hdim.reindex p)
  have old := (r.pull p inp.fst).lift (n := H ∘ p) (inp.fst.trans (hh.reindex p))
    (a := fun j => M (p j) (a j) (row j) (col j)) hm.entry
  apply Wing.sumCases (I := fun j => I (p j)) (A := fun j => A (p j)) (fun j => ei (p j))
    (fun j => ea (p j)) (z := row) inp.snd.fst dim
  · intro κ f u hu hrow
    apply Wing.sumCases (I := fun j => I (p (f j))) (A := fun j => A (p (f j)))
      (fun j => ei (p (f j))) (fun j => ea (p (f j))) (z := fun j => col (f j))
      (inp.snd.snd.snd.reindex f) (dim.reindex f)
    · intro ν g v hv hcol
      let q := f ∘ g
      have opt : Fast (B ∘ p ∘ q) (y ∘ q)
          (fun j => unary (rank (eo (p (q j)) (site (p (q j)) (u (g j))))
            (a (q j) (site (p (q j)) (u (g j)))))) := by
        apply (inp.snd.snd.fst.reindex q).congr
        intro j
        change unary (choice (eo (p (q j))) (site (p (q j))) (a (q j)) (row (f (g j)))) = _
        rw [hu]
        rfl
      apply (hR (p ∘ q) (fun j => a (q j)) (fun j => u (g j)) v
        (inp.fst.reindex q) (hrow.reindex g) opt hcol).congr
      intro j
      change _ = (r.jet hh).rep (p (f (g j)))
        (new (f (g j)) (row (f (g j))) (col (f (g j))))
      rw [hu, hv]
      rfl
    · intro ν g v hv _
      apply (old.reindex (f ∘ g)).congr
      intro j
      let t := f (g j)
      change (r.jet hh).rep (p t) (algebraMap (K (p t)) (Jet (K (p t)) (H (p t)))
        (M (p t) (a t) (row (f (g j))) (col (f (g j))))) =
          (r.jet hh).rep (p t) (new (f (g j)) (row (f (g j))) (col (f (g j))))
      rw [hu, hv]
      rfl
  · intro κ f u hu _
    apply (old.reindex f).congr
    intro j
    let t := f j
    change (r.jet hh).rep (p t) (algebraMap (K (p t)) (Jet (K (p t)) (H (p t)))
      (M (p t) (a t) (row (f j)) (col t))) =
        (r.jet hh).rep (p t) (new t (row (f j)) (col t))
    rw [hu]
    cases col t <;> rfl

end Sudoku.Frontier.Offset.Leaf
