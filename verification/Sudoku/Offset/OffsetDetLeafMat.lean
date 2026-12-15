import Sudoku.Offset.OffsetLeafBase
import Sudoku.Offset.OffsetDet
import Sudoku.Offset.OffsetTest

/-! Read one digit from the live choice vector for an original row.
An auxiliary row has a fixed value and uses digit zero. All entry
queries share the same row and column enumeration. -/
namespace Sudoku.Frontier.Offset.Leaf
open SimplexCall
open scoped Classical
noncomputable section

private def joinOrder {I A : Type} [Fintype I] [Fintype A]
    (ei : Order I) (ea : Order A) :
    Fin (Fintype.card I + Fintype.card A) ≃ I ⊕ A :=
  finSumFinEquiv.symm.trans (ei.sumCongr ea)

private theorem joinRank {I A : Type} [Fintype I] [Fintype A]
    (ei : Order I) (ea : Order A) (j : Fin (Fintype.card I + Fintype.card A)) :
    sumRank ei ea (joinOrder ei ea j) = j.val := by
  have h (a : I ⊕ A) : sumRank ei ea a = ((joinOrder ei ea).symm a).val := by
    cases a <;> rfl
  rw [h,Equiv.symm_apply_apply]

variable {ι : Type} {B : ι → ℕ} {x : ι → Bits} {K : ι → Type} [∀ i, CommRing (K i)]
  {W : ι → Pool} {I A : ι → Type} [∀ i, Fintype (I i)] [∀ i, Fintype (A i)]
  {r : Scalar B x K} {ex : ∀ i, Sites (W i)} {eo : ∀ i, Options (W i)}
  {ei : ∀ i, Order (I i)} {ea : ∀ i, Order (A i)}
  {s : ∀ i, Finset (W i).X} {site : ∀ i, I i → (W i).X} {t : ∀ i j, (W i).OptionAt j → K i}
  {M : ∀ i, Pick (W i) → Matrix (I i ⊕ A i) (I i ⊕ A i) (K i)}

private theorem choice_read (d : Data r ex eo ei s site t)
    (mem : ∀ i j, site i j ∈ s i) (a : ∀ i, Pick (W i))
    (digits : Fast B x (fun i => vec (Fintype.card (W i).X) (fun j =>
      unary (if ex i j ∈ s i then rank (eo i (ex i j)) (a i (ex i j)) else 0))))
    {κ : Type} (f : κ → ι) {y : κ → Bits}
    (row : ∀ j, I (f j) ⊕ A (f j))
    (hx : Fast (B ∘ f) y (x ∘ f))
    (hr : Fast (B ∘ f) y (fun j => unary (sumRank (ei (f j)) (ea (f j)) (row j)))) :
    Fast (B ∘ f) y (fun j => unary (choice (eo (f j)) (site (f j)) (a (f j)) (row j))) := by
  let guard j := decide (sumRank (ei (f j)) (ea (f j)) (row j) < Fintype.card (I (f j)))
  have hg : Fast (B ∘ f) y (fun j => [guard j]) := hr.lt (hx.trans (d.dim.reindex f))
  apply hg.test
  · let J := {j // guard j = true}
    let π : J → κ := Subtype.val
    have original (j : J) : ∃ k, row (π j) = .inl k := by
      have h : sumRank (ei (f (π j))) (ea (f (π j))) (row (π j)) < Fintype.card (I (f (π j))) :=
        of_decide_eq_true j.property
      cases e : row (π j) with
      | inl k => exact ⟨k,rfl⟩
      | inr k =>
        rw [e] at h
        exact False.elim ((Nat.not_lt.mpr (Nat.le_add_right _ _)) h)
    choose k hk using original
    let g := f ∘ π
    have hsource : Fast (B ∘ g) (y ∘ π) (x ∘ g) := hx.reindex π
    have hrow : Fast (B ∘ g) (y ∘ π) (fun j => unary (rank (ei (g j)) (k j))) :=
      (hr.reindex π).congr fun j => by
        simp only [Function.comp_apply,hk]; rfl
    let o (j : J) := site (g j) (k j)
    let idx (j : J) := (ex (g j)).symm (o j)
    have hsite : Fast (B ∘ g) (y ∘ π) (fun j => unary (idx j).val) :=
      (hsource.pair hrow).trans (d.owner.reindex fun j : J => ⟨g j,k j⟩)
    let v := fun i j => unary (if ex i j ∈ s i then rank (eo i (ex i j)) (a i (ex i j)) else 0)
    have hvec : Fast (B ∘ g) (y ∘ π) (fun j => vec (Fintype.card (W (g j)).X) (v (g j))) :=
      hsource.trans (digits.reindex g)
    apply (hvec.get (f := fun j => v (g j)) (j := idx) hsite).congr
    intro j
    change v (g j) (idx j) = unary (choice (eo (f (π j))) (site (f (π j))) (a (f (π j))) (row (π j)))
    rw [hk j]
    let digit := fun w : (W (g j)).X =>
      unary (if w ∈ s (g j) then rank (eo (g j) w) (a (g j) w) else 0)
    refine (congrArg digit ((ex (g j)).apply_symm_apply (o j))).trans ?_
    unfold digit o
    rw [ite_eq_left (mem _ _)]
    rfl
  · let J := {j // guard j = false}
    let π : J → κ := Subtype.val
    apply (Fast.const (hx.reindex π).1 (unary 0)).congr
    intro j
    change unary 0 = unary (choice (eo (f (π j))) (site (f (π j))) (a (f (π j))) (row (π j)))
    have hg' : ¬ sumRank (ei (f (π j))) (ea (f (π j))) (row (π j)) < Fintype.card (I (f (π j))) :=
      of_decide_eq_false j.property
    cases he : row (π j) with
    | inr => rfl
    | inl u =>
      rw [he] at hg'
      exact False.elim (hg' ((ei (f (π j))).symm u).isLt)

theorem determinant [∀ i, DecidableEq (I i)] [∀ i, DecidableEq (A i)]
    (d : Data r ex eo ei s site t) (hm : MatrixData r eo ei ea site M)
    (mem : ∀ i j, site i j ∈ s i) (a : ∀ i, Pick (W i))
    (digits : Fast B x (fun i => vec (Fintype.card (W i).X) (fun j =>
      unary (if ex i j ∈ s i then rank (eo i (ex i j)) (a i (ex i j)) else 0)))) :
    r.Has (fun i => (M i (a i)).det) := by
  let e := fun i => joinOrder (ei i) (ea i)
  have hn := d.dim.add hm.border
  apply r.detEquiv e (fun i => M i (a i)) hn
  apply Fast.matrix (fun i => (M i (a i)).submatrix (e i) (e i)) r.rep hn
  intro κ f y u v h hu hv
  let row j := e (f j) (u j)
  let col j := e (f j) (v j)
  have hr : Fast (B ∘ f) y (fun j => unary (sumRank (ei (f j)) (ea (f j)) (row j))) :=
    hu.congr fun j => congrArg unary (joinRank ..).symm
  have hc : Fast (B ∘ f) y (fun j => unary (sumRank (ei (f j)) (ea (f j)) (col j))) :=
    hv.congr fun j => congrArg unary (joinRank ..).symm
  have hd := choice_read d mem a digits f row h hr
  exact (h.pair (hr.pair (hd.pair hc))).trans
    (hm.entry.reindex fun j : κ => ⟨f j,a (f j),row j,col j⟩)

end
end Sudoku.Frontier.Offset.Leaf
