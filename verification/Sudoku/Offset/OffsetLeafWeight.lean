import Sudoku.Offset.OffsetLeafLive
import Sudoku.Offset.OffsetLeafPull
import Sudoku.Offset.OffsetJet

/-! After decoding a tuple, evaluate the active weights.  Every inactive
site contributes exactly a factor one and needs no option lookup. -/
namespace Sudoku.Frontier.Offset.Leaf
open SimplexCall Finset
open scoped Classical
noncomputable section

variable {ι : Type} {B : ι → ℕ} {x : ι → Bits} {K : ι → Type} [∀ i, CommRing (K i)]
  {W : ι → Pool} {I : ι → Type} [∀ i, Fintype (I i)]
  {r : Scalar B x K} {ex : ∀ i, Sites (W i)} {eo : ∀ i, Options (W i)}
  {ei : ∀ i, Order (I i)} {s : ∀ i, Finset (W i).X}
  {site : ∀ i, I i → (W i).X} {t : ∀ i j, (W i).OptionAt j → K i}
  (d : Data r ex eo ei s site t)

private theorem atSite {z : ∀ i, (W i).X}
    {v : ∀ i, (W i).X → Bits}
    (h : Fast (fun j : Ask W => B j.1)
      (fun j => pair (x j.1) (unary (rank (ex j.1) j.2))) (fun j => v j.1 j.2))
    (hz : Fast B x (fun i => unary (rank (ex i) (z i)))) :
    Fast B x (fun i => v i (z i)) :=
  ((Fast.refl hz.1).pair hz).trans (h.reindex (fun i => ⟨i,z i⟩))

include d in
theorem widths : Fast B x (fun i =>
    vec (Fintype.card (W i).X) (fun j => unary (width (ex i) (s i) j))) := by
  apply Fast.vec _ d.count
  let J := Σ i, Fin (Fintype.card (W i).X)
  let a : J → Ask W := fun j => ⟨j.1,ex j.1 j.2⟩
  have ctx := Scalar.extendFin d.count
  have key := ctx.congr (z := fun j : J => pair (x (a j).1)
      (unary (rank (ex (a j).1) (a j).2))) fun j => by simp [a,rank]
  have test := key.trans (d.active.reindex a)
  have opts := key.trans (d.options.reindex a)
  apply (test.cond opts (Fast.const ctx.1 (unary 1))).congr
  intro j
  change (if flag (W := W j.1) (s j.1) (ex j.1 j.2) then
      unary (Fintype.card ((W j.1).OptionAt (ex j.1 j.2))) else unary 1) =
    unary (width (ex j.1) (s j.1) j.2)
  simp only [flag,width,decide_eq_true_eq]
  split <;> rfl

include d in
private theorem oneWeight (a : ∀ i, Pick (W i))
    (ha : Fast B x (fun i => tuple (ex i) (eo i) (s i) (a i)))
    (j : ∀ i, Fin (Fintype.card (W i).X)) (hj : Fast B x (fun i => unary (j i).val)) :
    r.Has (fun i => if ex i (j i) ∈ s i then t i _ (a i (ex i (j i))) else 1) := by
  let z := fun i => ex i (j i)
  have h : Fast B x (fun i => unary (rank (ex i) (z i))) :=
    hj.congr fun i => by simp [z,rank]
  have test := atSite (W := W) (z := z) (ex := ex)
    (v := fun i k => [flag (W := W i) (s i) k]) d.active h
  unfold tuple at ha
  have hit := Fast.get (j := j) ha hj
  apply Fast.test test
  · let J := {i // flag (W := W i) (s i) (z i) = true}
    let f : J → ι := Subtype.val
    have mem (u : J) : z (f u) ∈ s (f u) := of_decide_eq_true u.property
    have hh := (hit.reindex f).congr (z := fun u =>
        unary (rank (eo (f u) (z (f u))) (a (f u) (z (f u))))) fun u => by
      simp only [Function.comp_apply, z, ite_eq_left (mem u)]
    have ctx := (Fast.refl h.1).reindex f
    let arg : J → AskOpt W := fun u => ⟨f u,z (f u),a (f u) (z (f u))⟩
    exact ((ctx.pair ((h.reindex f).pair hh)).trans (d.weights.reindex arg)).congr
      fun u => by simp only [Function.comp_apply,arg,z,f, ite_eq_left (mem u)]
  · let J := {i // flag (W := W i) (s i) (z i) = false}
    let f : J → ι := Subtype.val
    have mem (u : J) : z (f u) ∉ s (f u) := of_decide_eq_false u.property
    exact (r.one.reindex f).congr fun u => by
      exact congrArg (r.rep (f u)) (ite_eq_right (mem u)).symm

include d in
theorem weightsFast (a : ∀ i, Pick (W i))
    (ha : Fast B x (fun i => tuple (ex i) (eo i) (s i) (a i))) :
    r.Has (fun i => weight (s i) (t i) (a i)) := by
  let w i (j : (W i).X) := if j ∈ s i then t i j (a i j) else 1
  let J := Σ i, Fin (Fintype.card (W i).X)
  let f : J → ι := Sigma.fst
  have h := Scalar.extendFin d.count
  let p := d.pull f h.fst
  have piece := oneWeight p (fun j => a (f j)) (h.fst.trans (ha.reindex f)) (fun u => u.2) h.snd
  apply (r.prod (fun i j => w i (ex i j)) d.count piece).congr
  intro i
  apply congrArg (r.rep i)
  refine (Equiv.prod_comp (ex i) (w i)).trans ?_
  simp [w,weight]

end
end Sudoku.Frontier.Offset.Leaf
