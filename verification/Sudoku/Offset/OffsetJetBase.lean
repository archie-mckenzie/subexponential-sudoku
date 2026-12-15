import Sudoku.Offset.OffsetScalarPull
import Sudoku.Offset.OffsetTest
import Sudoku.Offset.SimplexJetArrays

/-! A single Taylor layer is stored as a vector of the scalar representations.
All projections below operate directly on those framed coefficient words. -/
namespace Sudoku.Frontier.Offset.Scalar
open SimplexJets SimplexJetArrays
noncomputable section

variable {ι : Type} {B : ι → ℕ} {x : ι → Bits} {K : ι → Type} [∀ i, CommRing (K i)]
variable (r : Scalar B x K) {n : ι → ℕ}

def jetRep (n : ι → ℕ) (i : ι) (z : Jet (K i) (n i)) :=
  vec (n i) (fun j => r.rep i (pack z j))

abbrev JetHas (n : ι → ℕ) (z : ∀ i, Jet (K i) (n i)) :=
  Fast B x (fun i => r.jetRep n i (z i))

variable (hn : Fast B x (fun i => unary (n i)))

include hn in
theorem jetSize :
    Small (fun j : Σ i, Jet (K i) (n i) => B j.1)
      (fun j => (r.jetRep n j.1 j.2).length) := by
  let I := Σ i, Jet (K i) (n i)
  exact Small.vec (fun (j : I) k => r.rep j.1 (pack j.2 k))
    (hn.small.reindex (fun j : I => j.1))
    (r.size.reindex (fun u : Σ j : I, Fin (n j.1) => ⟨u.1.1,pack u.1.2 u.2⟩))

variable {z w : ∀ i, Jet (K i) (n i)} {j : ∀ i, Fin (n i)}

theorem jetGet (hz : r.JetHas n z) (hj : Fast B x (fun i => unary (j i).val)) :
    r.Has (fun i => pack (z i) (j i)) :=
  Fast.get (f := fun i k => r.rep i (pack (z i) k)) (j := j) hz hj

include hn in
theorem extendFin : Fast (fun u : Σ i, Fin (n i) => B u.1)
    (fun u => pair (x u.1) (unary u.2.val)) (fun u => pair (x u.1) (unary u.2.val)) := by
  let I := Σ i, Fin (n i)
  apply Fast.refl
  apply Small.pair (hn.1.reindex (fun u : I => u.1))
  simp only [unary_length]
  exact (hn.small.reindex (fun u : I => u.1)).mono fun u => u.2.isLt.le

include hn in
private theorem unitAt (a : ∀ i, K i) (ha : r.Has a) (k : ℕ)
    (h : ∀ i, pack (z i) = fun t => if t.val = k then a i else 0) :
    r.JetHas n z := by
  apply Fast.vec (fun i t => r.rep i (pack (z i) t)) hn
  let I := Σ i, Fin (n i)
  have input := extendFin hn
  have c := input.snd.natEq (Fast.const input.1 (unary k))
  have u := input.fst.trans (ha.reindex (fun j : I => j.1))
  have v := input.fst.trans (r.zero.reindex (fun j : I => j.1))
  refine (c.cond u v).congr fun t => ?_
  simp only [h,decide_eq_true_eq,Function.comp_apply]
  split <;> rfl

include hn in
theorem jetLift {a : ∀ i, K i} (ha : r.Has a) :
    r.JetHas n (fun i => algebraMap (K i) (Jet (K i) (n i)) (a i)) :=
  r.unitAt hn a ha 0 (fun _ => pack_const _)

include hn in
theorem jetEps : r.JetHas n (fun i => SimplexJets.eps (K i) (n i)) :=
  r.unitAt hn (fun _ => 1) r.one 1 (fun _ => pack_eps _ _)

include hn in
theorem jetAdd (hz : r.JetHas n z) (hw : r.JetHas n w) :
    r.JetHas n (fun i => z i + w i) := by
  apply Fast.vec (fun i t => r.rep i (pack (z i + w i) t)) hn
  let I := Σ i, Fin (n i)
  let f : I → ι := Sigma.fst
  have input := extendFin hn
  let s := r.pull f input.fst
  let j : ∀ u : I, Fin (n (f u)) := Sigma.snd
  have u := s.jetGet (n := n ∘ f) (z := fun u => z (f u)) (j := j)
    (input.fst.trans (hz.reindex f)) input.snd
  have v := s.jetGet (n := n ∘ f) (z := fun u => w (f u)) (j := j)
    (input.fst.trans (hw.reindex f)) input.snd
  exact (s.add u v).congr fun i => by rw [pack_add]; rfl

include hn in
theorem jetSub (hz : r.JetHas n z) (hw : r.JetHas n w) :
    r.JetHas n (fun i => z i - w i) := by
  apply Fast.vec (fun i t => r.rep i (pack (z i - w i) t)) hn
  let I := Σ i, Fin (n i)
  let f : I → ι := Sigma.fst
  have input := extendFin hn
  let s := r.pull f input.fst
  let j : ∀ u : I, Fin (n (f u)) := Sigma.snd
  have u := s.jetGet (n := n ∘ f) (z := fun u => z (f u)) (j := j)
    (input.fst.trans (hz.reindex f)) input.snd
  have v := s.jetGet (n := n ∘ f) (z := fun u => w (f u)) (j := j)
    (input.fst.trans (hw.reindex f)) input.snd
  have e (i : ι) : pack (z i - w i) = pack (z i) - pack (w i) :=
    eq_sub_iff_add_eq.mpr ((pack_add _ _).symm.trans (congrArg pack (sub_add_cancel ..)))
  exact (s.sub u v).congr fun i => by rw [e]; rfl

end
end Sudoku.Frontier.Offset.Scalar
