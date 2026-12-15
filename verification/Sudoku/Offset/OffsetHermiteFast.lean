import Sudoku.Offset.OffsetHermiteDefs
import Sudoku.Offset.OffsetJet

/-! Fixed-code Hermite evaluation over arbitrary uniformly represented rings.
The only inverses supplied are those of differences between distinct nodes. -/
namespace Sudoku.Frontier.Offset.Hermite
open Polynomial SimplexJets SimplexJetArrays
noncomputable section
variable {ι : Type} {B : ι → ℕ} {x : ι → Bits} {K : ι → Type} [∀ i, CommRing (K i)]
variable (r : Scalar B x K) {v H : ι → ℕ}

/-- A table is accessed by its index, using unary words on the auxiliary port. -/
abbrev At (v : ι → ℕ) (g : ∀ i, Fin (v i) → Bits) :=
  Fast (fun j : Σ i, Fin (v i) => B j.1)
      (fun j => pair (x j.1) (unary j.2.val)) (fun j => g j.1 j.2)

theorem powerSum (hH : Fast B x (fun i => unary (H i))) {a : ∀ i, K i}
    (ha : r.Has a) : r.Has (fun i => ∑ k : Fin (H i), (a i)^k.val) := by
  apply r.sum _ hH
  let I := Σ i, Fin (H i)
  let f : I → ι := Sigma.fst
  have u := Scalar.extendFin hH
  exact (r.pull f u.fst).pow (a := fun j => a (f j)) (n := fun j => j.2.val)
    (u.fst.trans (ha.reindex f)) u.snd

theorem factor_fast (hH : Fast B x (fun i => unary (H i))) {a : ∀ i, K i}
    (ha : r.Has a) : (r.jet hH).Has (fun i => factor (H i) (a i)) := by
  let s := r.jet hH
  have c := r.lift hH ha
  have d := s.sub (a := fun _ => 0) s.zero (s.mul (r.eps hH) c)
  exact s.mul c (powerSum s hH d)

theorem weight_fast (hH : Fast B x (fun i => unary (H i)))
    (hv : Fast B x (fun i => unary (v i)))
    {z : ∀ i, Jet (K i) (H i)} {k : ∀ i, Fin (v i)}
    (t : ∀ i, Fin (v i) → K i) (inv : ∀ i, Fin (v i) → Fin (v i) → K i)
    (hz : (r.jet hH).Has z) (hk : Fast B x (fun i => unary (k i).val))
    (hi : At (B := B) (x := x) v (fun i j => r.rep i (inv i (k i) j))) :
    (r.jet hH).Has (fun i => weight (t i) (H i) (inv i) (k i) (z i)) := by
  let s := r.jet hH
  apply s.mul hz
  apply s.prod _ hv
  let I := Σ i, Fin (v i)
  let f : I → ι := Sigma.fst
  have u := Scalar.extendFin hv
  let q := r.pull f u.fst
  have hh := u.fst.trans (hH.reindex f)
  let p := q.jet (n := H ∘ f) hh
  have h := (u.snd.natEq (u.fst.trans (hk.reindex f)))
  have c := factor_fast q (H := H ∘ f) hh (a := fun j => inv j.1 (k j.1) j.2) hi
  have d := p.pow c (n := H ∘ f) hh
  apply (h.cond p.one d).congr
  intro j
  simp only [Function.comp_apply,decide_eq_true_eq,Fin.val_inj]
  split <;> rfl

theorem block_fast (hH : Fast B x (fun i => unary (H i)))
    (hv : Fast B x (fun i => unary (v i)))
    {k : ∀ i, Fin (v i)} (t : ∀ i, Fin (v i) → K i)
    (hk : Fast B x (fun i => unary (k i).val))
    (ht : At (B := B) (x := x) v (fun i j => r.rep i (t i j))) :
    r.Has (fun i => (block (t i) (H i) (k i)).eval 0) := by
  let g (i : ι) (j : Fin (v i)) := if j = k i then 1 else (0 - t i j) ^ H i
  suffices h : r.Has (fun i => ∏ j, g i j) by
    refine h.congr ?_
    intro i
    dsimp only [block]
    rw [eval_prod]
    congr 1
    exact Finset.prod_congr rfl fun j _ => by by_cases e : j = k i <;> simp [e, g]
  apply r.prod g hv
  let I := Σ i, Fin (v i)
  let f : I → ι := Sigma.fst
  have u := Scalar.extendFin hv
  let q := r.pull f u.fst
  have hh := u.fst.trans (hH.reindex f)
  have h := (u.snd.natEq (u.fst.trans (hk.reindex f)))
  have c := q.sub (a := fun _ => 0) (b := fun j => t j.1 j.2) q.zero ht
  have d := q.pow c (n := H ∘ f) hh
  apply (h.cond q.one d).congr
  intro j
  simp only [g, Function.comp_apply,decide_eq_true_eq,Fin.val_inj]
  split <;> rfl

end
end Sudoku.Frontier.Offset.Hermite
