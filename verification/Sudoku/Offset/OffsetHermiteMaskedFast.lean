import Sudoku.Offset.OffsetHermiteMasked
import Sudoku.Offset.OffsetHermiteFast

/-! Evaluate masked nodal products using only a Boolean membership test over
the original coordinate interval. This avoids extracting a subfamily order. -/
namespace Sudoku.Frontier.Offset.Hermite
open Polynomial SimplexJets
noncomputable section
variable {ι : Type} {B : ι → ℕ} {x : ι → Bits}
    {K L : ι → Type} [∀ i, CommRing (K i)] [∀ i, CommRing (L i)]
    {v R : ι → ℕ}

theorem mweight_fast (r : Scalar B x K)
    (hR : Fast B x (fun i => unary (R i))) (hv : Fast B x (fun i => unary (v i)))
    {k : ∀ i, Fin (v i)} (keep : ∀ i, Fin (v i) → Bool)
    (inv : ∀ i, Fin (v i) → Fin (v i) → K i)
    (hk : Fast B x (fun i => unary (k i).val))
    (hi : At (B := B) (x := x) v (fun i j => r.rep i (inv i (k i) j)))
    (hm : At (B := B) (x := x) v (fun i j => [keep i j])) :
    (r.jet hR).Has (fun i => mweight (R i) (keep i) (inv i) (k i)) := by
  apply (r.jet hR).prod _ hv
  let I := Σ i, Fin (v i)
  let f : I → ι := Sigma.fst
  have u := Scalar.extendFin hv
  let q := r.pull f u.fst
  have hh := u.fst.trans (hR.reindex f)
  let p := q.jet (n := R ∘ f) hh
  have h := hm.and (u.snd.natEq (u.fst.trans (hk.reindex f))).not
  have c := factor_fast q (H := R ∘ f) hh (a := fun j => inv j.1 (k j.1) j.2) hi
  have d := p.pow c (n := R ∘ f) hh
  apply (h.cond d p.one).congr
  intro j
  simp only [Function.comp_apply, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
    Fin.val_inj, ne_eq]
  split <;> rfl

theorem mblock_fast (r : Scalar B x L)
    (hR : Fast B x (fun i => unary (R i))) (hv : Fast B x (fun i => unary (v i)))
    {k : ∀ i, Fin (v i)} (t : ∀ i, Fin (v i) → K i)
    (keep : ∀ i, Fin (v i) → Bool) (φ : ∀ i, K i →+* L i) (ψ : ∀ i, (K i)[X] →+* L i)
    (hc : ∀ i z, ψ i (C z) = φ i z) (hX : r.Has (fun i => ψ i X))
    (hk : Fast B x (fun i => unary (k i).val))
    (ht : At (B := B) (x := x) v (fun i j => r.rep i (φ i (t i j))))
    (hm : At (B := B) (x := x) v (fun i j => [keep i j])) :
    r.Has (fun i => ψ i (mblock (t i) (R i) (keep i) (k i))) := by
  let g (i : ι) (j : Fin (v i)) :=
    if keep i j = true ∧ j ≠ k i then (ψ i X - φ i (t i j)) ^ R i else 1
  suffices h : r.Has (fun i => ∏ j, g i j) by
    refine h.congr ?_
    intro i
    simp only [mblock, map_prod, apply_ite (ψ i), map_one, map_pow, map_sub, hc, g]
  apply r.prod g hv
  let I := Σ i, Fin (v i)
  let f : I → ι := Sigma.fst
  have u := Scalar.extendFin hv
  let q := r.pull f u.fst
  have hh := u.fst.trans (hR.reindex f)
  have h := hm.and (u.snd.natEq (u.fst.trans (hk.reindex f))).not
  have c := q.sub (a := fun j => ψ j.1 X) (b := fun j => φ j.1 (t j.1 j.2))
    (u.fst.trans (hX.reindex f)) ht
  have d := q.pow c (n := R ∘ f) hh
  apply (h.cond d q.one).congr
  intro j
  simp only [g, Function.comp_apply, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
    Fin.val_inj, ne_eq]
  split <;> rfl

theorem reset_fast (r : Scalar B x L)
    (hR : Fast B x (fun i => unary (R i))) (hv : Fast B x (fun i => unary (v i)))
    (iv : ∀ i, Fin (v i) → K i)
    (keep : ∀ i, Fin (v i) → Bool) (φ : ∀ i, K i →+* L i) (ψ : ∀ i, (K i)[X] →+* L i)
    (hc : ∀ i z, ψ i (C z) = φ i z) (hX : r.Has (fun i => ψ i X))
    (hi : At (B := B) (x := x) v (fun i j => r.rep i (φ i (iv i j))))
    (hm : At (B := B) (x := x) v (fun i j => [keep i j])) :
    r.Has (fun i => ψ i (reset (R i) (keep i) (iv i))) := by
  let g (i : ι) (j : Fin (v i)) :=
    if keep i j then (1 - ψ i X * φ i (iv i j)) ^ R i else 1
  suffices h : r.Has (fun i => ∏ j, g i j) by
    refine h.congr ?_
    intro i
    simp only [reset, map_prod, apply_ite (ψ i), map_one, map_pow, map_sub, map_mul, hc, g]
  apply r.prod g hv
  let I := Σ i, Fin (v i)
  let f : I → ι := Sigma.fst
  have u := Scalar.extendFin hv
  let q := r.pull f u.fst
  have hh := u.fst.trans (hR.reindex f)
  have c := q.mul (a := fun j => ψ j.1 X) (b := fun j => φ j.1 (iv j.1 j.2))
    (u.fst.trans (hX.reindex f)) hi
  have d := q.pow (q.sub (a := fun _ => 1) q.one c) (n := R ∘ f) hh
  apply (hm.cond d q.one).congr
  intro j
  simp only [g, Function.comp_apply]
  split <;> rfl

end
end Sudoku.Frontier.Offset.Hermite
