import Sudoku.Offset.OffsetHermite
import Sudoku.Offset.OffsetHermiteMaskedFast

/-! Evaluate the prescribed polynomial directly in a target ring, without
ever constructing that polynomial. The same proof covers evaluation at
zero and the Taylor images at all child nodes. -/
namespace Sudoku.Frontier.Offset.Hermite
open Polynomial SimplexJets SimplexJetArrays
noncomputable section
variable {ι κ : Type} {B : ι → ℕ} {x : ι → Bits}
  {K L : ι → Type} [∀ i, CommRing (K i)] [∀ i, CommRing (L i)]
  {v R : ι → ℕ}

structure Image (r : Scalar B x K) (s : Scalar B x L)
    (φ : ∀ i, K i →+* L i) (ψ : ∀ i, (K i)[X] →+* L i) : Prop where
  constant : ∀ i a, ψ i (C a) = φ i a
  argument : s.Has (fun i => ψ i X)
  direct : Fast (fun j : Σ i, K i => B j.1)
    (fun j => pair (x j.1) (r.rep j.1 j.2)) (fun j => s.rep j.1 (φ j.1 j.2))

variable {r : Scalar B x K} {s : Scalar B x L}
    {φ : ∀ i, K i →+* L i} {ψ : ∀ i, (K i)[X] →+* L i} (im : Image r s φ ψ)

include im in
theorem Image.pull (f : κ → ι) {y : κ → Bits} (e : Fast (B ∘ f) y (x ∘ f)) :
    Image (r.pull f e) (s.pull f e) (fun i => φ (f i)) (fun i => ψ (f i)) := by
  refine ⟨fun i => im.constant (f i), e.trans (im.argument.reindex f), ?_⟩
  let J := Σ i : κ, K (f i)
  let g : J → (Σ i, K i) := fun j => ⟨f j.1,j.2⟩
  let p : J → κ := Sigma.fst
  let z := fun j : J => pair (y (p j)) (r.rep (f (p j)) j.2)
  have u : Fast (B ∘ f ∘ p) z z :=
    Fast.refl ((e.1.reindex p).pair (r.size.reindex g))
  exact ((u.fst.trans (e.reindex p)).pair u.snd).trans (im.direct.reindex g)

include im

theorem Image.apply {a : ∀ i, K i} (ha : r.Has a) : s.Has (fun i => φ i (a i)) :=
  ((Fast.refl ha.1).pair ha).trans (im.direct.reindex (fun i => ⟨i,a i⟩))

theorem Image.table {a : ∀ i, Fin (v i) → K i}
    (hv : Fast B x (fun i => unary (v i)))
    (ha : At (B := B) (x := x) v (fun i j => r.rep i (a i j))) :
    At (B := B) (x := x) v (fun i j => s.rep i (φ i (a i j))) := by
  let I := Σ i, Fin (v i)
  let f : I → ι := Sigma.fst
  exact (im.pull f (Scalar.extendFin hv).fst).apply (a := fun j => a j.1 j.2) ha

theorem Image.inner {z : ∀ i, Jet (K i) (R i)} {a : ∀ i, K i}
    (hR : Fast B x (fun i => unary (R i))) (hz : (r.jet hR).Has z)
    (ha : r.Has a) :
    s.Has (fun i => ∑ j : Fin (R i), φ i (pack (z i) j) * (ψ i X - φ i (a i))^j.val) := by
  apply s.sum _ hR
  let I := Σ i, Fin (R i)
  let f : I → ι := Sigma.fst
  have u := Scalar.extendFin hR
  let q := r.pull f u.fst
  let p := s.pull f u.fst
  have h1 := q.jetGet (n := R ∘ f) (z := fun i => z (f i)) (j := fun i => i.2)
    (u.fst.trans (hz.reindex f)) u.snd
  have h2 := u.fst.trans ((s.sub im.argument (im.apply ha)).reindex f)
  have h3 := p.pow (a := fun i => ψ (f i) X - φ (f i) (a (f i)))
    (n := fun i => i.2.val) h2 u.snd
  exact p.mul ((im.pull f u.fst).apply h1) h3

theorem Image.prescribe_fast
    (hR : Fast B x (fun i => unary (R i))) (hv : Fast B x (fun i => unary (v i)))
    (t : ∀ i, Fin (v i) → K i) (keep : ∀ i, Fin (v i) → Bool)
    (inv : ∀ i, Fin (v i) → Fin (v i) → K i) (val : ∀ i, Fin (v i) → K i)
    (ht : At (B := B) (x := x) v (fun i j => r.rep i (t i j)))
    (hi : AtTwo (B := B) (x := x) v (fun i j k => r.rep i (inv i j k)))
    (hm : At (B := B) (x := x) v (fun i j => [keep i j]))
    (ha : At (B := B) (x := x) v (fun i j => r.rep i (val i j))) :
    s.Has (fun i => ψ i (prescribe (t i) (R i) (keep i) (inv i) (val i))) := by
  let g (i : ι) (k : Fin (v i)) := if keep i k then
    ψ i (mblock (t i) (R i) (keep i) k) * φ i (val i k) *
    ∑ j : Fin (R i), φ i (pack (mweight (R i) (keep i) (inv i) k) j) *
      (ψ i X - φ i (t i k))^j.val else 0
  suffices h : s.Has (fun i => ∑ k, g i k) by
    refine h.congr ?_
    intro i
    simp only [prescribe, map_sum, apply_ite (ψ i), map_zero, map_mul, map_pow, map_sub,
      im.constant,g]
  apply s.sum g hv
  let I := Σ i, Fin (v i)
  let f : I → ι := Sigma.fst
  have u := Scalar.extendFin hv
  let q := r.pull f u.fst
  let p := s.pull f u.fst
  let a := im.pull f u.fst
  have hh := u.fst.trans (hR.reindex f)
  have vv := u.fst.trans (hv.reindex f)
  let k : ∀ j : I, Fin ((v ∘ f) j) := fun j => j.2
  have w := Scalar.extendFin (n := v ∘ f) vv
  let j : (Σ i : I, Fin ((v ∘ f) i)) → I := fun i => ⟨i.1.1,i.2⟩
  have hm' := (w.fst.fst.pair w.snd).trans (hm.reindex j)
  have ht' := (w.fst.fst.pair w.snd).trans ((im.table (a := t) hv ht).reindex j)
  have wd := mweight_fast q (R := R ∘ f) (v := v ∘ f) hh vv (k := k)
    (fun i => keep i.1) (fun i => inv i.1) u.snd hi hm'
  have ib := a.inner (R := R ∘ f) (a := fun j => t j.1 j.2) hh wd ht
  have cb := mblock_fast p (R := R ∘ f) (v := v ∘ f) hh vv (k := k)
    (fun i => t i.1) (fun i => keep i.1) _ _ a.constant a.argument u.snd ht' hm'
  have vb := a.apply (a := fun j => val j.1 j.2) ha
  apply (hm.cond (p.mul (p.mul cb vb) ib) p.zero).congr
  intro i
  simp only [g]
  split <;> rfl

end
end Sudoku.Frontier.Offset.Hermite
