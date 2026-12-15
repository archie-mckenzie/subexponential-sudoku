import Sudoku.Offset.OffsetHermiteFast
import Sudoku.Offset.OffsetHermiteInverse
import Sudoku.Offset.OffsetHermiteIdentity
import Sudoku.Offset.OffsetResidueNode

/-! Reconstruction is an actual program with a fixed instruction table.
Its caller supplies access to the specialized child results, the unary
number of nodes, the precision, and the small modulus. -/
namespace Sudoku.Frontier.Offset.Hermite
open Polynomial SimplexJets SimplexJetArrays OffsetModuli
noncomputable section

variable {ι : Type} {B : ι → ℕ} {x : ι → Bits} {K : ι → Type} [∀ i, CommRing (K i)]
variable (r : Scalar B x K) {v H : ι → ℕ}

theorem read_fast (hH : Fast B x (fun i => unary (H i))) {a : ∀ i, K i}
    {z : ∀ i, Jet (K i) (H i)} (ha : r.Has a) (hz : (r.jet hH).Has z) :
    r.Has (fun i => ∑ j : Fin (H i), pack (z i) j * (0 - a i)^j.val) := by
  apply r.sum _ hH
  let I := Σ i, Fin (H i)
  let f : I → ι := Sigma.fst
  have u := Scalar.extendFin hH
  let q := r.pull f u.fst
  have h := u.fst.trans ((r.sub (a := fun _ => 0) r.zero ha).reindex f)
  have h₁ := q.jetGet (n := H ∘ f) (z := fun j => z (f j)) (j := fun j => j.2)
    (u.fst.trans (hz.reindex f)) u.snd
  have h₂ := q.pow (a := fun j => 0 - a (f j)) (n := fun j => j.2.val) h u.snd
  exact q.mul h₁ h₂

abbrev AtTwo (v : ι → ℕ) (g : ∀ i, Fin (v i) → Fin (v i) → Bits) :=
  At (B := fun j : Σ i, Fin (v i) => B j.1)
    (x := fun j => pair (x j.1) (unary j.2.val)) (fun j => v j.1)
    (fun j k => g j.1 j.2 k)

theorem result_fast (hH : Fast B x (fun i => unary (H i)))
    (hv : Fast B x (fun i => unary (v i)))
    (t : ∀ i, Fin (v i) → K i) (inv : ∀ i, Fin (v i) → Fin (v i) → K i)
    (z : ∀ i, Fin (v i) → Jet (K i) (H i))
    (ht : At (B := B) (x := x) v (fun i j => r.rep i (t i j)))
    (hi : AtTwo (B := B) (x := x) v (fun i j k => r.rep i (inv i j k)))
    (hz : At (B := B) (x := x) v (fun i j => r.jetRep H i (z i j))) :
    r.Has (fun i => result (t i) (H i) (inv i) (z i)) := by
  apply r.sum _ hv
  let I := Σ i, Fin (v i)
  let f : I → ι := Sigma.fst
  have u := Scalar.extendFin hv
  let q := r.pull f u.fst
  have hh := u.fst.trans (hH.reindex f)
  have vv := u.fst.trans (hv.reindex f)
  let k : ∀ i : I, Fin ((v ∘ f) i) := fun j => j.2
  have w := weight_fast q (v := v ∘ f) (H := H ∘ f) hh vv
    (k := k) (z := fun j => z j.1 j.2) (fun j => t j.1) (fun j => inv j.1)
    hz u.snd hi
  have t₁ := read_fast q (H := H ∘ f) hh (a := fun j => t j.1 j.2) ht w
  have w' := Scalar.extendFin (n := v ∘ f) vv
  have t₂ := block_fast q (v := v ∘ f) (H := H ∘ f) hh vv
    (k := k) (fun j => t j.1) u.snd
    ((w'.fst.fst.pair w'.snd).trans (ht.reindex (fun j : Σ i : I, Fin ((v ∘ f) i) =>
      ⟨j.1.1,j.2⟩)))
  exact q.mul t₂ t₁

def point (A : Type) [CommRing A] {n : ℕ} (i : Fin n) : A := ((i.val + 1 : ℕ) : A)

def dinv (A : Type) [CommRing A] {n : ℕ} (m : ℕ) (i j : Fin n) : A :=
  Node.invDiff A m (i.val + 1) (j.val + 1)

theorem point_fast (hv : Fast B x (fun i => unary (v i))) :
    At (B := B) (x := x) v (fun i j => r.rep i (point (K i) j)) := by
  let I := Σ i, Fin (v i)
  let f : I → ι := Sigma.fst
  have u := Scalar.extendFin hv
  exact (r.pull f u.fst).natCast (u.snd.add (.const u.1 (unary 1)))

theorem dinv_fast {m : ι → ℕ} (hm : Fast B x (fun i => unary (m i)))
    (hv : Fast B x (fun i => unary (v i))) :
    AtTwo (B := B) (x := x) v (fun i j k => r.rep i (dinv (K i) (m i) j k)) := by
  let I := Σ i, Fin (v i)
  let f : I → ι := Sigma.fst
  have u := Scalar.extendFin hv
  let J := Σ i : I, Fin (v i.1)
  let g : J → ι := fun j => j.1.1
  have w := Scalar.extendFin (n := v ∘ f) (u.fst.trans (hv.reindex f))
  exact (r.pull g w.fst.fst).invDiff (w.fst.fst.trans (hm.reindex g))
    (w.fst.snd.add (.const w.1 (unary 1))) (w.snd.add (.const w.1 (unary 1)))

theorem dinv_spec {A : Type} [CommRing A] {n u j : ℕ}
    (φ : ZMod (modulus u j) →+* A) (hv : n ≤ u)
    (a b : Fin n) (h : b ≠ a) :
    (point A a - point A b) * dinv A (modulus u j) a b = 1 := by
  apply Node.invDiff_spec φ (a.isLt.trans_le hv) (b.isLt.trans_le hv)
  exact fun e => h (Fin.ext (Nat.succ.inj e))

theorem recover {u j : ι → ℕ} (φ : ∀ i, ZMod (modulus (u i) (j i)) →+* K i)
    (hm : Fast B x (fun i => unary (modulus (u i) (j i))))
    (hH : Fast B x (fun i => unary (H i))) (hv : Fast B x (fun i => unary (v i)))
    (hle : ∀ i, v i ≤ u i)
    (f : ∀ i, (K i)[X]) (hd : ∀ i, (f i).natDegree < v i * H i)
    (hz : At (B := B) (x := x) v (fun i j =>
      r.jetRep H i (jet (H i) (point (K i) j) (f i)))) :
    r.Has (fun i => (f i).eval 0) := by
  let m i := modulus (u i) (j i)
  have a := result_fast r hH hv (fun i => point (K i)) (fun i => dinv (K i) (m i))
    (fun i k => jet (H i) (point (K i) k) (f i)) (point_fast r hv)
    (dinv_fast r hm hv) hz
  refine a.congr fun i => congrArg (r.rep i) ?_
  have hu := dinv_spec (φ i) (hle i)
  exact (identity _ _ _ (f i) (hd i) hu (fun k => inverse _ _ _ hu k _)).symm

end
end Sudoku.Frontier.Offset.Hermite
