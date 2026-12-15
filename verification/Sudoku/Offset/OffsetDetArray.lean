import Sudoku.Offset.OffsetScalarPull
import Sudoku.Offset.SimplexJetDet

/-! Each pivot reads an array and writes the complete smaller array.  In
particular, looking up an old entry never reruns the preceding pivots. -/
namespace Sudoku.Frontier.Offset

variable {ι : Type} {B : ι → ℕ} {x : ι → Bits} {n : ι → ℕ} {K : ι → Type}

def matBits {L : Type} (e : L → Bits) {m : ℕ} (M : Matrix (Fin m) (Fin m) L) :=
  vec m (fun j => vec m (fun k => e (M j k)))

theorem matBits_eq {L : Type} (e : L → Bits) {m p : ℕ}
    {M : Matrix (Fin m) (Fin m) L} {N : Matrix (Fin p) (Fin p) L}
    (h : m = p) (g : HEq M N) : matBits e M = matBits e N := by
  subst p
  rw [eq_of_heq g]

theorem Small.matBits [∀ i, CommRing (K i)] (r : Scalar B x K)
    (M : ∀ i, Matrix (Fin (n i)) (Fin (n i)) (K i)) (hn : Small B n) :
    Small B (fun i => (Offset.matBits (r.rep i) (M i)).length) := by
  apply Small.vec _ hn
  let π := fun j : Σ i, Fin (n i) => j.1
  apply Small.vec _ (hn.reindex π)
  let J := Σ j : (Σ i, Fin (n i)), Fin (n j.1)
  exact r.size.reindex (fun j : J => (⟨j.1.1,M j.1.1 j.1.2 j.2⟩ : Σ i, K i))

theorem Fast.matGet {e : ∀ i, K i → Bits}
    {M : ∀ i, Matrix (Fin (n i)) (Fin (n i)) (K i)}
    (hm : Fast B x (fun i => Offset.matBits (e i) (M i)))
    {u v : ∀ i, Fin (n i)}
    (hu : Fast B x (fun i => unary (u i).val))
    (hv : Fast B x (fun i => unary (v i).val)) :
    Fast B x (fun i => e i (M i (u i) (v i))) := by
  unfold Offset.matBits at hm
  exact (hm.get (j := u) hu).get (j := v) hv

theorem Fast.matrix (M : ∀ i, Matrix (Fin (n i)) (Fin (n i)) (K i))
    (e : ∀ i, K i → Bits) (hn : Fast B x (fun i => unary (n i)))
    (h : ∀ {κ : Type} (f : κ → ι) {y : κ → Bits}
        (u v : ∀ j, Fin (n (f j))),
      Fast (B ∘ f) y (x ∘ f) →
      Fast (B ∘ f) y (fun j => unary (u j).val) →
      Fast (B ∘ f) y (fun j => unary (v j).val) →
      Fast (B ∘ f) y (fun j => e (f j) (M (f j) (u j) (v j)))) :
    Fast B x (fun i => Offset.matBits (e i) (M i)) := by
  unfold Offset.matBits
  apply Fast.vec _ hn
  let I := Σ i, Fin (n i)
  let π : I → ι := Sigma.fst
  let a := fun j : I => Offset.pair (x j.1) (unary j.2.val)
  have u : Small (B ∘ π) (fun j => (unary j.2.val).length) := by
    simp only [unary_length]
    exact (hn.small.reindex π).mono fun j => j.2.isLt.le
  have t : Fast (B ∘ π) a a := Fast.refl ((hn.1.reindex π).pair u)
  have hn' : Fast (B ∘ π) a (fun j => unary (n j.1)) := t.fst.trans (hn.reindex π)
  apply Fast.vec _ hn'
  let J := Σ j : I, Fin (n j.1)
  let ρ : J → I := Sigma.fst
  let b := fun j : J => Offset.pair (a j.1) (unary j.2.val)
  have v : Small (B ∘ π ∘ ρ) (fun j => (unary j.2.val).length) := by
    simp only [unary_length]
    exact (hn'.small.reindex ρ).mono fun j => j.2.isLt.le
  have s : Fast (B ∘ π ∘ ρ) b b := Fast.refl ((t.1.reindex ρ).pair v)
  exact h (π ∘ ρ) (fun j => j.1.2) (fun j => j.2) s.fst.fst s.fst.snd s.snd

end Sudoku.Frontier.Offset
