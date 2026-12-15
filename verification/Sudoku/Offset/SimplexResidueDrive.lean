import Sudoku.Offset.SimplexCallPay
import Sudoku.Offset.SimplexResidueMotion

/-! At each level the base residue ring maps to the current ring of jets.
The same bound applies to all such maps and to all inherited indices. -/
namespace Sudoku.Frontier.SimplexResidue
open SimplexCall SimplexSize SimplexModulus SimplexJets Finset
open scoped Classical
noncomputable section

def At (K : Type) [CommRing K] (W : Pool) (P F : Type) (c k n b₀ s : ℕ) :=
  ∀ {I A B : Type}
    [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    {v : ℕ} (_hv : v = u k - depth k + s)
    (route : Route W I P F v (h k) (S c k) (J k)) (d : Data K P F v (h k))
    (_hg : ∀ j, Fintype.card {i // d.g i = j} ≤ r k)
    (t : ∀ x, W.OptionAt x → K)
    (M : Pick W → Matrix (I ⊕ A) (I ⊕ A) K)
    (N : Pick W → Matrix (I ⊕ B) (I ⊕ B) K),
    room c k n s A → room c k n s B → Fits route d k M → Fits route d k N →
      Paid (join route.active t M N) (charge c k n b₀ s A B)

abbrev Drive (b : ℕ) (W : Pool) (P F : Type) (c k n b₀ s : ℕ) :=
  ∀ {K : Type} [CommRing K], (ZMod (modulus (u k) b) →+* K) → At K W P F c k n b₀ s

abbrev Executor :=
  ∀ {W : Pool} {P F : Type} [Fintype P] [Fintype F] [DecidableEq P] [DecidableEq F]
    {c k n b₀ : ℕ}, (b : ℕ) → Schedule W P F c k n b₀ → Drive b W P F c k n b₀ (depth k)

def recover {K : Type} [CommRing K] {k b v H n : ℕ} (φ : ZMod (modulus (u k) b) →+* K)
    {f : Fin v → Jet K H} (b₀ : ℕ) (p : ∀ i, Paid (f i) n) :
    Paid (SimplexResidue.reconstruct φ H f) (2^b₀ + v*(2^b₀+n)) where
  value := SimplexResidue.reconstruct φ H (fun i => (p i).value)
  work := 2^b₀ + ∑ i, (2^b₀+(p i).work)
  exact_value := by simp only [Paid.exact_value]
  bounded := by
    have h := sum_le_sum (s := univ) (fun i _ => Nat.add_le_add_left (p i).bounded (2^b₀))
    simpa only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul] using Nat.add_le_add_left h (2^b₀)
end
end Sudoku.Frontier.SimplexResidue
