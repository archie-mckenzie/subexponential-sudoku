import Sudoku.Offset.SimplexCallMotion
import Sudoku.Offset.SimplexCallDegree
import Sudoku.Offset.SimplexCallWing
import Sudoku.Offset.SimplexCallDirections
import Sudoku.Offset.SimplexBorderRun
import Sudoku.Offset.SimplexSizeLevel

/-! Value and traversal work of the recursive contraction. The two
projections of a sum use identical ranges. The budget includes a
separate local allowance for each term as well as the children. -/
namespace Sudoku.Frontier.SimplexCall
open Finset SimplexTaperPacket SimplexRate SimplexSize
open scoped Classical
noncomputable section

structure Paid {K : Type} (answer : K) (limit : ℕ) where
  value : K
  work : ℕ
  exact_value : value = answer
  bounded : work ≤ limit

namespace Paid
variable {K : Type} {n m : ℕ} {x y : K}

def cast (p : Paid x n) (e : x = y) (h : n ≤ m) : Paid y m :=
  ⟨p.value,p.work,p.exact_value.trans e,p.bounded.trans h⟩

def pair [CommRing K] (b : ℕ) (a : K) (p : Paid x n) (q : Paid y m) :
    Paid (a*x*y) (2^b + n + m) :=
  ⟨a*p.value*q.value,2^b+p.work+q.work, by rw [p.exact_value,q.exact_value],
    Nat.add_le_add (Nat.add_le_add_left p.bounded _) q.bounded⟩

def collect [AddCommMonoid K] {ι : Type} (s : Finset ι)
    {f : ι → K} {b : ι → ℕ} (p : ∀ i, Paid (f i) (b i)) :
    Paid (∑ i ∈ s, f i) (∑ i ∈ s, b i) :=
  ⟨∑ i ∈ s, (p i).value, ∑ i ∈ s, (p i).work,
    sum_congr rfl (fun i _ => (p i).exact_value), sum_le_sum fun i _ => (p i).bounded⟩

def recover [CommRing K] [Algebra ℚ K] {v H : ℕ} {f : Fin v → SimplexJets.Jet K H}
    (b : ℕ) (p : ∀ i, Paid (f i) n) :
    Paid (SimplexJets.reconstruct point H f) (2^b + v*(2^b+n)) where
  value := SimplexJets.reconstruct point H (fun i => (p i).value)
  work := 2^b + ∑ i, (2^b+(p i).work)
  exact_value := by simp only [Paid.exact_value]
  bounded := by
    have h := sum_le_sum (s := univ) (fun i _ => Nat.add_le_add_left (p i).bounded (2^b))
    simpa only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul] using Nat.add_le_add_left h (2^b)

end Paid

/-- A global bound for the finite leaf enumerations, after restricting
the active choices to the remaining sites. -/
structure Schedule (W : Pool) (P F : Type) [Fintype P] [Fintype F]
    (c k n b₀ : ℕ) : Prop extends Large c k where
  total : n = Fintype.card (F × Slot (u k) (h k) (S c k) (J k))
  pos : 0 < n
  pack : Fintype.card P ≤ Fintype.card F * 2^(c*k)
  leaf : ∀ s : Finset W.X, s.card ≤ 2^(u k-depth k) →
    (live W s).card *
      (80*(n + depth k * (4*n*2^(c*k)) + depth k * (4*n*2^(c*k)) + Fintype.card W.X + 1)^5)
      ≤ 2^b₀

def early (c k n s : ℕ) := order c k n s * k^c
def late (k n s : ℕ) := 4*m k n s

abbrev charge (c k n b₀ s : ℕ) (A B : Type) [Fintype A] [Fintype B] :=
  allowance c k n b₀ (early c k n) (late k n) s (2*(Fintype.card A+Fintype.card B))

def room (c k n s : ℕ) (A : Type) [Fintype A] :=
  Fintype.card A ≤ (depth k - s)*(4*n*2^(c*k))

/-- Uniform in the coefficient ring and the finite inherited indices.
Consequently it can be called on the Taylor ring at the next node. -/
def Runner (W : Pool) (P F : Type) (c k n b₀ s : ℕ) :=
  ∀ {K I A B : Type} [CommRing K] [Algebra ℚ K]
    [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    {v : ℕ} (_hv : v = u k - depth k + s)
    (route : Route W I P F v (h k) (S c k) (J k)) (d : Data K P F v (h k))
    (_hg : ∀ j, Fintype.card {i // d.g i = j} ≤ r k)
    (t : ∀ x, W.OptionAt x → K)
    (M : Pick W → Matrix (I ⊕ A) (I ⊕ A) K)
    (N : Pick W → Matrix (I ⊕ B) (I ⊕ B) K),
    room c k n s A → room c k n s B → Fits route d k M → Fits route d k N →
      Paid (join route.active t M N) (charge c k n b₀ s A B)

variable {K P F : Type} {v h r : ℕ}

theorem group_short (g : Fin (v+1) → Fin h)
    (hg : ∀ j, Fintype.card {i // g i = j} ≤ r) (i : Fin (v+1)) (j : Fin h) :
    Fintype.card {k // g (i.succAbove k) = j} ≤ r := by
  let f : {k // g (i.succAbove k) = j} → {k // g k = j} := fun x => ⟨_, x.2⟩
  refine (Fintype.card_le_of_injective f ?_).trans (hg _)
  exact fun a b e => Subtype.ext (Fin.succAbove_right_injective (show i.succAbove a.val = i.succAbove b.val from congrArg Subtype.val e))

end
end Sudoku.Frontier.SimplexCall
