import Sudoku.Offset.SimplexColorPair
import Sudoku.Offset.SimplexRateDefs
import Sudoku.Offset.SimplexRateChoices

/-! The cost of retaining auxiliary rows and columns on a recursive path.
A surviving row and its paired column each use one unit of the exponent.
Summing their weights over assignments accounts at once for the choices
made here and their later exit depths. -/
namespace Sudoku.Frontier.SimplexBorderCost
open Finset SimplexColorPair SimplexBlockSplit SimplexRate

variable (A : Type*) [Fintype A] [DecidableEq A]

theorem color (s : ℕ) (b : Bool) :
    (∑ r : A → Bool, (s+1)^Fintype.card (Fiber r b)) ≤ (s+2)^Fintype.card A := by
  let pos (r : A → Bool) := univ.filter (fun a => r a = b)
  have inj : Function.Injective pos := by
    intro r t h
    funext a
    have he : r a = b ↔ t a = b := by simpa [pos] using Finset.ext_iff.mp h a
    cases b <;> simpa using he
  calc
    _ ≤ ∑ t : Finset A, (s+1)^t.card := by
      refine sum_le_sum_of_injOn pos inj.injOn (subset_univ _) ?_ (fun _ _ _ => Nat.zero_le _)
      intro r _
      rw [Fintype.card_subtype]
    _ = _ := by
      rw [show s+2 = 1+(s+1) by omega]
      simpa using
        (prod_one_add (f := fun _ : A => s+1) univ).symm

theorem pair (s : ℕ) (b : Bool) :
    (∑ p : Pair A, (s+1)^(2 * Fintype.card (Fiber p.1.1 b))) ≤
      (s+2)^(2 * Fintype.card A) := by
  calc
    _ ≤ ∑ p : (A → Bool) × (A → Bool),
         (s+1)^Fintype.card (Fiber p.1 b) * (s+1)^Fintype.card (Fiber p.2 b) := by
      refine sum_le_sum_of_injOn Subtype.val Subtype.val_injective.injOn
        (subset_univ _) ?_ (fun _ _ _ => Nat.zero_le _)
      intro p _
      rw [two_mul, pow_add, p.2 b]
    _ = (∑ r : A → Bool, (s+1)^Fintype.card (Fiber r b))^2 := by
      rw [Fintype.sum_prod_type,sq,sum_mul]
      simp_rw [mul_sum]
    _ ≤ _ := by
      rw [mul_comm 2, pow_mul]
      exact Nat.pow_le_pow_left (color A s b) _


variable {D : Type*} [Fintype D] [DecidableEq D]

theorem single (H k E L : ℕ) (hk : 0 < k) (cost : D → ℕ)
    (hpos : ∀ d, 0 < cost d)
    (he : (univ.filter fun d => cost d < k).card ≤ E)
    (hl : (univ.filter fun d => k ≤ cost d).card ≤ L)
    (s : ℕ) (b : Bool) :
    (∑ T ∈ univ.filter (fun T : Finset D => (∑ d ∈ T, cost d) < H),
       ∑ p : Pair (A ⊕ ↥T), (s+1)^(2 * Fintype.card (Fiber p.1.1 b))) ≤
      (SimplexRate.count E H * SimplexRate.count L (H/k)) *
        (s+2)^(2 * (Fintype.card A + H)) := by
  let Z := univ.filter (fun T : Finset D => (∑ d ∈ T, cost d) < H)
  have hc : Z.card ≤ SimplexRate.count E H * SimplexRate.count L (H/k) := by
    have h := SimplexRateChoices.general H k E L hk cost hpos he hl
    rw [Fintype.card_subtype] at h
    exact h
  calc
    _ ≤ ∑ _T ∈ Z, (s+2)^(2 * (Fintype.card A + H)) := by
        refine sum_le_sum fun T ht => (pair _ s b).trans ?_
        have small : T.card ≤ H := by
          calc
            _ = ∑ _i ∈ T, 1 := by simp
            _ ≤ ∑ i ∈ T, cost i := sum_le_sum fun i _ => hpos i
            _ ≤ H := (mem_filter.mp ht).2.le
        rw [Fintype.card_sum,Fintype.card_coe]
        exact Nat.pow_le_pow_right (by omega) (by omega)
    _ ≤ _ := by
        rw [sum_const,smul_eq_mul]
        exact Nat.mul_le_mul_right _ hc


theorem both (B : Type*) [Fintype B] [DecidableEq B]
    (H k E L : ℕ) (hk : 0 < k) (cost : D → ℕ)
    (hpos : ∀ d, 0 < cost d)
    (he : (univ.filter fun d => cost d < k).card ≤ E)
    (hl : (univ.filter fun d => k ≤ cost d).card ≤ L)
    (s : ℕ) (b : Bool) :
    (∑ T ∈ univ.filter (fun T : Finset D => (∑ d ∈ T, cost d) < H),
       ∑ p : Pair (A ⊕ ↥T),
       ∑ W ∈ univ.filter (fun W : Finset D => (∑ d ∈ W, cost d) < H),
       ∑ q : Pair (B ⊕ ↥W), (s+1)^(2 * (Fintype.card (Fiber p.1.1 b) +
           Fintype.card (Fiber q.1.1 b)))) ≤
      (SimplexRate.count E H * SimplexRate.count L (H/k))^2 *
        (s+2)^(2 * (Fintype.card A + Fintype.card B) + 4*H) := by
  let Z := univ.filter (fun T : Finset D => (∑ d ∈ T, cost d) < H)
  calc
    _ = (∑ T ∈ Z, ∑ p : Pair (A ⊕ ↥T), (s+1)^(2 * Fintype.card (Fiber p.1.1 b))) *
          (∑ W ∈ Z, ∑ q : Pair (B ⊕ ↥W), (s+1)^(2 * Fintype.card (Fiber q.1.1 b))) := by
      conv_rhs =>
        simp only [sum_mul]
        simp only [mul_sum]
      simp only [Z,Nat.mul_add,pow_add]
    _ ≤ _ := by
      refine (Nat.mul_le_mul (single A H k E L hk cost hpos he hl s b)
        (single B H k E L hk cost hpos he hl s b)).trans ?_
      rw [mul_mul_mul_comm, ← sq, ← pow_add,
        show 2 * (Fintype.card A + H) + 2 * (Fintype.card B + H) =
          2 * (Fintype.card A + Fintype.card B) + 4 * H by omega]

end Sudoku.Frontier.SimplexBorderCost
