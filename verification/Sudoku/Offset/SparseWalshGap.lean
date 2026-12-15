import Sudoku.Offset.SparseWalshTail

/-! Bound the difference of the weight sums on two equally sized subsets
of a Boolean cube by applying the signed degree estimate in both directions. -/
namespace Sudoku.Frontier.SparseWalshGap
open Finset SparseWalshTail
noncomputable section

variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J]

def weight (d : I → ℕ) (a : I → Bool) : ℕ := ∑ i, if a i then d i else 0

def cap (d : I → ℕ) (m : ℕ) : ℝ :=
  m * Real.sqrt (2 * (∑ i, (d i : ℝ)^2) * Real.log ((Fintype.card (I → Bool) : ℝ) / m))

private theorem selected (w : I → ℝ) (p : J → (I → Bool)) (hp : Function.Injective p) :
    ∑ j, score w (p j) ≤ Fintype.card J *
      Real.sqrt (2 * (∑ i, w i ^ 2) *
        Real.log ((Fintype.card (I → Bool) : ℝ) / Fintype.card J)) := by
  classical
  have h := sparse (score w) (univ.image p) (∑ i, w i ^ 2)
    (sum_nonneg fun _ _ => sq_nonneg _) (cube w)
  rw [sum_image hp.injOn, card_image_of_injective _ hp, card_univ] at h
  exact h

theorem gap (d : I → ℕ) (p q : J → (I → Bool))
    (hp : Function.Injective p) (hq : Function.Injective q) :
    (↑(∑ j, weight d (p j)) : ℝ) - (↑(∑ j, weight d (q j)) : ℝ) ≤
      cap d (Fintype.card J) := by
  have hi : ∑ j, score (fun i => (d i : ℝ)) (p j) ≤ cap d (Fintype.card J) :=
    selected _ p hp
  have lo : ∑ j, score (fun i => -(d i : ℝ)) (q j) ≤ cap d (Fintype.card J) := by
    simpa only [neg_sq, cap] using selected (fun i => -(d i : ℝ)) q hq
  have e : (∑ j, score (fun i => (d i : ℝ)) (p j)) +
      (∑ j, score (fun i => -(d i : ℝ)) (q j)) =
      2 * ((↑(∑ j, weight d (p j)) : ℝ) - (↑(∑ j, weight d (q j)) : ℝ)) := by
    simp only [score, weight, Nat.cast_sum, ← sum_add_distrib, ← sum_sub_distrib, mul_sum]
    refine sum_congr rfl fun j _ => sum_congr rfl fun i _ => ?_
    cases p j i <;> cases q j i <;> simp <;> ring
  linarith

end
end Sudoku.Frontier.SparseWalshGap
