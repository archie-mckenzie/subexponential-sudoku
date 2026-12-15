import Sudoku.Offset.SparseWalshGap

/-! Bound the difference of the weight sums on two equally sized subsets
of a collection of Boolean cubes by applying the signed degree estimate in both directions. -/
namespace Sudoku.Frontier.SparseWalshPacketGap
open Finset SparseWalshTail SparseWalshGap
noncomputable section

variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J]

def packetCap (P : Type) [Fintype P] (d : I → ℕ) (m : ℕ) : ℝ :=
  m * Real.sqrt (2 * (∑ i, (d i : ℝ)^2) * Real.log ((Fintype.card (P × (I → Bool)) : ℝ) / m))

variable {P : Type} [Fintype P]

private theorem selected (w : I → ℝ) (p : J → P × (I → Bool)) (hp : Function.Injective p) :
    ∑ j, score w (p j).2 ≤ Fintype.card J *
      Real.sqrt (2 * (∑ i, w i ^ 2) *
        Real.log ((Fintype.card (P × (I → Bool)) : ℝ) / Fintype.card J)) := by
  classical
  have h := packets w (univ.image p)
  rw [sum_image hp.injOn, card_image_of_injective _ hp, card_univ] at h
  exact h

theorem packetGap (d : I → ℕ) (p q : J → P × (I → Bool))
    (hp : Function.Injective p) (hq : Function.Injective q) :
    (↑(∑ j, weight d (p j).2) : ℝ) - (↑(∑ j, weight d (q j).2) : ℝ) ≤
      packetCap P d (Fintype.card J) := by
  have hi : ∑ j, score (fun i => (d i : ℝ)) (p j).2 ≤ packetCap P d (Fintype.card J) :=
    selected _ p hp
  have lo : ∑ j, score (fun i => -(d i : ℝ)) (q j).2 ≤ packetCap P d (Fintype.card J) := by
    simpa only [neg_sq, packetCap] using selected (fun i => -(d i : ℝ)) q hq
  have e : (∑ j, score (fun i => (d i : ℝ)) (p j).2) +
      (∑ j, score (fun i => -(d i : ℝ)) (q j).2) =
      2 * ((↑(∑ j, weight d (p j).2) : ℝ) - (↑(∑ j, weight d (q j).2) : ℝ)) := by
    simp only [score, weight, Nat.cast_sum, ← sum_add_distrib, ← sum_sub_distrib, mul_sum]
    refine sum_congr rfl fun j _ => sum_congr rfl fun i _ => ?_
    cases (p j).2 i <;> cases (q j).2 i <;> simp <;> ring
  linarith

end
end Sudoku.Frontier.SparseWalshPacketGap
