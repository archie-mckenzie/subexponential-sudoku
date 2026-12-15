import Sudoku.Offset.SimplexRateRouting
import Sudoku.Offset.SimplexResidueMarkers

/-! The two coordinates read out of the truncated modular result fit
the precision used for each determinant call, including dummy cells. -/
namespace Sudoku.Frontier.SimplexResidueRootRun
open Finset SimplexSize SimplexRateRoot SimplexResidueMarkers ThirdDigitJoin Polynomial
open scoped Classical
noncomputable section

variable {C k b : ℕ}

abbrev first (C k b : ℕ) := M C k b * u k

abbrev second (C k b : ℕ) := 2 * (M C k b * (9 * (K C k)^2))

theorem padded_card (a : Large C k) (b : ℕ) :
    Fintype.card (Cell b ⊕ Pad C k b) = M C k b := by
  rw [Fintype.card_sum, card_cell, Fintype.card_fin]
  have := M_lower b a.volume_pos
  omega

/-- Read the count in a ring with two bounded marker coordinates. -/
theorem read_board (a : Large C k) (d : Layout C k b)
    (board : Board b) (R U E mask : Finset (Candidate b)) (prep : d.Prepared E)
    (f : ℤ[X][X])
    (e : (mapRingHom (mapRingHom (Int.castRingHom ℚ))) f =
      SimplexOffsetRecovery.total board R U E d.primary d.form mask) :
    read (reduce (u k) b (first C k b) (second C k b) f)
      (∑ i, d.primary i) (2 * ∑ i, d.secondary i) =
      (univ.filter (fun x => Joint board R U x ∧ candidateSet x ⊆ E ∩ mask)).card := by
  apply read_routing d (padded_card a b) f
  rw [e]
  exact d.count board R U E (prep.covers board R U) mask

open SimplexRate

abbrev queryBudget (C k b : ℕ) :=
  2^(baseBits k b) + 2^(bits C k (M C k b) (baseBits k b))

private theorem layout_bits (a : Large C k) (lo : 16*u k ≤ b.log2) :
    b^4 * M C k b ≤ 2^(baseBits k b) := by
  have room : b^4 ≤ M C k b := by have := M_lower b a.volume_pos; omega
  have bound := a.work lo (M_upper lo a.volume) room (Nat.zero_le _) (Nat.zero_le _) le_rfl
  rw [add_zero,add_zero] at bound
  calc
    _ ≤ (b^4 + M C k b + 1)^2 := by
      rw [sq]
      exact Nat.mul_le_mul (by omega) (by omega)
    _ ≤ (b^4 + M C k b + 1)^5 := Nat.pow_le_pow_right (by positivity) (by decide)
    _ ≤ 80*(b^4 + M C k b + 1)^5 := Nat.le_mul_of_pos_left _ (by decide)
    _ ≤ 2^(b^3) := bound
    _ ≤ _ := Nat.pow_le_pow_right (by decide)
      ((base_arith lo).trans (Nat.le_mul_of_pos_left _ (by decide)))

private theorem twice_base (a : Large C k) (b : ℕ) :
    2^(baseBits k b) + 2^(baseBits k b) ≤ 2^(bits C k (M C k b) (baseBits k b)) := by
  have hk : 2^k ≤ M C k b := (Nat.pow_le_pow_right (by decide : 0 < 2)
    (show k ≤ 8*k by omega)).trans (a.total_lower b)
  have h₁ : 0 < M C k b / 2^k := Nat.div_pos hk (by positivity)
  have h₂ : 0 < C := by have := a.const; omega
  rw [← mul_two, ← pow_succ]
  exact Nat.pow_le_pow_right (by decide)
    (Nat.add_le_add_left (by unfold H; exact Nat.succ_le_of_lt (by positivity)) _)

/-- The layout scan is paid once and can be absorbed by the allowance
for the first query, even if the entire instance is infeasible. -/
theorem combined (a : Large C k) (lo : 16*u k ≤ b.log2) {t w : ℕ}
    (ht : t ≤ b^4 * M C k b) (hw : w ≤ (1+b^6) * queryBudget C k b) :
    t + w ≤ (1+b^6) * (2*2^(bits C k (M C k b) (baseBits k b))) := by
  have hs : t ≤ (1+b^6) * 2^(baseBits k b) :=
    (ht.trans (layout_bits a lo)).trans (Nat.le_mul_of_pos_left _ (by positivity))
  refine (Nat.add_le_add hs hw).trans ?_
  rw [← mul_add, queryBudget, ← add_assoc, two_mul]
  exact Nat.mul_le_mul_left _ (Nat.add_le_add_right (twice_base a b) _)

end
end Sudoku.Frontier.SimplexResidueRootRun
