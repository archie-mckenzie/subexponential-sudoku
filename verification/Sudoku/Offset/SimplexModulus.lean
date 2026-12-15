import Sudoku.Basic

/-! A modulus large enough for exact completion counts and coprime to
the factorial used for interpolation. -/

namespace Sudoku.Frontier.SimplexModulus

def modulus (u b : ℕ) : ℕ := Nat.factorial u * (b ^ 2 + 1) ^ (b ^ 4) + 1

theorem unit (u b : ℕ) : IsUnit ((Nat.factorial u : ℕ) : ZMod (modulus u b)) := by
  rw [ZMod.isUnit_iff_coprime, modulus, Nat.add_comm _ 1, Nat.coprime_add_mul_left_right]
  exact Nat.coprime_one_right _

theorem large (u b : ℕ) : Fintype.card (Completion b) < modulus u b := by
  change Fintype.card (Cell b → Coord b) < _
  rw [Fintype.card_fun, card_cell, card_coord, modulus]
  exact Nat.lt_succ_of_le ((Nat.pow_le_pow_left (Nat.le_succ _) _).trans
    (Nat.le_mul_of_pos_left _ (Nat.factorial_pos _)))

theorem bits (u b : ℕ) :
    modulus u b < 2 ^ ((u + 1) ^ 2 + (b ^ 2 + 1) * (b ^ 4 + 1) + 2) := by
  have hf : Nat.factorial u ≤ 2 ^ ((u + 1) ^ 2) := by
    calc
      Nat.factorial u ≤ u ^ u := Nat.factorial_le_pow _
      _ ≤ (2 ^ u) ^ u := Nat.pow_le_pow_left Nat.lt_two_pow_self.le _
      _ ≤ _ := by
        rw [← pow_mul]
        exact Nat.pow_le_pow_right (by decide) (by nlinarith)
  have hg : (b ^ 2 + 1) ^ (b ^ 4) ≤ 2 ^ ((b ^ 2 + 1) * (b ^ 4 + 1)) := by
    rw [pow_mul]
    exact (Nat.pow_le_pow_left Nat.lt_two_pow_self.le _).trans
      (Nat.pow_le_pow_right (by positivity) (Nat.le_succ _))
  have h := Nat.mul_le_mul hf hg
  rw [← pow_add] at h
  have hp : 0 < 2 ^ ((u + 1) ^ 2 + (b ^ 2 + 1) * (b ^ 4 + 1)) := by positivity
  rw [modulus, pow_add (2 : ℕ) _ 2, show (2 : ℕ) ^ 2 = 4 by decide]
  omega

theorem exact_count (u b : ℕ) (S : Finset (Completion b)) :
    ((S.card : ℕ) : ZMod (modulus u b)).val = S.card :=
  ZMod.val_natCast_of_lt (S.card_le_univ.trans_lt (large u b))

end Sudoku.Frontier.SimplexModulus
