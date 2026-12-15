import Sudoku.Offset.SimplexSizeDefs
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Data.Nat.Log

/-! Relating the dyadic scale to the board side and bounding the padding
for an exact rectangular layout. -/

namespace Sudoku.Frontier.SimplexSize
open Filter

variable {b C k : ℕ}

theorem log_bounds (hb : 16 ≤ b.log2) :
    16 * u (kOf b) ≤ b.log2 ∧ b.log2 < 64 * u (kOf b) := by
  let t := b.log2 / 16
  have ht : t ≠ 0 := by unfold t; omega
  have lo : u (kOf b) ≤ t := by
    apply (Nat.le_log2 ht).1
    change 2 * (t.log2 / 2) ≤ t.log2
    omega
  have hi : t < 2^(2 * kOf b + 2) := by
    by_contra! hn
    have he := (Nat.le_log2 ht).2 hn
    change 2 * (t.log2 / 2) + 2 ≤ t.log2 at he
    omega
  rw [pow_add, show (2:ℕ)^2 = 4 by rfl] at hi
  change t < u (kOf b) * 4 at hi
  unfold t at lo hi
  omega

theorem kOf_tendsto : Tendsto kOf atTop atTop := by
  refine tendsto_atTop_atTop.mpr fun n => ⟨2^(16 * 2^(2*n)), fun b hb => ?_⟩
  have bp : 0 < b := lt_of_lt_of_le (by positivity) hb
  have a := (Nat.le_log2 bp.ne').2 hb
  have ep : 0 < 2^(2*n) := by positivity
  have c : 2^(2*n) ≤ b.log2 / 16 := by omega
  have d := (Nat.le_log2 (by omega : b.log2 / 16 ≠ 0)).2 c
  unfold kOf
  omega

theorem side_lower (hb : 16 * u k ≤ b.log2) : 2^(16 * u k) ≤ b := by
  have bp : b ≠ 0 := by
    intro hz
    have up : 0 < u k := by unfold u; positivity
    rw [hz, Nat.log2_zero] at hb
    omega
  exact (Nat.le_log2 bp).1 hb

theorem slot_fit (hb : 16 * u k ≤ b.log2) (hv : V C k ≤ 2^(u k)) :
    2^(u k) * (K C k)^2 ≤ b := by
  calc
    _ ≤ 2^(u k) * (2^(u k) * 2^(u k))^2 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ hv) _)
    _ = 2^(5 * u k) := by
      rw [← pow_add, ← pow_mul, ← pow_add]
      congr 1
      omega
    _ ≤ 2^(16 * u k) := Nat.pow_le_pow_right (by decide) (by omega)
    _ ≤ b := side_lower hb

theorem pair_fit (hb : 16 * u k ≤ b.log2) (hv : V C k ≤ 2^(u k)) :
    (K C k)^2 ≤ b :=
  (Nat.le_mul_of_pos_left _ (by positivity : 0 < 2^(u k))).trans (slot_fit hb hv)

theorem K_ge (hv : 0 < V C k) : 2^(u k) ≤ K C k :=
  Nat.le_mul_of_pos_right _ hv

theorem K_pos (hv : 0 < V C k) : 0 < K C k :=
  lt_of_lt_of_le (by positivity) (K_ge hv)

theorem M_lower (b : ℕ) (hv : 0 < V C k) : 8 * b^4 < M C k b :=
  Nat.lt_mul_div_succ _ (pow_pos (K_pos hv) 2)

theorem M_upper (hb : 16 * u k ≤ b.log2) (hv : V C k ≤ 2^(u k)) :
    M C k b ≤ 9 * b^4 := by
  have bp : 0 < b := lt_of_lt_of_le (by positivity) (side_lower hb)
  have bs : (K C k)^2 ≤ b^4 :=
    (pair_fit hb hv).trans (by simpa using Nat.pow_le_pow_right bp (by decide : 1 ≤ 4))
  unfold M B
  rw [Nat.mul_add, Nat.mul_one]
  have := Nat.mul_div_le (8*b^4) ((K C k)^2)
  omega

theorem stripe_le (b : ℕ) (hv : 0 < V C k) :
    2^(u k) * B C k b ≤ M C k b :=
  Nat.mul_le_mul_right _ ((K_ge hv).trans
    (by simpa using Nat.pow_le_pow_right (K_pos hv) (by decide : 1 ≤ 2)))

end Sudoku.Frontier.SimplexSize
