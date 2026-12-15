import Sudoku.Offset.SimplexOffsetBits
import Sudoku.Offset.SimplexOffsetPacking

/-! Bound the number of offset packets, including rounding of the token cap. -/
namespace Sudoku.Frontier.SimplexOffsetCapacity

open SimplexOffsetPacking SimplexOffsetBits

variable {u d B K : ℕ}

theorem packet_bound (size : 2^u ≤ B) :
    Fintype.card (Packet (Word u) K ((d^2+2)*(B/2^u+1))) ≤
      4*(d^2+2)*Fintype.card (Fin K × Fin B) := by
  have bound : 2^u * (B/2^u+1) ≤ 2 * B := by
    rw [Nat.mul_add, Nat.mul_one]
    have := Nat.mul_div_le B (2^u)
    omega
  rw [card_packet, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  rw [show Fintype.card (Word u) = 2^u by simp [Word]]
  calc
    _ = 2 * K * (d^2+2) * (2^u * (B/2^u+1)) := by ring
    _ ≤ 2 * K * (d^2+2) * (2 * B) := Nat.mul_le_mul_left _ bound
    _ = _ := by ring

end Sudoku.Frontier.SimplexOffsetCapacity
