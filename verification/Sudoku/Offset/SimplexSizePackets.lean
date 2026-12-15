import Sudoku.Offset.SimplexOffsetCapacity
import Sudoku.Offset.SimplexSizeRatio

/-! Density of the actual offset packets for the sparse Sudoku leaf. -/
namespace Sudoku.Frontier.SimplexSize
open SimplexOffsetPacking SimplexOffsetBits
noncomputable section

variable {C k b d : ℕ}

theorem Large.bin_lower (a : Large C k) (hb : 16*u k ≤ b.log2) : 2^(u k) ≤ B C k b := by
  have hp : 0 < (K C k)^2 := pow_pos a.Kpos _
  have bp : 0 < b := lt_of_lt_of_le (by positivity) (side_lower hb)
  refine le_trans ((Nat.le_div_iff_mul_le hp).mpr ?_) (Nat.le_succ _)
  exact (slot_fit hb a.volume).trans ((show b ≤ b^4 by
    simpa using Nat.pow_le_pow_right bp (by decide : 1 ≤ 4)).trans
      (Nat.le_mul_of_pos_left _ (by decide)))

theorem Large.packet (a : Large C k) (hb : 16*u k ≤ b.log2) (hu : b.log2 < 64*u k)
    (hd : d ≤ (Nat.log 2 (4*b^4+16)+1)^8) :
    Fintype.card (Packet (Word (u k)) (K C k)
      ((d^2+2)*(B C k b/2^(u k)+1))) ≤
    Fintype.card (Fin (K C k) × Fin (B C k b)) * 2^(C*k) := by
  rw [Nat.mul_comm (Fintype.card _)]
  have hc : 6*8+4 ≤ C := (show 6*8+4 ≤ 64 by decide).trans a.const
  exact (SimplexOffsetCapacity.packet_bound (a.bin_lower hb)).trans
    (Nat.mul_le_mul_right _ (a.packet_ratio hu hc hd))

end
end Sudoku.Frontier.SimplexSize
