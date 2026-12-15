import Sudoku.Offset.SimplexTaperPacketMerge

/-! Indexing the low-order and high-order corrections by disjoint sets. -/
namespace Sudoku.Frontier.SimplexCall
open SimplexTaperPacket
noncomputable section

abbrev Directions (P F : Type) (u h S J : ℕ) :=
  EarlyDir P F u h S J ⊕ (F × Slot u h S J)

variable {P F : Type} {u h S J : ℕ}

def cost (R : ℕ) : Directions P F u h S J → ℕ :=
  Sum.elim (fun _ => 1) (fun _ => R)

theorem cost_pos {R : ℕ} (hr : 0 < R) (j : Directions P F u h S J) : 0 < cost R j := by
  cases j
  · exact Nat.zero_lt_one
  · exact hr

end
end Sudoku.Frontier.SimplexCall
