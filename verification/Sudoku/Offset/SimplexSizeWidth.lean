import Sudoku.Offset.SimplexSizeLevel
import Sudoku.Offset.SimplexSizeWork
import Sudoku.Offset.SimplexColorPair

/-! Width bounds also hold for borders that are too expensive to
survive the interpolation order. -/
namespace Sudoku.Frontier.SimplexSize.Level
open SimplexTaperPacket SimplexBlockSplit SimplexColorPair
open SimplexCall (Directions)
noncomputable section

variable {C k N s v : ℕ} {P F : Type} [Fintype P] [Fintype F]
variable (a : Level C k N s v P F)

private theorem strip_le (X : Type) [Fintype X] (j : ℕ) :
    Fintype.card (X × ↥(slotStrip v (h k) (S C k) (J k) j)) ≤
      Fintype.card (X × Slot v (h k) (S C k) (J k)) := by
  rw [Fintype.card_prod, Fintype.card_prod X, Fintype.card_coe]
  exact Nat.mul_le_mul_left _ (Finset.card_le_univ _)

include a

theorem columns_le :
    Fintype.card (F × Slot v (h k) (S C k) (J k)) ≤ N :=
  a.size.symm.le.trans (Nat.div_le_self _ _)

theorem rows_le :
    Fintype.card (P × Slot v (h k) (S C k) (J k)) ≤ N*2^(C*k) := by
  rw [Fintype.card_prod]
  refine (Nat.mul_le_mul_right _ a.pack).trans ?_
  rw [Nat.mul_right_comm, ← Fintype.card_prod]
  exact Nat.mul_le_mul_right _ a.columns_le

theorem dir_le :
    Fintype.card (Directions P F v (h k) (S C k) (J k)) ≤ width k C N := by
  have ht : Fintype.card (TopDir F v (h k) (S C k) (J k)) ≤ N :=
    (strip_le F 0).trans a.columns_le
  have hb : Fintype.card (BottomDir P v (h k) (S C k) (J k)) ≤ N*2^(C*k) :=
    (strip_le P (J k)).trans a.rows_le
  have hn : N ≤ N*2^(C*k) := Nat.le_mul_of_pos_right _ (by positivity)
  have hz := a.columns_le
  rw [Fintype.card_sum, Fintype.card_sum, width, Nat.mul_assoc]
  omega

theorem child_width {A : Type} [Fintype A]
    (ha : Fintype.card A ≤ (depth k-(s+1))*width k C N)
    (T : Finset (Directions P F v (h k) (S C k) (J k)))
    (p : Pair (A ⊕ ↥T)) (b : Bool) :
    Fintype.card (Fiber p.1.1 b) ≤ (depth k-s)*width k C N := by
  refine (Fintype.card_le_of_injective Subtype.val Subtype.val_injective).trans ?_
  rw [Fintype.card_sum,Fintype.card_coe,show depth k-s = depth k-(s+1)+1 by
    have := a.level; omega,add_mul,one_mul]
  exact Nat.add_le_add ha ((Finset.card_le_univ T).trans a.dir_le)

end
end Sudoku.Frontier.SimplexSize.Level
