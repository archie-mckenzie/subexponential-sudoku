import Sudoku.Offset.SimplexRateSchedule
import Sudoku.Offset.SimplexOffsetBoardBridge
import Sudoku.Offset.SimplexSizePackets
import Sudoku.Offset.SimplexSizeDirections

/-! Dimensions of the determinant call for a sparse Sudoku board.  The
padding completes the rectangular array and the same layout works for
all deletion tests of the same sparse instance. -/
namespace Sudoku.Frontier.SimplexRateRoot
open Finset SimplexSize SimplexCall SimplexCallRoot SimplexRate
open SimplexTaperPacket (Slot Word)
open SimplexTaperShellPoly (Key)
open SimplexOffsetPacking (Packet)
open scoped Classical
noncomputable section

abbrev Executor :=
  ∀ {W : Pool} {P F : Type} [Fintype P] [Fintype F] [DecidableEq P] [DecidableEq F]
    {c k n b₀ : ℕ}, Schedule W P F c k n b₀ → Runner W P F c k n b₀ (depth k)

abbrev cap (b : ℕ) := (Nat.log 2 (4*b^4+16)+1)^8

abbrev Pad (C k b : ℕ) := Fin (M C k b - b^4)

abbrev Aux (C k : ℕ) := Key (h k) (S C k) (J k)

abbrev load (C k b : ℕ) := ((cap b)^2+2)*(B C k b/2^(u k)+1)

abbrev Layout (C k b : ℕ) :=
  SimplexOffset.Routing (Cell b ⊕ Pad C k b) (Aux C k) (u k) (K C k) (B C k b) (load C k b)

abbrev Pack (C k b : ℕ) := Packet (Word (u k)) (K C k) (load C k b)

abbrev Tag (C k b : ℕ) := Fin (K C k) × Fin (B C k b)

variable {C k b : ℕ}

theorem layout (a : Large C k) (lo : 16*u k ≤ b.log2) (E : Finset (Candidate b))
    (deg : ∀ r : Requirement b, (E.filter fun p => r ∈ candidateEdge p).card ≤ cap b) :
    ∃ x : Layout C k b, x.Prepared E := by
  have room := M_lower b a.volume_pos
  refine SimplexOffset.Routing.of_board (Pad C k b) (Aux C k) E deg
    (by unfold cap; positivity) (slot_card C k (u k)) (slot_fit lo a.volume) room ?_
  change b^4 + Fintype.card (Fin (M C k b - b^4)) = M C k b
  rw [Fintype.card_fin]
  omega

theorem dimensions (C k b : ℕ) :
    M C k b = Fintype.card (Tag C k b × Slot (u k) (h k) (S C k) (J k)) := by
  unfold Tag
  rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  exact (tag_card b C k).symm

theorem sched (a : Large C k) (lo : 16*u k ≤ b.log2) (hi : b.log2 < 64*u k)
    {board : Board b} {R U E mask : Finset (Candidate b)}
    (z : Catalog board R U E mask (u k)) :
    Schedule (pool z) (Pack C k b) (Tag C k b) C k (M C k b) (baseBits k b) :=
  schedule a lo hi z (dimensions C k b)
    (Nat.lt_of_le_of_lt (Nat.zero_le _) (M_lower b a.volume_pos))
    (a.packet lo hi (d := cap b) le_rfl) (M_upper lo a.volume)

theorem cost (a : Large C k) (lo : 16*u k ≤ b.log2) :
    charge C k (M C k b) (baseBits k b) (depth k) Empty Empty ≤
      2^(bits C k (M C k b) (baseBits k b)) := by
  simpa only [charge, Fintype.card_empty, Nat.add_zero, Nat.mul_zero] using
    at_root a lo (M_lower b a.volume_pos)

end
end Sudoku.Frontier.SimplexRateRoot
