import Sudoku.Offset.ThirdDigitJoin

/-! Count placements that differ from both reference grids, one block at a time. -/
namespace Sudoku.Frontier.PackedExceptionJoin

open Finset
variable {b : ℕ}

def bad (f g h : Completion b) (z : Coord b) : Finset (Coord b) :=
  univ.filter fun o => h (blockCell z o) ≠ f (blockCell z o) ∧ h (blockCell z o) ≠ g (blockCell z o)

def cost (f g h : Completion b) := ∑ z, (bad f g h z).card

end Sudoku.Frontier.PackedExceptionJoin
