import Sudoku.Offset.OffsetVec

/-! Componentwise comparison in the mixed-radix indexing of the tower.
The head of the list gives the least significant radix. -/
namespace Sudoku.Frontier.Offset.Tower

def ok : List ℕ → ℕ → ℕ → Bool
  | [], _, _ => true
  | h :: hs, q, j => decide (q % h ≤ j % h) && ok hs (q / h) (j / h)

end Sudoku.Frontier.Offset.Tower
