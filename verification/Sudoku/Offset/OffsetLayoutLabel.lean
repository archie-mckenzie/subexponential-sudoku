import Sudoku.Offset.SimplexOffsetDegrees
import Sudoku.Offset.SimplexOffsetBits

namespace Sudoku.Frontier.Offset.Layout

theorem label_iff {b u : ℕ} (a : Fin b) (j : Fin (2^u)) :
    SimplexOffsetDegrees.label (SimplexOffsetBits.Word u) a = Kernel.wordEquiv u j ↔
    a.val % 2^u = j.val := by
  rw [SimplexOffsetDegrees.label_iff, word_number, Equiv.symm_apply_apply]
  simp [SimplexOffsetBits.Word]

end Sudoku.Frontier.Offset.Layout
