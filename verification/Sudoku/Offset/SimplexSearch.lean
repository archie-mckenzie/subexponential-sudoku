import Sudoku.Offset.SimplexSmall
import Sudoku.Offset.SimplexResidueRange
import Sudoku.Offset.SimplexResidueRunner
import Sudoku.Offset.SimplexRateLeaf

/-! The bit allowance for a single modular test. -/
namespace Sudoku.Frontier.SimplexSearch
open SimplexSize SimplexRate

def queryBits (b : ℕ) :=
  bits 64 (kOf b) (M 64 (kOf b) b) (baseBits (kOf b) b)

end Sudoku.Frontier.SimplexSearch
