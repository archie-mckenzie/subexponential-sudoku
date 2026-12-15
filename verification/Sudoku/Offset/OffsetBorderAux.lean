import Sudoku.Offset.OffsetRank
import Sudoku.Offset.OffsetBorderDefs

/-! Number old auxiliary directions first and new directions by their
positions in the ambient direction order. -/
namespace Sudoku.Frontier.Offset.Border
open Rank
noncomputable section

def aux {A D : Type} [Fintype A] [Fintype D] [DecidableEq D]
    (ea : Enum A) (ed : Enum D) (T : Finset D) : Enum (A ⊕ ↥T) :=
  Rank.sum ea (Rank.sub ed T)

end
end Sudoku.Frontier.Offset.Border
