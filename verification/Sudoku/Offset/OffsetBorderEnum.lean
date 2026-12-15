import Sudoku.Offset.OffsetBorderAux
import Sudoku.Offset.OffsetBorderSubsets
import Sudoku.Offset.OffsetBorderOrder
import Sudoku.Offset.OffsetBorderColorsRank

/-! Number all admissible terms by their registration order in the scan. -/
namespace Sudoku.Frontier.Offset.Border
open SimplexColorPair
open scoped Classical
noncomputable section
variable {A D : Type} [Fintype A] [DecidableEq A] [Fintype D] [DecidableEq D]
  (ea : Rank.Enum A) (ed : Rank.Enum D) (d : D → ℕ) (H : ℕ)


def colors (t : Allowed d H) : Rank.Enum (Pair (A ⊕ ↥t.val)) :=
  BorderColors.enum (aux ea ed t.val)

def build : List (Term A d H) :=
  bindEnum (R := fun t : Allowed d H => Pair (A ⊕ ↥t.val)) (allSets ed d H) (colors ea ed d H)

def order : Rank.Enum (Term A d H) :=
  byList (build ea ed d H)
    (bindEnum_nodup _ _ (sets_nodup ed d H))
    (bindEnum_complete _ _ (sets_complete ed d H))

theorem order_eq : List.ofFn (order ea ed d H) = build ea ed d H :=
  map_byList _ _ _

end
end Sudoku.Frontier.Offset.Border
