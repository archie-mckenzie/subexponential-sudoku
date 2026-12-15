import Sudoku.Offset.OffsetNat
import Sudoku.Offset.OffsetPreSparse
import Sudoku.Offset.SimplexRateRouting

/-! One sparse leaf in the orientation produced by the native split.
The input bit vector already contains all clue and mask restrictions. -/
namespace Sudoku.Frontier.OffsetModuli
open Finset OffsetPre SimplexSize SimplexRateRoot
open DigitMask (blank)
noncomputable section

variable {good : ℕ → Prop}

abbrev CatalogAt (r : Sparse good) :=
  SimplexCallRoot.Catalog (blank r.val.1) ∅ ∅ (start r.val.1 r.val.2) univ (u (kOf r.val.1))

abbrev Live (good : ℕ → Prop) := { r : Sparse good // Nonempty (CatalogAt r) }

abbrev side (y : Live good) := y.val.val.1
abbrev word (y : Live good) := y.val.val.2
abbrev LayoutAt (y : Live good) := Layout 64 (kOf (side y)) (side y)
abbrev Query (good : ℕ → Prop) := Σ y : Live good, Fin ((side y)^6+1)
abbrev input (q : Query good) := Offset.pair (word q.1) (Offset.unary q.2.val)

end
end Sudoku.Frontier.OffsetModuli
