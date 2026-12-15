import Sudoku.Offset.OffsetModuliResponse
import Sudoku.Offset.OffsetPreLoad
import Sudoku.Offset.OffsetTest

/-! A mask with no catalogue can be rejected directly. For the other
masks, read the two marker positions of the modular joins and test the
resulting residues. Only a unary trial index is added to each input. -/
namespace Sudoku.Frontier.OffsetModuli
open Finset OffsetPre SimplexSize Offset
open NativeSudokuDecision (answer)
open SimplexSearch (ready)
open SimplexResidueRootRun (padded_card)
open scoped Classical
noncomputable section

abbrev Gate (good : ℕ → Prop) (T : ℕ → ℕ) :=
  Fast (fun r : Sparse good => T r.val.1) (fun r => r.val.2)
    (fun r => [decide (Nonempty (CatalogAt r))])

variable {good : ℕ → Prop} {T : ℕ → ℕ}

theorem side_fast (gate : Gate good T) :
    Fast (fun y : Live good => T (side y)) word (fun y => unary (side y)) := by
  have h : Fast (fun y : Live good => T (side y)) word word :=
    (Fast.refl gate.1).reindex Subtype.val
  exact (h.size.nthRoot 6 (by decide)).congr fun y => by
    rw [word,y.val.property.2.1, Nat.nthRoot_pow (by decide : (6:ℕ) ≠ 0)]

theorem input_fast (gate : Gate good T) :
    Fast (fun q : Query good => T (side q.1)) input input :=
  indexed_input (((side_fast gate).pow 6).add (Fast.const (side_fast gate).1 (unary 1)))

end
end Sudoku.Frontier.OffsetModuli
