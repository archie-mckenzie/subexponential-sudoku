import Sudoku.Offset.OffsetFast
import Sudoku.Offset.OffsetFinalTest

/-! Index the individual tests by admissible side lengths and sparse
candidate words, in forward arithmetic order. The side length indexes the
specification. Only the candidate word is supplied to the test program. -/
namespace Sudoku.Frontier.OffsetBackend

abbrev Record (good : ℕ → Prop) :=
  { bw : ℕ × Offset.Bits // good bw.1 ∧ bw.2.length = bw.1^6 ∧
    (FinMaskSelection.decode (bw.1^6) bw.2).card < OffsetFinal.capacity bw.1 }

end Sudoku.Frontier.OffsetBackend
