import Sudoku.Offset.OffsetPreBranch
import Sudoku.Offset.OffsetRecord

/-! After the bounded-degree split every mask represents an ordinary
decision query with at most the required number of suppliers per constraint. -/
namespace Sudoku.Frontier.OffsetPre

abbrev Sparse (good : ℕ → Prop) :=
  {bw : ℕ × Offset.Bits // good bw.1 ∧ bw.2.length = bw.1^6 ∧
    ∀ r : Requirement bw.1, ((start bw.1 bw.2).filter fun p =>
      r ∈ candidateEdge p).card ≤ SimplexSweep.limit bw.1}

end Sudoku.Frontier.OffsetPre
