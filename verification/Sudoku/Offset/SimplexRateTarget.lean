import Sudoku.Offset.CSPRate

/-! The explicit exponent as a function of the Sudoku block side.
There are b⁴ cells and the logarithm uses the four exact-cover families. -/
namespace Sudoku.Frontier.SimplexRate

noncomputable def target (b : ℕ) : ℝ :=
  let L := SparseSchedule.logSize (4*b^4)
  let D := Real.log L
  (b:ℝ)^4 * Real.sqrt (D/L) * Real.log (2+D)

end Sudoku.Frontier.SimplexRate
