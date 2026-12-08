import Sudoku.UnaryScopeMaskProgram
import Sudoku.FourScopeMaskSudoku

/-! The complete unary-offset mask subprogram at Sudoku's four arithmetic
requirement indices. The caller supplies these unary arithmetic results. -/

namespace Sudoku.UnaryScopeMaskProgram

open OAI.Algorithms.SubexponentialSAT
open BitProgram StructuredCalls

/-- The output of the arithmetic-index stage, before pulse preparation. -/
def sudokuInput {b : ℕ} (r : Regs) (e : Candidate b) : Data :=
  data r (unary (4 * b ^ 4))
    (unary (InputIndices.requirementEquiv b (.cell e.1)).val)
    (unary (InputIndices.requirementEquiv b (.rowSymbol e.1.1 e.2)).val)
    (unary (InputIndices.requirementEquiv b (.colSymbol e.1.2 e.2)).val)
    (unary (InputIndices.requirementEquiv b (.blockSymbol (blockOf e.1) e.2)).val)
    [] [] [] [] []

/-- Both pulse preparation and mask generation are included in this trace. -/
theorem sudoku_eval {b : ℕ} (r : Regs) (e : Candidate b) :
    ∃ t ≤ 100 * (4 * b ^ 4 + 1), ∃ rf : Regs,
      Eval command t (sudokuInput r e)
        (data rf (InputIndices.mask e) [] [] [] [] [] [] [] [] []) := by
  obtain ⟨t, ht, rf, he⟩ := command_eval r (4 * b ^ 4)
    (InputIndices.requirementEquiv b (.cell e.1)).val
    (InputIndices.requirementEquiv b (.rowSymbol e.1.1 e.2)).val
    (InputIndices.requirementEquiv b (.colSymbol e.1.2 e.2)).val
    (InputIndices.requirementEquiv b (.blockSymbol (blockOf e.1) e.2)).val
    (InputIndices.requirementEquiv b (.cell e.1)).isLt
    (InputIndices.requirementEquiv b (.rowSymbol e.1.1 e.2)).isLt
    (InputIndices.requirementEquiv b (.colSymbol e.1.2 e.2)).isLt
    (InputIndices.requirementEquiv b (.blockSymbol (blockOf e.1) e.2)).isLt
  refine ⟨t, ht, rf, ?_⟩
  simpa only [sudokuInput, mask, FourScopeMaskProgram.sudoku_mask_eq] using he

/-- The compiler coefficient is that of one fixed ten-stack program. -/
theorem sudoku_primitive {b : ℕ} (r : Regs) (e : Candidate b) :
    ∃ rf : Regs, Computation.RunsIn (primitive program).step
      (primitiveOverhead program * (100 * (4 * b ^ 4 + 1) + 1))
      (primitiveCfg program ((sudokuInput r e).withPC (some program.entry)))
      (primitiveCfg program
        ((data rf (InputIndices.mask e) [] [] [] [] [] [] [] [] []).withPC none)) := by
  obtain ⟨t, ht, rf, he⟩ := sudoku_eval r e
  have hh := primitive_trace program (compiled_halt_trace he (0 : Fin 10) 0)
  exact ⟨rf, hh.mono (Nat.mul_le_mul_left _ (Nat.add_le_add_right ht 1))⟩

end Sudoku.UnaryScopeMaskProgram
