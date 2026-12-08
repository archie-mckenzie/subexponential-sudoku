import Sudoku.SudokuInputPipelineProgram
import Sudoku.UnaryScopeMaskCall

/-!
The pipeline's ten-stack mask call executes the native pulse preparation and
mask scan. It consumes the prepared width and four requirement offsets,
restores the nine other assigned stacks, and preserves the entire caller
store outside its assigned ports. The lifted return instruction is counted.
-/

namespace Sudoku.SudokuInputPipelineProgram

open OAI.Algorithms.SubexponentialSAT
open BitProgram StructuredCalls

/-- Prepared unary width and requirement indices in the pipeline workspace. -/
def preparedMaskStacks {b : ℕ} (e : Candidate b) (base : Fin 40 → List Bool) :
    Fin 40 → List Bool :=
  Function.update
    (Function.update
      (Function.update
        (Function.update
          (Function.update base 16 (UnaryScopeMaskProgram.unary (4 * b ^ 4)))
          17 (UnaryScopeMaskProgram.unary
            (InputIndices.requirementEquiv b (.cell e.1)).val))
        18 (UnaryScopeMaskProgram.unary
          (InputIndices.requirementEquiv b (.rowSymbol e.1.1 e.2)).val))
      19 (UnaryScopeMaskProgram.unary
        (InputIndices.requirementEquiv b (.colSymbol e.1.2 e.2)).val))
    20 (UnaryScopeMaskProgram.unary
      (InputIndices.requirementEquiv b (.blockSymbol (blockOf e.1) e.2)).val)

private theorem nativeMask_reg_injective : Function.Injective reg6 := by
  intro i j h
  exact Fin.ext (congrArg (fun i : Fin 8 => i.val) h)

private theorem nativeMask_stack_injective : Function.Injective maskPorts := by
  intro i j h
  apply Fin.ext
  have hv := congrArg Fin.val h
  simp only [maskPorts] at hv
  omega

/-- Execute the fixed mask subroutine from actual prepared arithmetic words.
The result updates only stack 16 of the original caller store. -/
theorem nativeMask_eval {b : ℕ} (e : Candidate b) (base a : Data)
    (ha : a.stacks = preparedMaskStacks e base.stacks)
    (hfree : ∀ j : Fin 40, 17 ≤ j.val → j.val ≤ 25 → base.stacks j = []) :
    ∃ t out,
      Eval (.call (ProgramLinking.liftProgram
        (compiled UnaryScopeMaskProgram.command (0 : Fin 10) 0) reg6 maskPorts)) t a out ∧
      out.stacks = Function.update base.stacks 16 (InputIndices.mask e) ∧
      t ≤ 100 * (4 * b ^ 4 + 1) + 1 := by
  have h17 := hfree 17 (by decide) (by decide)
  have h18 := hfree 18 (by decide) (by decide)
  have h19 := hfree 19 (by decide) (by decide)
  have h20 := hfree 20 (by decide) (by decide)
  have h21 := hfree 21 (by decide) (by decide)
  have h22 := hfree 22 (by decide) (by decide)
  have h23 := hfree 23 (by decide) (by decide)
  have h24 := hfree 24 (by decide) (by decide)
  have h25 := hfree 25 (by decide) (by decide)
  have hinput : ∀ i : Fin 10, a.stacks (maskPorts i) =
      (UnaryScopeMaskProgram.sudokuInput (a.regs ∘ reg6) e).stacks i := by
    intro i
    rw [ha]
    fin_cases i <;>
      simp [UnaryScopeMaskProgram.sudokuInput, UnaryScopeMaskProgram.data,
        preparedMaskStacks, maskPorts, h21, h22, h23, h24, h25]
  obtain ⟨t, ht, out, he, hs⟩ := UnaryScopeMaskCall.eval reg6 maskPorts
    nativeMask_reg_injective nativeMask_stack_injective a e hinput
  refine ⟨t, out, he, ?_, ht⟩
  rw [hs, ha]
  funext j
  fin_cases j <;> simp [UnaryScopeMaskCall.resultStacks, maskPorts, preparedMaskStacks,
    h17, h18, h19, h20, h21, h22, h23, h24, h25]

end Sudoku.SudokuInputPipelineProgram
