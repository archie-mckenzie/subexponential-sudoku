import Sudoku.FourScopeMaskProgram
import Sudoku.SudokuInputIndices

/-!
The prepared unary offsets in the fixed mask machine are the four explicit
Sudoku requirement indices. This connects mask emission to the executable
frontend. It does not assert that the machine has already enumerated the
candidate or computed its four offsets from a board input.
-/

namespace Sudoku.FourScopeMaskProgram

open OAI.Algorithms.SubexponentialSAT
open Computation

/-- The four prepared counters and universe-width counter for one placement. -/
def sudokuStacks {b : ℕ} (e : Candidate b) : Fin 6 → List Bool :=
  stackState (List.replicate (4 * b ^ 4) false)
    (pulse (InputIndices.requirementEquiv b (.cell e.1)).val)
    (pulse (InputIndices.requirementEquiv b (.rowSymbol e.1.1 e.2)).val)
    (pulse (InputIndices.requirementEquiv b (.colSymbol e.1.2 e.2)).val)
    (pulse (InputIndices.requirementEquiv b (.blockSymbol (blockOf e.1) e.2)).val) []

theorem sudoku_mask_eq {b : ℕ} (e : Candidate b) :
    List.ofFn (fun i : Fin (4 * b ^ 4) =>
      decide (i.val = (InputIndices.requirementEquiv b (.cell e.1)).val ∨
        i.val = (InputIndices.requirementEquiv b (.rowSymbol e.1.1 e.2)).val ∨
        i.val = (InputIndices.requirementEquiv b (.colSymbol e.1.2 e.2)).val ∨
        i.val = (InputIndices.requirementEquiv b (.blockSymbol (blockOf e.1) e.2)).val)) =
      InputIndices.mask e := by
  rw [InputIndices.mask, ← List.ofFn_eq_map]
  congr 1
  funext i
  simp [InputIndices.scope, Fin.ext_iff]

/-- The source trace for composing mask emission with coordinate preprocessing. -/
theorem sudoku_offsets_run {b : ℕ} (r : Regs) (e : Candidate b) :
    ∃ rf : Regs, BitProgram.RunsIn wordProgram (13 * (4 * b ^ 4) + 6)
      ⟨some 0, r, sudokuStacks e⟩
      ⟨none, rf, stackState (InputIndices.mask e) [] [] [] [] []⟩ := by
  obtain ⟨rf, hr⟩ := offsets_run r (4 * b ^ 4)
    (InputIndices.requirementEquiv b (.cell e.1)).val
    (InputIndices.requirementEquiv b (.rowSymbol e.1.1 e.2)).val
    (InputIndices.requirementEquiv b (.colSymbol e.1.2 e.2)).val
    (InputIndices.requirementEquiv b (.blockSymbol (blockOf e.1) e.2)).val
    (InputIndices.requirementEquiv b (.cell e.1)).isLt
    (InputIndices.requirementEquiv b (.rowSymbol e.1.1 e.2)).isLt
    (InputIndices.requirementEquiv b (.colSymbol e.1.2 e.2)).isLt
    (InputIndices.requirementEquiv b (.blockSymbol (blockOf e.1) e.2)).isLt
  exact ⟨rf, by simpa only [sudoku_mask_eq, sudokuStacks] using hr⟩

/-- Each placement's mask is produced by one fixed primitive tape machine in
at most its fixed compiler coefficient times `52*b⁴ + 6` instructions. All
counter-input preparation is explicitly outside this theorem's boundary. -/
theorem sudoku_offsets_primitive {b : ℕ} (e : Candidate b) :
    ∃ rf : Regs, RunsIn (BitProgram.primitive wordProgram).step
      (BitProgram.primitiveOverhead wordProgram * (13 * (4 * b ^ 4) + 6))
      (BitProgram.primitiveCfg wordProgram ⟨some 0, fun _ => false, sudokuStacks e⟩)
      (BitProgram.primitiveCfg wordProgram
        ⟨none, rf, stackState (InputIndices.mask e) [] [] [] [] []⟩) := by
  obtain ⟨rf, hr⟩ := sudoku_offsets_run (fun _ => false) e
  exact ⟨rf, BitProgram.primitive_execution wordProgram hr⟩

end Sudoku.FourScopeMaskProgram
