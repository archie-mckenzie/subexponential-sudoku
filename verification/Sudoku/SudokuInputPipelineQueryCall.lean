import Sudoku.SudokuInputPipelineProgram

/-! Exact stack framing for a reusable clue query inside the fixed frontend. -/

namespace Sudoku.SudokuInputPipelineProgram

open OAI.Algorithms.SubexponentialSAT
open BitProgram StructuredCalls SubexpScanPrimitives

theorem cluePorts_injective : Function.Injective cluePorts := by decide

/-- The supplied query operands are consumed; the original board and every
unassigned loop/coordinate/output stack survive the actual machine call. -/
theorem clueQuery_eval (width : ℕ) (before rest : List (List Bool))
    (clue symbol : ℕ) (index : List Bool) (hindex : index.length = before.length)
    (d : Data)
    (hregs : d.regs = fun _ => false)
    (h30 : d.stacks 30 = []) (h31 : d.stacks 31 = [])
    (h26 : d.stacks 26 = index) (h32 : d.stacks 32 = [])
    (h16 : d.stacks 16 = Encoding.encodeNat (symbol + 1)) (h28 : d.stacks 28 = [])
    (h15 : d.stacks 15 = Encoding.encodeNat width ++ ProgramEncoding.encodeRecords
      (before ++ Encoding.encodeNat clue :: rest)) (h33 : d.stacks 33 = []) :
    ∃ t e, Eval clueQuery t d e ∧
      e.stacks = Function.update (Function.update (Function.update d.stacks 26 []) 16 [])
        28 [decide (clue = 0 ∨ clue = symbol + 1)] ∧
      t ≤ 2 * width + GreedyIndexLookupProgram.prefixCost before + 9 * (clue + 1) +
        12 * (max (clue + 1) (symbol + 2) + 1) + 24 + 9 * (d.stacks 15).length + 9 := by
  let board := Encoding.encodeNat width ++ ProgramEncoding.encodeRecords
    (before ++ Encoding.encodeNat clue :: rest)
  obtain ⟨t, ht, rf, he⟩ := SudokuPreservingQueryProgram.command_eval
    width before rest clue symbol index hindex
  have htrace := compiled_halt_trace he 6 5
  have hcall := eval_call_lifted SudokuPreservingQueryProgram.program id cluePorts d
    Function.injective_id cluePorts_injective htrace
  have hstart : embedState id cluePorts d
      (SudokuPreservingQueryProgram.data (fun _ => false) [] [] index []
        (Encoding.encodeNat (symbol + 1)) [] board []) = d := by
    apply embedState_eq id cluePorts Function.injective_id cluePorts_injective
    · intro i; simp [hregs, SudokuPreservingQueryProgram.data]
    · intro i
      fin_cases i <;> simp [cluePorts, SudokuPreservingQueryProgram.data,
        h30, h31, h26, h32, h16, h28, h15, h33, board]
    · intro j hj; exact False.elim (hj ⟨j, rfl⟩)
    · intro j hj; rfl
  change Eval clueQuery (t + 1)
    (embedState id cluePorts d
      (SudokuPreservingQueryProgram.data (fun _ => false) [] [] index []
        (Encoding.encodeNat (symbol + 1)) [] board [])) _ at hcall
  rw [hstart] at hcall
  let out := SudokuPreservingQueryProgram.data rf [] [] [] [] []
    [decide (clue = 0 ∨ clue = symbol + 1)] board []
  refine ⟨t + 1, embedState id cluePorts d out, hcall, ?_, ?_⟩
  · funext j
    by_cases hj : ∃ i, cluePorts i = j
    · obtain ⟨i, rfl⟩ := hj
      rw [embedState_stack id cluePorts d out cluePorts_injective i]
      fin_cases i <;> simp [out, SudokuPreservingQueryProgram.data, cluePorts,
        h30, h31, h26, h32, h16, h28, h15, h33, board]
    · rw [embedState_stack_frame id cluePorts d out j hj]
      have h26' : j ≠ 26 := by
        intro heq
        exact hj ⟨2, by simpa [cluePorts] using heq.symm⟩
      have h16' : j ≠ 16 := by
        intro heq
        exact hj ⟨4, by simpa [cluePorts] using heq.symm⟩
      have h28' : j ≠ 28 := by
        intro heq
        exact hj ⟨5, by simpa [cluePorts] using heq.symm⟩
      simp [h26', h16', h28']
  · rw [h15]
    omega

end Sudoku.SudokuInputPipelineProgram
