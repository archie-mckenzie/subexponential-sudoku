import OAI.Algorithms.SubexponentialSAT.SubexpIndexWidthProgram

/-!
A fixed unary multiply-add instruction block for Sudoku coordinate indexing.
The prefix, base, and next coordinate are runtime stack contents. The source
program and compiler overhead are independent of their values.
-/

namespace Sudoku.SudokuUnaryHorner

open OAI.Algorithms.SubexponentialSAT
open BitProgram StructuredProgram StructuredCalls
open SubexpIndexWidthProgram (unary multiply copy copied copy_eval copied_frame multiply_eval)

abbrev Data := StructuredProgram.State 3 5
abbrev Code := StructuredCalls.Cmd 3 5

def transfer : Code := .call (StackRoutines.transferProgram (3 : Fin 5) 0 (0 : Fin 3) 1)

def transferred (d : Data) : Data :=
  ⟨readRegs d.regs 0 1 none, StackRoutines.transferStacks 3 0 d.stacks⟩

theorem transfer_eval (d : Data) :
    Eval transfer (3 * (d.stacks 3).length + 3) d (transferred d) :=
  .call _ (ListRegisterProgram.transfer_run 3 0 0 1 (by decide) (by decide) d.regs d.stacks)

/-- Prefix multiplication followed by adding the next coordinate. -/
def command : Code := .seq multiply (.seq (copy 2 3) transfer)

def program := compiled command 0 0

def cost (a b c : ℕ) : ℕ := a * (10 * b + 7) + 10 * c + 10

/-- The multiply-add preserves the base and digit words and restores both
scratch stacks. No coordinate arithmetic is executed outside the program. -/
theorem command_eval (A B C : ℕ) (d : Data)
    (hA : d.stacks 0 = unary A) (hB : d.stacks 1 = unary B)
    (hC : d.stacks 2 = unary C) (h3 : d.stacks 3 = []) (h4 : d.stacks 4 = []) :
    ∃ t e, Eval command t d e ∧
      e.stacks = Function.update d.stacks 0 (unary (A * B + C)) ∧ t ≤ cost A B C := by
  obtain ⟨t, e, he, hf, he0, he3, ht⟩ := multiply_eval A B d hA hB h3 h4
  have he1 := hf 1 (by decide) (by decide)
  have he2 := (hf 2 (by decide) (by decide)).trans hC
  have he4 := (hf 4 (by decide) (by decide)).trans h4
  let f := copied 2 3 e
  have hcopy := copy_eval 2 3 e (by decide) (by decide) (by decide) he4
  simp only [he2, unary, List.length_replicate] at hcopy
  have hf0 : f.stacks 0 = [] := (copied_frame 2 3 e 0 (by decide)).trans he0
  have hf3 : f.stacks 3 = unary (A * B + C) := by
    change (StackRoutines.copyStacks 2 3 e.stacks) 3 = _
    rw [StackRoutines.copyStacks_dst, he2, he3]
    simpa [unary, Nat.add_comm] using (List.replicate_add C (A * B) true).symm
  have htransfer := transfer_eval f
  simp only [hf3, unary, List.length_replicate] at htransfer
  refine ⟨t + ((7 * C + 5) + (3 * (A * B + C) + 3)), transferred f,
    he.seq (hcopy.seq htransfer), ?_, ?_⟩
  · funext i
    fin_cases i <;>
      simp [transferred, StackRoutines.transferStacks, f, copied,
        StackRoutines.copyStacks, he0, he3, he1, he2, he4, h3, h4, hC, unary,
        Nat.add_comm]
  · unfold cost
    nlinarith

/-- Actual primitive-machine cost of one arithmetic coordinate round. -/
theorem primitive_run (A B C : ℕ) (d : Data)
    (hA : d.stacks 0 = unary A) (hB : d.stacks 1 = unary B)
    (hC : d.stacks 2 = unary C) (h3 : d.stacks 3 = []) (h4 : d.stacks 4 = []) :
    ∃ e : Data, Computation.RunsIn (BitProgram.primitive program).step
      (BitProgram.primitiveOverhead program * (cost A B C + 1))
      (BitProgram.primitiveCfg program (d.withPC (some program.entry)))
      (BitProgram.primitiveCfg program (e.withPC none)) ∧
      e.stacks = Function.update d.stacks 0 (unary (A * B + C)) := by
  obtain ⟨t, e, he, hs, ht⟩ := command_eval A B C d hA hB hC h3 h4
  refine ⟨e, ?_, hs⟩
  exact (BitProgram.primitive_trace program (compiled_halt_trace he 0 0)).mono
    (Nat.mul_le_mul_left _ (Nat.add_le_add_right ht 1))

end Sudoku.SudokuUnaryHorner
