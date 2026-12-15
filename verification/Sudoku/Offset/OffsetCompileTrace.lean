import Sudoku.Offset.OffsetCode

/-! A compiled expression is a fixed instruction table that halts on any
input with a source derivation. The one additional instruction is halt. -/
namespace Sudoku.Frontier.Offset
open DigitWireLang OAI.Algorithms.SubexponentialSAT BitProgram StructuredCalls
namespace Compiled

def program {p : Code} (c : Compiled p) :=
  let l := Layout.standard 1 c.slots
  compiled (c.command l) (l.inputs 0) l.dst

theorem source_trace {p : Code} (c : Compiled p) {x y : Bits} {n : ℕ} (h : Run p x y n) :
    ∃ t, ∃ f : StructuredProgram.State 2 (1+1+c.slots),
      Trace c.program t (initial c.program x) (f.withPC none) ∧
      f.stacks c.program.outputStack = y ∧ t ≤ n+1 := by
  let l := Layout.standard 1 c.slots
  let d : State 2 _ := StructuredProgram.ioState (l.inputs 0) x
  have inp : d.stacks (l.inputs 0) = x := by simp [d]
  have empty : d.stacks l.dst = [] := by
    simp [d,(l.input_ne_dst 0).symm]
  obtain ⟨t,f,ht,hf,dt⟩ := c.correct l d h inp (fun i => by simp [d,l.work_ne_input i 0])
  refine ⟨t+1,f,compiled_halt_trace ht (l.inputs 0) l.dst,?_,by omega⟩
  change f.stacks l.dst = _
  simp only [hf, Function.update_self, empty, List.append_nil]

end Compiled
end Sudoku.Frontier.Offset
