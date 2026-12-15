import Sudoku.Offset.OffsetCompileBase
import Sudoku.Offset.OffsetCompileTest
import Sudoku.Offset.OffsetCompileTrace
import Sudoku.Offset.OffsetLoop

/-! One finite Boolean-stack instruction table per source expression. The
table is independent of all input, output and runtime parameters. -/

namespace Sudoku.Frontier.Offset
open OAI.Algorithms.SubexponentialSAT BitProgram

def compile : (p : Code) → Compiled p
  | .atom e => compileAtom e
  | .comp f g => compileComp (compile f) (compile g)
  | .cat f g => compileCat (compile f) (compile g)
  | .test t f g => compileTest (compile t) (compile f) (compile g)
  | .loop f => compileLoop (compile f)

def program (p : Code) := (compile p).program

theorem source_trace {p : Code} {x y : Bits} {n : ℕ} (h : Run p x y n) :
    ∃ t, ∃ f : StructuredProgram.State 2 (1+1+(compile p).slots),
      Trace (program p) t (initial (program p) x) (f.withPC none) ∧
      f.stacks (program p).outputStack = y ∧ t ≤ n+1 :=
  (compile p).source_trace h

theorem exists_source (p : Code) :
    ∃ s l, ∃ q : Program 2 s l, ∀ {x y n}, Run p x y n →
      ∃ t, ∃ f : StructuredProgram.State 2 s,
        Trace q t (initial q x) (f.withPC none) ∧ f.stacks q.outputStack = y ∧ t ≤ n+1 :=
  ⟨_, _, program p, fun h => source_trace h⟩

end Sudoku.Frontier.Offset
