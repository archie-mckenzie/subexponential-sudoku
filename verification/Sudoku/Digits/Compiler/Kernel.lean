import Sudoku.Digits.Compiler.Budget
import Sudoku.Digits.Compiler.Layout
import OAI.Algorithms.SubexponentialSAT.StructuredCalls

/-! A compiled expression can read any set of input tapes. It prepends
its value on the requested destination, restores private scratch and
leaves every other stack unchanged. -/
namespace Sudoku.Frontier.DigitWireLang

open OAI.Algorithms.SubexponentialSAT BitProgram StructuredCalls

structure Kernel {n : ℕ} (e : Expr n) where
  command : ∀ {S : ℕ}, Layout n e.slots S → Cmd 2 S
  correct : ∀ {S : ℕ} (l : Layout n e.slots S) (d : State 2 S) (B : ℕ),
    (∀ i, d.stacks (l.work i) = []) →
    (∀ i, (d.stacks (l.inputs i)).length ≤ B) →
    ∃ t f, Eval (command l) t d f ∧
      f.stacks = Function.update d.stacks l.dst
        (e.eval (fun i => d.stacks (l.inputs i)) ++ d.stacks l.dst) ∧ t ≤ e.budget B

end Sudoku.Frontier.DigitWireLang
