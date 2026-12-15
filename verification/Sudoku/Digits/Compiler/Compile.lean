import Sudoku.Digits.Compiler.Compose
import Sudoku.Digits.Compiler.AtCompile
import Sudoku.Digits.Compiler.AtomCompile
import Sudoku.Digits.Compiler.Cond
import Sudoku.Digits.Compiler.Drop
import Sudoku.Digits.Compiler.TabCompile

/-! Compilation is by recursion over a fixed bounded-comprehension expression.
The compiled Boolean-stack program works for every input to that expression. -/
namespace Sudoku.Frontier.DigitWireLang

def Expr.kernel {n : ℕ} (e : Expr n) : Kernel e :=
  match e with
  | .arg i => argKernel i
  | .lit w => litKernel w
  | .cat a b => catKernel a.kernel b.kernel
  | .size a => sizeKernel a.kernel
  | .drop a => dropKernel a.kernel
  | .ifHead c a b => condKernel c.kernel a.kernel b.kernel
  | .atBit a i => atKernel a.kernel i.kernel
  | .tab a f => tabKernel a.kernel f.kernel
  | .letE a f => letKernel a.kernel f.kernel

end Sudoku.Frontier.DigitWireLang
