import Sudoku.Digits.Wire.ClausesGuard
import Sudoku.Digits.Wire.AdvancedArithmetic

/-! The canonicality check is itself a bounded word expression.
The recursion unrolls at the fixed clause width. -/
namespace Sudoku.Frontier.DigitWireClausesGuard

open DigitWireLang DigitWireArithmetic DigitWireAdvancedArithmetic

variable {n : ℕ}

def validE : ℕ → Expr n → Expr n → Expr n → Expr n
  | 0, _, q, _ => eqE q (num 0)
  | w+1, b, q, p =>
    let m := pow b w
    let d := divE q m
    .ifHead (eqE d (num 0)) (eqE q (num 0))
      (andE (ltE p d) (validE w b (modE q m) d))

@[simp] theorem eval_validE (w : ℕ) (b q p : Expr n) (env : Fin n → Word) :
    (validE w b q p).eval env =
      [validAfter (b.eval env).length w (q.eval env).length (p.eval env).length] := by
  induction w generalizing q p with
  | zero => simp [validE, validAfter]
  | succ w ih =>
    by_cases hz : (q.eval env).length / (b.eval env).length ^ w = 0
    · simp [validE, validAfter, Expr.eval, hz]
    · simp [validE, validAfter, Expr.eval, hz, ih]

end Sudoku.Frontier.DigitWireClausesGuard
