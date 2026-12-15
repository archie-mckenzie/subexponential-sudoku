import Sudoku.Digits.Wire.ClausesOrder
import Sudoku.Digits.Wire.AdvancedArithmetic

/-! A finite word expression that tests whether a numeric literal occurs
in the decoded high-to-low clause key. The recursion is unrolled in the
fixed SAT width. Zero terminates the scan even for a malformed key. -/
namespace Sudoku.Frontier.DigitWireMembershipDecodeExpr

open DigitWireLang DigitWireArithmetic DigitWireAdvancedArithmetic
open DigitWireClausesOrder

def hasDecodedE {n : ℕ} : ℕ → Expr n → Expr n → Expr n → Expr n
  | 0, _, _, _ => .lit [false]
  | w+1, B, q, lit =>
    let place := pow B w
    let d := divE q place
    .ifHead (eqE d (num 0)) (.lit [false])
      (.ifHead (eqE d (add lit (num 1))) (.lit [true])
        (hasDecodedE w B (modE q place) lit))

@[simp] theorem eval_hasDecodedE {n : ℕ} (w : ℕ) (B q lit : Expr n) (v : Fin n → Word) :
    (hasDecodedE w B q lit).eval v =
      [decide ((lit.eval v).length ∈ decode (B.eval v).length w (q.eval v).length)] := by
  induction w generalizing q with
  | zero => simp [hasDecodedE, decode, Expr.eval]
  | succ w ih =>
    cases hd : (q.eval v).length / (B.eval v).length ^ w with
    | zero => simp [hasDecodedE, decode, Expr.eval, hd]
    | succ x =>
      by_cases hx : (lit.eval v).length = x
      · simp [hasDecodedE, decode, Expr.eval, hd, hx]
      · simp [hasDecodedE, decode, Expr.eval, hd, hx, Ne.symm hx, ih]

end Sudoku.Frontier.DigitWireMembershipDecodeExpr
