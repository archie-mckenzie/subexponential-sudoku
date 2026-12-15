import Sudoku.Offset.OffsetNat

/-! Binary word queries and Boolean circuits. -/
namespace Sudoku.Frontier.Offset.Fast
open DigitWireLang DigitWireArithmetic

variable {ι : Type} {B n : ι → ℕ} {x y : ι → Bits} {p q : ι → Bool}

theorem bit (h : Fast B x y) (g : Fast B x (fun i => unary (n i))) :
    Fast B x (fun i => [(y i)[n i]?.getD false]) :=
  ((h.pair g).expr (.atBit fstExpr sndExpr)).congr fun i => by simp [Expr.eval]

theorem atBit (h : Fast B x y) (g : Fast B x (fun i => unary (n i))) :
    Fast B x (fun i => [(y i)[n i]?.getD false]) := h.bit g

theorem boolNot (h : Fast B x (fun i => [p i])) :
    Fast B x (fun i => [!(p i)]) :=
  (h.expr (notE (.arg 0))).congr fun i => by simp [Expr.eval]

theorem boolAnd (h : Fast B x (fun i => [p i])) (g : Fast B x (fun i => [q i])) :
    Fast B x (fun i => [p i && q i]) :=
  ((h.pair g).expr (andE fstExpr sndExpr)).congr fun i => by simp

theorem boolOr (h : Fast B x (fun i => [p i])) (g : Fast B x (fun i => [q i])) :
    Fast B x (fun i => [p i || q i]) :=
  ((h.pair g).expr (orE fstExpr sndExpr)).congr fun i => by simp

end Sudoku.Frontier.Offset.Fast
