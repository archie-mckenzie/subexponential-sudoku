import Mathlib

/-! Word expressions with bounded iteration. Indices and arithmetic values
are supplied as unary words, so their length is the value. -/
namespace Sudoku.Frontier.DigitWireLang

abbrev Word := List Bool

inductive Expr : ℕ → Type where
  | arg {n} (i : Fin n) : Expr n
  | lit {n} (w : Word) : Expr n
  | cat {n} (a b : Expr n) : Expr n
  | size {n} (a : Expr n) : Expr n
  | drop {n} (a : Expr n) : Expr n
  | ifHead {n} (c a b : Expr n) : Expr n
  | atBit {n} (a i : Expr n) : Expr n
  | tab {n} (bound : Expr n) (body : Expr (n+1)) : Expr n
  | letE {n} (value : Expr n) (body : Expr (n+1)) : Expr n

def Expr.eval {n : ℕ} (e : Expr n) (v : Fin n → Word) : Word :=
  match e with
  | .arg i => v i
  | .lit w => w
  | .cat a b => a.eval v ++ b.eval v
  | .size a => List.replicate (a.eval v).length true
  | .drop a => (a.eval v).tail
  | .ifHead c a b => if (c.eval v).headD false then a.eval v else b.eval v
  | .atBit a i => [(a.eval v)[(i.eval v).length]?.getD false]
  | .tab bound body => (List.range (bound.eval v).length).flatMap fun i =>
      body.eval (Fin.cons (List.replicate i true) v)
  | .letE value body => body.eval (Fin.cons (value.eval v) v)

end Sudoku.Frontier.DigitWireLang
