import Sudoku.Digits.Wire.ClausesEmitBits
import Sudoku.Digits.Compiler.Language

/-! Clause records and the outer header/tail of the SAT wire, expressed in
the bounded word language. Every emitted bit, including framing bits, is
constructed by the expression. -/
namespace Sudoku.Frontier.DigitWireClausesEmit

open OAI.Algorithms.SubexponentialSAT
open DigitWireLang SerializationWire

variable {n : ℕ}

def header (numVars : Expr n) : Expr n := .cat (.size numVars) (.lit [false])

def finish : Expr n := .lit [false]

def field (coordinate : Expr n) : Expr n :=
  .cat (.tab coordinate (.lit [true,true,true,true])) (.lit [true,false,true,false])

def body : List (Expr n) → Expr n
  | [] => .lit [true,false,false]
  | x :: xs => .ifHead (.size x) (.cat (field x) (body xs)) (.lit [true,false,false])

def record (coordinates : List (Expr n)) : Expr n :=
  .cat (.lit [true]) (body coordinates)

@[simp] theorem eval_header (x : Expr n) (env : Fin n → Word) :
    (header x).eval env = Encoding.encodeNat (x.eval env).length := rfl

@[simp] theorem eval_finish (env : Fin n → Word) :
    (finish : Expr n).eval env = [false] := rfl

@[simp] theorem eval_field (x : Expr n) (env : Fin n → Word) :
    (field x).eval env = positiveChunk (x.eval env).length := rfl

private theorem eval_body_chunks (xs : List (Expr n)) (env : Fin n → Word) :
    (body xs).eval env = chunkBody (xs.map (fun x => (x.eval env).length)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases h : (x.eval env).length with
    | zero => simp [body, Expr.eval, h, chunkBody, -chunkBody_correct]
    | succ k =>
      change (if (List.replicate (x.eval env).length true).headD false = true then
        (field x).eval env ++ (body xs).eval env else _) = _
      simp [h, List.replicate_succ, ih, chunkBody, -chunkBody_correct]

@[simp] theorem eval_record (xs : List (Expr n)) (env : Fin n → Word) :
    (record xs).eval env = true ::
        clauseFragment (fromCoordinates (xs.map (fun x => (x.eval env).length))) := by
  simp [record, Expr.eval, eval_body_chunks]

end Sudoku.Frontier.DigitWireClausesEmit
