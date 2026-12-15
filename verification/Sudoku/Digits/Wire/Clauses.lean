import Sudoku.Digits.Wire.ClausesScan
import Sudoku.Digits.Wire.ClausesGuardExpr
import Sudoku.Digits.Wire.ClausesEmitKey

/-! A fixed bounded scan serializes the actual numbered CNF.
The reusable interface takes an expression for the dimension and a clause
membership expression on an additional unary key port. -/
namespace Sudoku.Frontier.DigitWireClauses

open OAI.Algorithms.SubexponentialSAT
open DigitWireLang DigitWireArithmetic DigitWireClausesGuard DigitWireClausesOrder
open DigitWireClausesEmit SerializationWire

variable {a : ℕ}

def base (vars : Expr a) : Expr a := add (add vars vars) (num 1)

def keep (w : ℕ) (vars : Expr a) (raw : Expr (a+1)) : Expr (a+1) :=
  andE (validE w (liftE (base vars)) (.arg 0) (num 0)) raw

def serialize (w : ℕ) (vars : Expr a) (raw : Expr (a+1)) : Expr a :=
  .cat (header vars) (.cat
    (.tab (pow (base vars) w) (.ifHead (keep w vars raw)
      (keyRecord w (liftE (base vars)) (.arg 0)) (.lit []))) finish)

@[simp] theorem length_base (vars : Expr a) (env : Fin a → Word) :
    ((base vars).eval env).length = 2 * (vars.eval env).length + 1 := by
  simp [base, two_mul]

private def keepFn (w : ℕ) (vars : Expr a) (raw : Expr (a+1))
    (env : Fin a → Word) (q : ℕ) : Bool :=
  ((keep w vars raw).eval (Fin.cons (List.replicate q true) env)).headD false

private theorem eval_keepFn (w : ℕ) (vars : Expr a) (raw : Expr (a+1))
    (env : Fin a → Word) (q : ℕ) :
    keepFn w vars raw env q =
      (validAfter (2*(vars.eval env).length+1) w q 0 &&
      (raw.eval (Fin.cons (List.replicate q true) env)).headD false) := by
  simp [keepFn, keep, Expr.eval, length_base]

private theorem eval_serialize_keys (w : ℕ) (vars : Expr a) (raw : Expr (a+1))
    (env : Fin a → Word) :
    (serialize w vars raw).eval env =
      serialized (vars.eval env).length
        (((List.range ((2*(vars.eval env).length+1)^w)).filter (keepFn w vars raw env)).map
          (decode (2*(vars.eval env).length+1) w)) := by
  unfold serialize serialized
  rw [← flatRecords]
  simp [Expr.eval, keepFn]

/-- A polynomial word computation returns exactly the SAT frontend's input.
Membership only needs to be correct on valid keys within the fixed-width
scan. In particular the callback may compare finite sets of literal codes. -/
theorem eval_serialize (w : ℕ) (vars : Expr a) (raw : Expr (a+1)) (env : Fin a → Word)
    {n : ℕ} (F : SAT.CNF (Fin n)) (hv : (vars.eval env).length = n)
    (hw : SAT.WidthAtMost w F)
    (hraw : ∀ q < (2*n+1)^w, ∀ _ : validAfter (2*n+1) w q 0 = true,
      (raw.eval (Fin.cons (List.replicate q true) env)).headD false = true ↔
      ∃ C ∈ F, (Encoding.clauseNumbers C).toFinset = (decode (2*n+1) w q).toFinset) :
    (serialize w vars raw).eval env = Encoding.encodeCNF F := by
  rw [eval_serialize_keys, hv, ← serialized_canonical]
  congr 1
  have hkeep : keepFn w vars raw env = fun q => validAfter (2*n+1) w q 0 &&
      (raw.eval (Fin.cons (List.replicate q true) env)).headD false := by
    funext q
    rw [eval_keepFn, hv]
  rw [hkeep]
  exact selected_correct w F hw _ hraw

end Sudoku.Frontier.DigitWireClauses
