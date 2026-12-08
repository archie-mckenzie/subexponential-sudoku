import Sudoku.Digits.Wire.AdvancedArithmetic

/-! The physical leaf input is the forward placement mask itself. Its length
uniquely determines the board side, including the empty board. -/

namespace Sudoku.Frontier.DigitWireCall

open DigitWireLang DigitWireArithmetic DigitWireAdvancedArithmetic

/-- Read the block side from the length of the complete placement mask. -/
def side {n : ℕ} (mask : Expr n) : Expr n := rootE 6 mask

def symbolCount {n : ℕ} (mask : Expr n) : Expr n := pow (side mask) 2

theorem side_eval {n : ℕ} (mask : Expr n) (v : Fin n → Word) (b : ℕ)
    (h : (mask.eval v).length = b^6) :
    (side mask).eval v = List.replicate b true := by
  rw [side, rootE_eval 6 mask v (by decide), h, Nat.nthRoot_pow (by decide : 6 ≠ 0) b]

theorem symbolCount_eval {n : ℕ} (mask : Expr n) (v : Fin n → Word) (b : ℕ)
    (h : (mask.eval v).length = b^6) :
    (symbolCount mask).eval v = List.replicate (b^2) true := by
  rw [symbolCount, eval_pow, side_eval mask v b h, List.length_replicate]

/-- Give a two-argument body the decoded unary block side at slot zero
and the original physical word at slot one. -/
def withSide (body : Expr 2) : Expr 1 :=
  .letE (side (.arg 0)) body

def args (b : ℕ) (mask : Word) : Fin 2 → Word :=
  Fin.cons (List.replicate b true) (fun _ => mask)

@[simp] theorem args_zero (b : ℕ) (mask : Word) :
    args b mask 0 = List.replicate b true := rfl

@[simp] theorem args_one (b : ℕ) (mask : Word) : args b mask 1 = mask := rfl

theorem withSide_eval (body : Expr 2) (mask : Word) (b : ℕ)
    (h : mask.length = b^6) :
    (withSide body).eval (fun _ => mask) = body.eval (args b mask) := by
  change body.eval (Fin.cons ((side (.arg (0 : Fin 1))).eval (fun _ => mask))
      (fun _ => mask)) = body.eval (Fin.cons (List.replicate b true) (fun _ => mask))
  have hl : ((Expr.arg (0 : Fin 1)).eval (fun _ => mask)).length = b^6 := by
    simpa only [Expr.eval] using h
  rw [side_eval (.arg (0 : Fin 1)) (fun _ => mask) b hl]

end Sudoku.Frontier.DigitWireCall
