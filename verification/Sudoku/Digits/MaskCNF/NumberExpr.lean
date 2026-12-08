import Sudoku.Digits.MaskCNF.Number
import Sudoku.Digits.MaskCNF.DomainExpr

/-! Bounded word expressions for the arithmetic numbering of the digit variables. -/
namespace Sudoku.Frontier.DigitWireMembershipNumberExpr

open DigitWireLang DigitWireArithmetic DigitWireMembershipNumber
open DigitWireDomain (degree radixE)

variable {n : ℕ}

abbrev rad (k b : ℕ) (bits : Word) (c : ℕ) : ℕ :=
  EncodingSize.digitRadix k (degree b bits c)

def baseE (k : ℕ) (b bits i : Expr n) : Expr n :=
  .tab i (mul (num k) (add (mul (num 2) (radixE k (liftE b) (liftE bits) (.arg 0))) (num 1)))

def selE (k : ℕ) (b bits i g x : Expr n) : Expr n :=
  add (add (baseE k b bits i) (mul g (add (mul (num 2) (radixE k b bits i)) (num 1)))) x

def stateE (k : ℕ) (b bits i g x : Expr n) : Expr n :=
  selE k b bits i g (add (radixE k b bits i) x)

def dimE (k : ℕ) (b bits : Expr n) : Expr n :=
  baseE k b bits (pow b 4)

private theorem tab_base (k : ℕ) (r : ℕ → ℕ) (m : ℕ) :
    (List.range m).flatMap (fun c => List.replicate (k * (2*r c+1)) true) =
      List.replicate (base k r m) true := by
  induction m with
  | zero => simp [base]
  | succ m ih => rw [List.range_succ, List.flatMap_append, base, List.replicate_add, ih]; simp

@[simp] theorem eval_baseE (k : ℕ) (hk : 0 < k) (b bits i : Expr n) (v : Fin n → Word) :
    (baseE k b bits i).eval v =
      List.replicate (base k (rad k (b.eval v).length (bits.eval v)) (i.eval v).length) true := by
  unfold baseE
  rw [Expr.eval, ← tab_base]
  congr 1
  funext c
  simp [hk, Expr.eval, rad]

@[simp] theorem eval_selE (k : ℕ) (hk : 0 < k) (b bits i g x : Expr n) (v : Fin n → Word) :
    (selE k b bits i g x).eval v =
      List.replicate (sel k (rad k (b.eval v).length (bits.eval v))
        (i.eval v).length (g.eval v).length (x.eval v).length) true := by
  simp [selE, sel, hk, rad]

@[simp] theorem eval_stateE (k : ℕ) (hk : 0 < k) (b bits i g x : Expr n) (v : Fin n → Word) :
    (stateE k b bits i g x).eval v =
      List.replicate (state k (rad k (b.eval v).length (bits.eval v))
        (i.eval v).length (g.eval v).length (x.eval v).length) true := by
  simp [stateE, state, hk, rad]

@[simp] theorem eval_dimE (k : ℕ) (hk : 0 < k) (b bits : Expr n) (v : Fin n → Word) :
    (dimE k b bits).eval v =
      List.replicate (base k (rad k (b.eval v).length (bits.eval v)) ((b.eval v).length^4)) true := by
  simp [dimE, hk]

end Sudoku.Frontier.DigitWireMembershipNumberExpr
