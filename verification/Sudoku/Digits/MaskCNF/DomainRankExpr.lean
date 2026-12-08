import Sudoku.Digits.MaskCNF.DomainRank
import Sudoku.Digits.Wire.Arithmetic
import Sudoku.Digits.Compiler.PolySelect

/-! Fixed bounded-loop expressions translate a forward placement mask into
cell-local ranks and retrieve the original symbol at a local rank. -/

namespace Sudoku.Frontier.DigitWireDomain

open DigitWireLang DigitWireArithmetic PolySelect

variable {n : ℕ}

def enabledE (b bits c s : Expr n) : Expr n :=
  .atBit bits (add s (mul (pow b 2) c))

@[simp] theorem eval_enabledE (b bits c s : Expr n) (v : Fin n → Word) :
    (enabledE b bits c s).eval v =
      [enabled (b.eval v).length (bits.eval v) (c.eval v).length (s.eval v).length] := by
  simp only [enabledE, Expr.eval, eval_add, eval_mul, eval_pow, List.length_replicate, enabled]

private def tests (b bits c : Expr n) : Expr (n+1) :=
  enabledE (liftE b) (liftE bits) (liftE c) (.arg 0)

private theorem eval_tests (b bits c : Expr n) (v : Fin n → Word) (i : ℕ) :
    ((tests b bits c).eval (Fin.cons (List.replicate i true) v)).headD false =
      enabled (b.eval v).length (bits.eval v) (c.eval v).length i := by
  simp only [tests, eval_enabledE, eval_liftE, Expr.eval, Fin.cons_zero, List.length_replicate, List.headD_cons]

def rankE (b bits c s : Expr n) : Expr n := countBelow s (tests b bits c)

@[simp] theorem eval_rankE (b bits c s : Expr n) (v : Fin n → Word) :
    (rankE b bits c s).eval v =
      List.replicate (rank (b.eval v).length (bits.eval v) (c.eval v).length (s.eval v).length) true := by
  simp only [rankE, eval_countBelow, eval_tests, rank]

def degreeE (b bits c : Expr n) : Expr n := rankE b bits c (pow b 2)

@[simp] theorem eval_degreeE (b bits c : Expr n) (v : Fin n → Word) :
    (degreeE b bits c).eval v =
      List.replicate (degree (b.eval v).length (bits.eval v) (c.eval v).length) true := by
  simp only [degreeE, eval_rankE, eval_pow, List.length_replicate, degree]

def symbolAtE (b bits c j : Expr n) : Expr n :=
  selectBelow (pow b 2) (tests b bits c) j

@[simp] theorem eval_symbolAtE (b bits c j : Expr n) (v : Fin n → Word) :
    (symbolAtE b bits c j).eval v =
      List.replicate (symbolAt (b.eval v).length (bits.eval v) (c.eval v).length (j.eval v).length) true := by
  simp only [symbolAtE, eval_selectBelow, eval_tests, eval_pow, List.length_replicate, symbolAt]

end Sudoku.Frontier.DigitWireDomain
