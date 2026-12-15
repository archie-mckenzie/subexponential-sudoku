import Sudoku.Digits.MaskCNF.NumberExpr
import Sudoku.Digits.MaskCNF.Pairs
import Sudoku.Digits.Wire.AdvancedArithmetic

/-! Test a literal in a pair clause by checking each of the fixed digit
positions. The test handles overlap when both choices use the same selector. -/

namespace Sudoku.Frontier.DigitWireMembershipPairsExpr

open DigitWireLang DigitWireArithmetic DigitWireAdvancedArithmetic
open DigitWireMembershipPairs DigitWireMembershipNumberExpr

variable {n : ℕ}

private def someE (test : ℕ → Expr n) : List ℕ → Expr n
  | [] => boolE false
  | g :: gs => orE (test g) (someE test gs)

private theorem eval_someE (test : ℕ → Expr n) (gs : List ℕ) (v : Fin n → Word) :
    (someE test gs).eval v = [gs.any fun g => ((test g).eval v).headD false] := by
  induction gs with
  | nil => rfl
  | cons g gs ih => simp [someE, ih]

private def hasNegCodeE (k : ℕ) (b bits i t lit : Expr n) : Expr n :=
  someE (fun g => eqE lit (mul (num 2) (selE k b bits i (num g)
    (staticDigitE g (DigitWireDomain.radixE k b bits i) t)))) (List.range k)

private theorem eval_hasNegCodeE (k : ℕ) (hk : 0 < k) (b bits i t lit : Expr n)
    (v : Fin n → Word) :
    (hasNegCodeE k b bits i t lit).eval v =
      [decide ((lit.eval v).length ∈ negCodes k (rad k (b.eval v).length (bits.eval v))
        (i.eval v).length (t.eval v).length)] := by
  unfold hasNegCodeE
  rw [eval_someE]
  congr 1
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true, eval_eqE, eval_num, eval_mul, eval_selE k hk,
    staticDigitE_eval, DigitWireDomain.eval_radixE k hk, List.length_replicate,
    List.headD_cons, decide_eq_true_eq, negCodes, List.mem_map, digit, rad]
  constructor <;> rintro ⟨g, hg, he⟩ <;> exact ⟨g, hg, he.symm⟩

def hasPairCodeE (k : ℕ) (b bits i ti j tj lit : Expr n) : Expr n :=
  orE (hasNegCodeE k b bits i ti lit) (hasNegCodeE k b bits j tj lit)

@[simp] theorem eval_hasPairCodeE (k : ℕ) (hk : 0 < k) (b bits i ti j tj lit : Expr n)
    (v : Fin n → Word) :
    (hasPairCodeE k b bits i ti j tj lit).eval v =
      [decide ((lit.eval v).length ∈ pairCodes k (rad k (b.eval v).length (bits.eval v))
        (i.eval v).length (ti.eval v).length (j.eval v).length (tj.eval v).length)] := by
  simp [hasPairCodeE, eval_hasNegCodeE, hk, pairCodes]

end Sudoku.Frontier.DigitWireMembershipPairsExpr
