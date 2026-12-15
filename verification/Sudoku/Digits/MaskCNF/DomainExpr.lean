import Sudoku.Digits.MaskCNF.Domain
import Sudoku.Digits.MaskCNF.DomainRankExpr
import Sudoku.Digits.Wire.AdvancedArithmetic
import Sudoku.Digits.Encoding.EncodingSize

/-! Expression programs for the rail radix and each pair's Sudoku conflict. -/
namespace Sudoku.Frontier.DigitWireDomain

open DigitWireLang DigitWireArithmetic DigitWireAdvancedArithmetic

variable {n : ℕ}

/-- Sequential digit rails at this cell use one more than the integer root. -/
def radixE (k : ℕ) (b bits c : Expr n) : Expr n :=
  add (rootE k (degreeE b bits c)) (num 1)

@[simp] theorem eval_radixE (k : ℕ) (hk : 0 < k) (b bits c : Expr n) (v : Fin n → Word) :
    (radixE k b bits c).eval v =
      List.replicate (EncodingSize.digitRadix k (degree (b.eval v).length
        (bits.eval v) (c.eval v).length)) true := by
  simp only [radixE, eval_add, rootE_eval _ _ _ hk, eval_degreeE, eval_num,
    List.length_replicate, EncodingSize.digitRadix]

/-- Two distinct cells share a house when their packed coordinates agree
in a row, column, or both outer block indices. -/
def peerE (b c d : Expr n) : Expr n :=
  let q := pow b 2
  let rc := divE c q
  let rd := divE d q
  let cc := modE c q
  let cd := modE d q
  andE (notE (eqE c d))
    (orE (eqE rc rd) (orE (eqE cc cd)
      (andE (eqE (divE rc b) (divE rd b)) (eqE (divE cc b) (divE cd b)))))

@[simp] theorem eval_peerE (b c d : Expr n) (v : Fin n → Word) :
    (peerE b c d).eval v =
      [decide (peer (b.eval v).length (c.eval v).length (d.eval v).length)] := by
  simp only [peerE, eval_andE, eval_orE, eval_notE, eval_eqE, divE_eval, modE_eval,
    eval_pow, List.length_replicate, List.headD_cons, List.singleton_inj]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq,
    decide_eq_false_iff_not, peer]
  exact decide_eq_true_iff.symm

def badE (b bits c i d j : Expr n) : Expr n :=
  andE (peerE b c d) (eqE (symbolAtE b bits c i) (symbolAtE b bits d j))

@[simp] theorem eval_badE (b bits c i d j : Expr n) (v : Fin n → Word) :
    (badE b bits c i d j).eval v =
      [decide (bad (b.eval v).length (bits.eval v) (c.eval v).length
        (i.eval v).length (d.eval v).length (j.eval v).length)] := by
  simp only [badE, eval_andE, eval_peerE, eval_eqE, eval_symbolAtE,
    List.length_replicate, List.headD_cons, List.singleton_inj]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true, decide_eq_true_eq, bad]
  exact decide_eq_true_iff.symm

end Sudoku.Frontier.DigitWireDomain
