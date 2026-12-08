import Sudoku.Digits.MaskCNF.NumberExpr
import Sudoku.Digits.MaskCNF.Rails
import Sudoku.Digits.Wire.AdvancedArithmetic

/-! A bounded word expression tests a single literal of a numbered rail clause. -/
namespace Sudoku.Frontier.DigitWireMembershipRailsExpr

open DigitWireLang DigitWireArithmetic DigitWireAdvancedArithmetic
open DigitWireMembershipRails DigitWireMembershipNumberExpr

variable {n : ℕ}

private def sameCode (lit var : Expr n) (pol : ℕ) : Expr n :=
  eqE lit (add (mul (num 2) var) (num pol))

@[simp] private theorem eval_sameCode (lit var : Expr n) (pol : ℕ) (v : Fin n → Word) :
    (sameCode lit var pol).eval v = [decide ((lit.eval v).length = 2*(var.eval v).length + pol)] := by
  simp [sameCode]

/-- Membership in one of the four transition templates. -/
def stepTest (x p q kind lit : Expr n) : Expr n :=
  .ifHead (eqE kind (num 0)) (orE (sameCode lit p 0) (sameCode lit q 1))
    (.ifHead (eqE kind (num 1)) (orE (sameCode lit x 0) (sameCode lit q 1))
      (.ifHead (eqE kind (num 2))
        (orE (sameCode lit p 1) (orE (sameCode lit x 1) (sameCode lit q 0)))
        (orE (sameCode lit p 0) (sameCode lit x 0))))

@[simp] theorem eval_stepTest (x p q kind lit : Expr n) (v : Fin n → Word) :
    (stepTest x p q kind lit).eval v = [decide ((lit.eval v).length ∈ stepCodes
      (x.eval v).length (p.eval v).length (q.eval v).length (kind.eval v).length)] := by
  generalize heq : (kind.eval v).length = j
  rcases j with _ | _ | _ | j <;>
    simp [stepTest, Expr.eval, heq, stepCodes, Bool.decide_or]

/-- An arithmetic expression for membership, using the cell index, digit position,
clause tag, and candidate literal code. -/
def hasRailCodeE (k : ℕ) (b bits i g tag lit : Expr n) : Expr n :=
  let st := stateE k b bits i g
  let j := divE (sub tag (num 2)) (num 4)
  let kind := modE (sub tag (num 2)) (num 4)
  .ifHead (eqE tag (num 0)) (sameCode lit (st (num 0)) 0)
    (.ifHead (eqE tag (num 1)) (sameCode lit (st (DigitWireDomain.radixE k b bits i)) 1)
      (stepTest (selE k b bits i g j) (st j) (st (add j (num 1))) kind lit))

@[simp] theorem eval_hasRailCodeE (k : ℕ) (hk : 0 < k)
    (b bits i g tag lit : Expr n) (v : Fin n → Word) :
    (hasRailCodeE k b bits i g tag lit).eval v =
      [decide ((lit.eval v).length ∈ codes
        (rad k (b.eval v).length (bits.eval v) (i.eval v).length)
        (DigitWireMembershipNumber.sel k (rad k (b.eval v).length (bits.eval v))
          (i.eval v).length (g.eval v).length)
        (DigitWireMembershipNumber.state k (rad k (b.eval v).length (bits.eval v))
          (i.eval v).length (g.eval v).length)
        (tag.eval v).length)] := by
  generalize heq : (tag.eval v).length = j
  rcases j with _ | _ | j <;>
    simp [hasRailCodeE, Expr.eval, heq, hk, codes, rad]
  all_goals exact decide_eq_decide.mpr Iff.rfl

end Sudoku.Frontier.DigitWireMembershipRailsExpr
