import Sudoku.Digits.MaskCNF.Witness
import Sudoku.Digits.MaskCNF.Match
import Sudoku.Digits.MaskCNF.RailsExpr
import Sudoku.Digits.MaskCNF.DecodeExpr

/-! Bounded search for a numbered sequential-counter clause. The search
ranges over physical cells, digit positions and transition tags. Equality
of its code set with the decoded key is tested on every possible literal. -/
namespace Sudoku.Frontier.DigitWireMembershipRailSearch

open DigitWireLang DigitWireArithmetic DigitWireMembershipMatch
open DigitWireMembershipNumberExpr DigitWireMembershipRailsExpr DigitWireMembershipDecodeExpr
open DigitWireMembership DigitWireClausesOrder

variable {n : ℕ}

private def matchesE (k : ℕ) (b bits key i g tag : Expr n) : Expr n :=
  let lim := mul (num 2) (dimE k b bits)
  sameE lim
    (hasRailCodeE k (liftE b) (liftE bits) (liftE i) (liftE g) (liftE tag) (.arg 0))
    (hasDecodedE (max 3 (2*k)) (liftE (add lim (num 1))) (liftE key) (.arg 0))

@[simp] private theorem eval_arg0 (x : Word) (v : Fin n → Word) :
    (Expr.arg (0 : Fin (n+1))).eval (Fin.cons x v) = x := rfl

private theorem matches_true (k : ℕ) (hk : 0 < k) (b bits key i g tag : Expr n)
    (v : Fin n → Word) :
    ((matchesE k b bits key i g tag).eval v).headD false = true ↔
      ∀ a < 2*varCount k (b.eval v).length (bits.eval v),
        a ∈ (railCodes k (b.eval v).length (bits.eval v) (i.eval v).length
          (g.eval v).length (tag.eval v).length).toFinset ↔
        a ∈ decode (2*varCount k (b.eval v).length (bits.eval v)+1) (max 3 (2*k))
          (key.eval v).length := by
  rw [matchesE, head_sameE_true]
  simp only [eval_mul, eval_num, eval_dimE k hk, List.length_replicate, eval_hasRailCodeE k hk,
    eval_liftE, eval_arg0, eval_hasDecodedE, eval_add, List.headD_cons, decide_eq_decide,
    railCodes, List.mem_toFinset, varCount]
  rfl

private def tagsE (k : ℕ) (b bits key i g : Expr n) : Expr n :=
  existsE (add (num 2) (mul (num 4) (DigitWireDomain.radixE k b bits i)))
    (matchesE k (liftE b) (liftE bits) (liftE key) (liftE i) (liftE g) (.arg 0))

private def digitsE (k : ℕ) (b bits key i : Expr n) : Expr n :=
  existsE (num k) (tagsE k (liftE b) (liftE bits) (liftE key) (liftE i) (.arg 0))

def railExistsE (k : ℕ) (b bits key : Expr n) : Expr n :=
  existsE (pow b 4) (digitsE k (liftE b) (liftE bits) (liftE key) (.arg 0))

theorem eval_railExistsE_true (k : ℕ) (hk : 0 < k) (b bits key : Expr n)
    (v : Fin n → Word) :
    (railExistsE k b bits key).eval v = [true] ↔
      RailWitness k (b.eval v).length (bits.eval v) (fun S =>
        ∀ a < 2*varCount k (b.eval v).length (bits.eval v), a ∈ S ↔
        a ∈ decode (2*varCount k (b.eval v).length (bits.eval v)+1) (max 3 (2*k))
          (key.eval v).length) := by
  rw [railExistsE, eval_existsE_true]
  simp [digitsE, tagsE, matches_true, hk, RailWitness, radix, -List.headD_eq_head?_getD]

theorem head_railExistsE_true (k : ℕ) (hk : 0 < k) (b bits key : Expr n)
    (v : Fin n → Word) :
    ((railExistsE k b bits key).eval v).headD false = true ↔
      RailWitness k (b.eval v).length (bits.eval v) (fun S =>
        ∀ a < 2*varCount k (b.eval v).length (bits.eval v), a ∈ S ↔
        a ∈ decode (2*varCount k (b.eval v).length (bits.eval v)+1) (max 3 (2*k))
          (key.eval v).length) := by
  rw [← eval_railExistsE_true k hk b bits key v, railExistsE, eval_existsE_true, head_existsE_true]

end Sudoku.Frontier.DigitWireMembershipRailSearch
