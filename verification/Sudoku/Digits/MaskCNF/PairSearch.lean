import Sudoku.Digits.MaskCNF.Witness
import Sudoku.Digits.MaskCNF.Match
import Sudoku.Digits.MaskCNF.PairsExpr
import Sudoku.Digits.MaskCNF.DecodeExpr

/-! A bounded machine-language search for the forbidden-pair clauses. -/
namespace Sudoku.Frontier.DigitWireMembershipPairSearch

open DigitWireLang DigitWireArithmetic DigitWireDomain DigitWireMembershipMatch
open DigitWireMembershipPairsExpr DigitWireMembershipDecodeExpr
open DigitWireMembership (varCount radix pairConflict PairWitness)

variable {n : ℕ}

private def limitE (k : ℕ) (b bits : Expr n) :=
  mul (num 2) (DigitWireMembershipNumberExpr.dimE k b bits)

private def conflictE (b bits i p j q : Expr n) :=
  orE (leE (degreeE b bits i) p)
    (orE (leE (degreeE b bits j) q) (badE b bits i p j q))

private def matchE (k : ℕ) (b bits key i p j q : Expr n) :=
  let limit := limitE k b bits
  sameE limit
    (hasPairCodeE k (liftE b) (liftE bits) (liftE i) (liftE p) (liftE j) (liftE q) (.arg 0))
    (hasDecodedE (max 3 (2*k)) (liftE (add limit (num 1))) (liftE key) (.arg 0))

private def scanQ (k : ℕ) (b bits key i p j : Expr n) :=
  existsE (pow (radixE k b bits j) k)
    (andE (conflictE (liftE b) (liftE bits) (liftE i) (liftE p) (liftE j) (.arg 0))
      (matchE k (liftE b) (liftE bits) (liftE key) (liftE i) (liftE p) (liftE j) (.arg 0)))

private def scanJ (k : ℕ) (b bits key i p : Expr n) :=
  existsE (pow b 4) (scanQ k (liftE b) (liftE bits) (liftE key) (liftE i) (liftE p) (.arg 0))

private def scanP (k : ℕ) (b bits key i : Expr n) :=
  existsE (pow (radixE k b bits i) k)
    (scanJ k (liftE b) (liftE bits) (liftE key) (liftE i) (.arg 0))

/-- Check all four bounded witness coordinates of a forbidden-pair clause. -/
def pairExistsE (k : ℕ) (b bits key : Expr n) : Expr n :=
  existsE (pow b 4) (scanP k (liftE b) (liftE bits) (liftE key) (.arg 0))

private abbrev Matches (k b : ℕ) (bits : Word) (key : ℕ) (S : Finset ℕ) : Prop :=
  ∀ a < 2 * varCount k b bits, a ∈ S ↔
    a ∈ DigitWireClausesOrder.decode (2 * varCount k b bits + 1) (max 3 (2*k)) key

@[simp] private theorem eval_arg0 (x : Word) (v : Fin n → Word) :
    (Expr.arg (0 : Fin (n+1))).eval (Fin.cons x v) = x := rfl

@[simp] private theorem eval_limit (k : ℕ) (hk : 0 < k) (b bits : Expr n) (v : Fin n → Word) :
    (limitE k b bits).eval v = List.replicate (2 * varCount k (b.eval v).length (bits.eval v)) true := by
  simp only [limitE, eval_mul, eval_num, DigitWireMembershipNumberExpr.eval_dimE k hk,
    List.length_replicate]
  rfl

@[simp] private theorem conflict_true (b bits i p j q : Expr n) (v : Fin n → Word) :
    ((conflictE b bits i p j q).eval v).headD false = true ↔
    pairConflict (b.eval v).length (bits.eval v) (i.eval v).length (p.eval v).length
      (j.eval v).length (q.eval v).length := by
  simp [conflictE, pairConflict]

@[simp] private theorem match_true (k : ℕ) (hk : 0 < k) (b bits key i p j q : Expr n)
    (v : Fin n → Word) :
    ((matchE k b bits key i p j q).eval v).headD false = true ↔
      Matches k (b.eval v).length (bits.eval v) (key.eval v).length
        (DigitWireMembershipPairs.pairCodes k (radix k (b.eval v).length (bits.eval v))
          (i.eval v).length (p.eval v).length (j.eval v).length (q.eval v).length).toFinset := by
  rw [matchE, head_sameE_true]
  simp only [eval_limit k hk, List.length_replicate, eval_hasPairCodeE k hk, eval_liftE, eval_arg0,
    eval_hasDecodedE, eval_add, eval_num, List.headD_cons, decide_eq_decide, Matches, List.mem_toFinset]
  rfl

private abbrev IsPair (k b : ℕ) (bits : Word) (key i p j q : ℕ) : Prop :=
  pairConflict b bits i p j q ∧
    Matches k b bits key (DigitWireMembershipPairs.pairCodes k (radix k b bits) i p j q).toFinset

@[simp] private theorem scanQ_true (k : ℕ) (hk : 0 < k) (b bits key i p j : Expr n)
    (v : Fin n → Word) :
    ((scanQ k b bits key i p j).eval v).headD false = true ↔
    ∃ q < (radix k (b.eval v).length (bits.eval v) (j.eval v).length)^k,
      IsPair k (b.eval v).length (bits.eval v) (key.eval v).length (i.eval v).length
        (p.eval v).length (j.eval v).length q := by
  rw [scanQ, head_existsE_true]
  simp [hk, IsPair, radix, -List.headD_eq_head?_getD]

@[simp] private theorem scanJ_true (k : ℕ) (hk : 0 < k) (b bits key i p : Expr n)
    (v : Fin n → Word) :
    ((scanJ k b bits key i p).eval v).headD false = true ↔
    ∃ j < (b.eval v).length^4, ∃ q < (radix k (b.eval v).length (bits.eval v) j)^k,
      IsPair k (b.eval v).length (bits.eval v) (key.eval v).length (i.eval v).length
        (p.eval v).length j q := by
  rw [scanJ, head_existsE_true]
  simp [hk, -List.headD_eq_head?_getD]

@[simp] private theorem scanP_true (k : ℕ) (hk : 0 < k) (b bits key i : Expr n)
    (v : Fin n → Word) :
    ((scanP k b bits key i).eval v).headD false = true ↔
    ∃ p < (radix k (b.eval v).length (bits.eval v) (i.eval v).length)^k,
    ∃ j < (b.eval v).length^4, ∃ q < (radix k (b.eval v).length (bits.eval v) j)^k,
      IsPair k (b.eval v).length (bits.eval v) (key.eval v).length (i.eval v).length p j q := by
  rw [scanP, head_existsE_true]
  simp [hk, radix, -List.headD_eq_head?_getD]

theorem pairExistsE_true_iff (k : ℕ) (hk : 0 < k) (b bits key : Expr n) (v : Fin n → Word) :
    (pairExistsE k b bits key).eval v = [true] ↔
    PairWitness k (b.eval v).length (bits.eval v) (fun S =>
      ∀ a < 2 * varCount k (b.eval v).length (bits.eval v), a ∈ S ↔
        a ∈ DigitWireClausesOrder.decode (2 * varCount k (b.eval v).length (bits.eval v) + 1)
          (max 3 (2*k)) (key.eval v).length) := by
  rw [pairExistsE, eval_existsE_true]
  simp [PairWitness, hk, IsPair, Matches, -List.headD_eq_head?_getD]

theorem head_pairExistsE_true (k : ℕ) (hk : 0 < k) (b bits key : Expr n) (v : Fin n → Word) :
    ((pairExistsE k b bits key).eval v).headD false = true ↔
    PairWitness k (b.eval v).length (bits.eval v) (fun S =>
      ∀ a < 2 * varCount k (b.eval v).length (bits.eval v), a ∈ S ↔
        a ∈ DigitWireClausesOrder.decode (2 * varCount k (b.eval v).length (bits.eval v) + 1)
          (max 3 (2*k)) (key.eval v).length) := by
  rw [← pairExistsE_true_iff k hk, pairExistsE, eval_existsE_true, head_existsE_true]

end Sudoku.Frontier.DigitWireMembershipPairSearch
