import Sudoku.Digits.Wire.Arithmetic
import Sudoku.Digits.Wire.ArithmeticCounts

/-! Division, remainder and integer roots on lengths of machine words.
The division and root programs count positive integers passing their
monotone tests. Every loop, including digit selection, has a fixed
nesting depth once the number of digits is fixed. -/
namespace Sudoku.Frontier.DigitWireAdvancedArithmetic

open DigitWireLang DigitWireArithmetic

variable {n : ℕ}
private def unitIf (p : Expr n) : Expr n := .ifHead p (num 1) (num 0)

private theorem unitIf_length (p : Expr n) (v : Fin n → Word) :
    ((unitIf p).eval v).length = if (p.eval v).headD false then 1 else 0 := by
  simp only [unitIf, Expr.eval]
  split <;> rfl

/-- Count positive multiples of the denominator at most the numerator. -/
def divE (x y : Expr n) : Expr n :=
  .ifHead (eqE y (num 0)) (num 0)
    (sumE x (unitIf (leE (mul (add (.arg 0) (num 1)) (liftE y)) (liftE x))))

@[simp] theorem divE_eval (x y : Expr n) (v : Fin n → Word) :
    (divE x y).eval v = List.replicate ((x.eval v).length / (y.eval v).length) true := by
  by_cases h : (y.eval v).length = 0
  · simp [divE, Expr.eval, h]
  · simp only [divE, Expr.eval, eval_eqE, eval_num, List.length_replicate,
      List.headD_cons, decide_eq_true_eq, h, ite_false, eval_sumE]
    congr 1
    rw [← Fin.sum_univ_eq_sum_range]
    simpa only [unitIf_length, eval_leE, eval_mul, eval_add, eval_num, eval_liftE,
      Expr.eval, Fin.cons_zero, List.length_replicate, List.headD_cons, decide_eq_true_eq] using
      count_div (x.eval v).length (y.eval v).length (Nat.pos_of_ne_zero h)

def modE (x y : Expr n) : Expr n := sub x (mul (divE x y) y)

@[simp] theorem modE_eval (x y : Expr n) (v : Fin n → Word) :
    (modE x y).eval v = List.replicate ((x.eval v).length % (y.eval v).length) true := by
  simp only [modE, eval_sub, eval_mul, List.length_replicate, divE_eval]
  rw [← Nat.mod_eq_sub_div_mul]

/-- The positive degree is fixed in the finite expression. -/
def rootE (k : ℕ) (x : Expr n) : Expr n :=
  sumE x (unitIf (leE (pow (add (.arg 0) (num 1)) k) (liftE x)))

@[simp] theorem rootE_eval (k : ℕ) (x : Expr n) (v : Fin n → Word) (hk : 0 < k) :
    (rootE k x).eval v = List.replicate (Nat.nthRoot k (x.eval v).length) true := by
  rw [rootE, eval_sumE]
  congr 1
  rw [← Fin.sum_univ_eq_sum_range]
  simpa only [unitIf_length, eval_leE, eval_pow, eval_add, eval_num, eval_liftE,
    Expr.eval, Fin.cons_zero, List.length_replicate, List.headD_cons, decide_eq_true_eq] using
    count_root k (x.eval v).length hk

def staticDigitE (g : ℕ) (radix x : Expr n) : Expr n :=
  modE (divE x (pow radix g)) radix

@[simp] theorem staticDigitE_eval (g : ℕ) (radix x : Expr n) (v : Fin n → Word) :
    (staticDigitE g radix x).eval v =
      List.replicate ((x.eval v).length / (radix.eval v).length ^ g % (radix.eval v).length) true := by
  simp [staticDigitE]

/-- Unroll all fixed digit positions into a finite dispatch table. -/
def digitE : ℕ → Expr n → Expr n → Expr n → Expr n
  | 0, _, _, _ => num 0
  | k+1, g, radix, x =>
    .ifHead (eqE g (num k)) (staticDigitE k radix x) (digitE k g radix x)

@[simp] theorem digitE_eval (k : ℕ) (g radix x : Expr n) (v : Fin n → Word)
    (hg : (g.eval v).length < k) :
    (digitE k g radix x).eval v = List.replicate
      ((x.eval v).length / (radix.eval v).length ^ (g.eval v).length % (radix.eval v).length) true := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases he : (g.eval v).length = k
    · simp [digitE, Expr.eval, he]
    · have hlt : (g.eval v).length < k := by omega
      simp [digitE, Expr.eval, he, ih hlt]

end Sudoku.Frontier.DigitWireAdvancedArithmetic
