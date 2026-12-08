import Sudoku.Digits.Compiler.Language

/-! Arithmetic on the lengths of bounded word expressions. All numerals use
the canonical all-true word. Comparisons yield a single Boolean bit. -/
namespace Sudoku.Frontier.DigitWireArithmetic

open DigitWireLang

private def bindMap {n m : ℕ} (f : Fin n → Fin m) : Fin (n+1) → Fin (m+1) :=
  Fin.cases 0 (fun i => (f i).succ)

def renameE {n m : ℕ} (f : Fin n → Fin m) (x : Expr n) : Expr m :=
  match x with
  | .arg i => .arg (f i)
  | .lit w => .lit w
  | .cat a b => .cat (renameE f a) (renameE f b)
  | .size a => .size (renameE f a)
  | .drop a => .drop (renameE f a)
  | .ifHead c a b => .ifHead (renameE f c) (renameE f a) (renameE f b)
  | .atBit a i => .atBit (renameE f a) (renameE f i)
  | .tab a b => .tab (renameE f a) (renameE (bindMap f) b)
  | .letE a b => .letE (renameE f a) (renameE (bindMap f) b)

private theorem cons_comp {m n : ℕ} (v : Fin m → Word) (f : Fin n → Fin m) (a : Word) :
    Fin.cons a v ∘ bindMap f = Fin.cons a (v ∘ f) := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i <;> simp [Function.comp_def, bindMap]

@[simp] theorem eval_renameE {n m : ℕ} (f : Fin n → Fin m) (x : Expr n) (v : Fin m → Word) :
    (renameE f x).eval v = x.eval (v ∘ f) := by
  induction x generalizing m <;> simp_all [renameE, Expr.eval, cons_comp]

def liftE {n : ℕ} (x : Expr n) : Expr (n+1) := renameE Fin.succ x

@[simp] theorem eval_liftE {n : ℕ} (x : Expr n) (a : Word) (v : Fin n → Word) :
    (liftE x).eval (Fin.cons a v) = x.eval v := by
  unfold liftE
  rw [eval_renameE]
  rfl

variable {n : ℕ}

def num (z : ℕ) : Expr n := .lit (List.replicate z true)
def boolE (v : Bool) : Expr n := .lit [v]
def add (x y : Expr n) : Expr n := .size (.cat x y)
def ltE (x y : Expr n) : Expr n := .atBit (.size y) x
def notE (x : Expr n) : Expr n := .ifHead x (boolE false) (boolE true)
def andE (x y : Expr n) : Expr n := .ifHead x (.ifHead y (boolE true) (boolE false)) (boolE false)
def orE (x y : Expr n) : Expr n := .ifHead x (boolE true) (.ifHead y (boolE true) (boolE false))
def leE (x y : Expr n) : Expr n := notE (ltE y x)
def eqE (x y : Expr n) : Expr n := andE (leE x y) (leE y x)
def sumE (bound : Expr n) (body : Expr (n+1)) : Expr n := .tab bound (.size body)
def mul (x y : Expr n) : Expr n := sumE x (liftE y)
def sub (x y : Expr n) : Expr n :=
  sumE x (.ifHead (ltE (.arg 0) (liftE y)) (num 0) (num 1))

def pow (x : Expr n) : ℕ → Expr n
  | 0 => num 1
  | k+1 => mul (pow x k) x

@[simp] theorem eval_num (z : ℕ) (ρ : Fin n → Word) :
    (num z).eval ρ = List.replicate z true := rfl

@[simp] theorem eval_boolE (v : Bool) (ρ : Fin n → Word) : (boolE v).eval ρ = [v] := rfl

@[simp] theorem eval_add (x y : Expr n) (ρ : Fin n → Word) :
    (add x y).eval ρ = List.replicate ((x.eval ρ).length + (y.eval ρ).length) true := by
  simp [add, Expr.eval]

@[simp] theorem eval_ltE (x y : Expr n) (ρ : Fin n → Word) :
    (ltE x y).eval ρ = [decide ((x.eval ρ).length < (y.eval ρ).length)] := by
  by_cases h : (x.eval ρ).length < (y.eval ρ).length <;>
    simp [ltE, Expr.eval, h]

@[simp] theorem eval_notE (x : Expr n) (ρ : Fin n → Word) :
    (notE x).eval ρ = [!(x.eval ρ).headD false] := by
  cases h : (x.eval ρ).headD false <;> simp only [notE, Expr.eval, h] <;> rfl

@[simp] theorem eval_andE (x y : Expr n) (ρ : Fin n → Word) :
    (andE x y).eval ρ = [(x.eval ρ).headD false && (y.eval ρ).headD false] := by
  cases hx : (x.eval ρ).headD false <;> cases hy : (y.eval ρ).headD false <;>
    simp only [andE, Expr.eval, hx, hy] <;> rfl

@[simp] theorem eval_orE (x y : Expr n) (ρ : Fin n → Word) :
    (orE x y).eval ρ = [(x.eval ρ).headD false || (y.eval ρ).headD false] := by
  cases hx : (x.eval ρ).headD false <;> cases hy : (y.eval ρ).headD false <;>
    simp only [orE, Expr.eval, hx, hy] <;> rfl

@[simp] theorem eval_leE (x y : Expr n) (ρ : Fin n → Word) :
    (leE x y).eval ρ = [decide ((x.eval ρ).length ≤ (y.eval ρ).length)] := by
  by_cases h : (x.eval ρ).length ≤ (y.eval ρ).length
  · simp [leE, h, not_lt_of_ge h]
  · simp [leE, h, lt_of_not_ge h]

@[simp] theorem eval_eqE (x y : Expr n) (ρ : Fin n → Word) :
    (eqE x y).eval ρ = [decide ((x.eval ρ).length = (y.eval ρ).length)] := by
  by_cases h : (x.eval ρ).length ≤ (y.eval ρ).length <;>
    by_cases h' : (y.eval ρ).length ≤ (x.eval ρ).length <;>
    simp_all [eqE, Nat.le_antisymm_iff]

private theorem flatten_counts (z : ℕ) (f : ℕ → ℕ) :
    (List.range z).flatMap (fun i => List.replicate (f i) true) =
      List.replicate (∑ i ∈ Finset.range z, f i) true := by
  induction z with
  | zero => simp
  | succ z ih => simp [List.range_succ, List.flatMap_append, ih, Finset.sum_range_succ]

@[simp] theorem eval_sumE (bound : Expr n) (body : Expr (n+1)) (ρ : Fin n → Word) :
    (sumE bound body).eval ρ = List.replicate (∑ i ∈ Finset.range (bound.eval ρ).length,
      (body.eval (Fin.cons (List.replicate i true) ρ)).length) true :=
  flatten_counts _ _

@[simp] theorem eval_mul (x y : Expr n) (ρ : Fin n → Word) :
    (mul x y).eval ρ = List.replicate ((x.eval ρ).length * (y.eval ρ).length) true := by
  simp [mul]

private theorem count_after (a b : ℕ) :
    (∑ i ∈ Finset.range a, (if i < b then 0 else 1 : ℕ)) = a - b := by
  induction a with
  | zero => simp
  | succ a ih => rw [Finset.sum_range_succ, ih]; split <;> omega

@[simp] theorem eval_sub (x y : Expr n) (ρ : Fin n → Word) :
    (sub x y).eval ρ = List.replicate ((x.eval ρ).length - (y.eval ρ).length) true := by
  rw [sub, eval_sumE, ← count_after]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  simp only [Expr.eval, eval_ltE, eval_liftE, Fin.cons_zero, List.length_replicate, List.headD_cons]
  split <;> simp_all

@[simp] theorem eval_pow (x : Expr n) (k : ℕ) (ρ : Fin n → Word) :
    (pow x k).eval ρ = List.replicate ((x.eval ρ).length ^ k) true := by
  induction k with
  | zero => simp [pow]
  | succ k ih => simp [pow, ih, pow_succ]

end Sudoku.Frontier.DigitWireArithmetic
