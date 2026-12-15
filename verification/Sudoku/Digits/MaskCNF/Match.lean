import Sudoku.Digits.Compiler.Language

/-! Bounded search and extensional comparisons of indexed predicate words. -/
namespace Sudoku.Frontier.DigitWireMembershipMatch

open DigitWireLang

variable {n : ℕ}

/-- Emit a pulse for each successful test and read whether any pulse exists. -/
def existsE (bound : Expr n) (body : Expr (n+1)) : Expr n :=
  .ifHead (.tab bound (.ifHead body (.lit [true]) (.lit []))) (.lit [true]) (.lit [false])

private theorem pulses (l : List ℕ) (p : ℕ → Bool) :
    (l.flatMap (fun i => if p i then [true] else [])).headD false = l.any p := by
  induction l with
  | nil => rfl
  | cons a l ih => cases h : p a <;> simp [List.flatMap_cons, h] at ih ⊢; exact ih

theorem eval_existsE (bound : Expr n) (body : Expr (n+1)) (v : Fin n → Word) :
    (existsE bound body).eval v = [(List.range (bound.eval v).length).any
      (fun j => (body.eval (Fin.cons (List.replicate j true) v)).headD false)] := by
  let p := fun j => (body.eval (Fin.cons (List.replicate j true) v)).headD false
  let l := List.range (bound.eval v).length
  change (if (l.flatMap (fun j => if p j then [true] else [])).headD false then [true] else [false]) = [l.any p]
  simp only [pulses]
  cases l.any p <;> rfl

@[simp] theorem eval_existsE_true (bound : Expr n) (body : Expr (n+1)) (v : Fin n → Word) :
    (existsE bound body).eval v = [true] ↔ ∃ j < (bound.eval v).length,
      (body.eval (Fin.cons (List.replicate j true) v)).headD false = true := by
  simp [eval_existsE, List.any_eq_true]

@[simp] theorem head_existsE_true (bound : Expr n) (body : Expr (n+1)) (v : Fin n → Word) :
    ((existsE bound body).eval v).headD false = true ↔ ∃ j < (bound.eval v).length,
      (body.eval (Fin.cons (List.replicate j true) v)).headD false = true := by
  simp [eval_existsE, List.any_eq_true]

private def different (left right : Expr n) : Expr n :=
  .ifHead left (.ifHead right (.lit [false]) (.lit [true]))
    (.ifHead right (.lit [true]) (.lit [false]))

private theorem eval_different (left right : Expr n) (v : Fin n → Word) :
    (different left right).eval v = [decide ((left.eval v).headD false ≠ (right.eval v).headD false)] := by
  cases hl : (left.eval v).headD false <;> cases hr : (right.eval v).headD false <;>
    simp only [different, Expr.eval, hl, hr] <;> decide

/-- All indexed predicate values below the length bound agree. -/
def sameE (limit : Expr n) (left right : Expr (n+1)) : Expr n :=
  .ifHead (existsE limit (different left right)) (.lit [false]) (.lit [true])

theorem eval_sameE (limit : Expr n) (left right : Expr (n+1)) (v : Fin n → Word) :
    (sameE limit left right).eval v = [!((existsE limit (different left right)).eval v).headD false] := by
  cases h : ((existsE limit (different left right)).eval v).headD false <;>
    simp only [sameE, Expr.eval, h] <;> decide

@[simp] theorem eval_sameE_true (limit : Expr n) (left right : Expr (n+1)) (v : Fin n → Word) :
    (sameE limit left right).eval v = [true] ↔ ∀ j < (limit.eval v).length,
      (left.eval (Fin.cons (List.replicate j true) v)).headD false =
      (right.eval (Fin.cons (List.replicate j true) v)).headD false := by
  rw [eval_sameE]
  simp only [List.cons.injEq, and_true, Bool.not_eq_true']
  rw [← Bool.not_eq_true, head_existsE_true]
  simp [eval_different]

@[simp] theorem head_sameE_true (limit : Expr n) (left right : Expr (n+1)) (v : Fin n → Word) :
    ((sameE limit left right).eval v).headD false = true ↔ ∀ j < (limit.eval v).length,
      (left.eval (Fin.cons (List.replicate j true) v)).headD false =
      (right.eval (Fin.cons (List.replicate j true) v)).headD false := by
  rw [← eval_sameE_true]
  simp [eval_sameE]

end Sudoku.Frontier.DigitWireMembershipMatch
