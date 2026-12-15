import Sudoku.Digits.Wire.Arithmetic

/-! Counting and selecting bits by rank in a bounded interval. The sentinel
for an absent rank is the length of the interval. -/
namespace Sudoku.Frontier.PolySelect

open DigitWireLang

variable {n : ℕ}

def countBelow (bound : Expr n) (pred : Expr (n+1)) : Expr n :=
  .tab bound (.ifHead pred (.lit [true]) (.lit []))

def existsBelow (bound : Expr n) (pred : Expr (n+1)) : Expr n :=
  .ifHead (countBelow bound pred) (.lit [true]) (.lit [false])

private theorem flatMap_indicator {α : Type*} (xs : List α) (p : α → Bool) :
    (xs.flatMap fun a => if p a then [true] else []) =
      List.replicate (xs.filter p).length true := by
  induction xs with
  | nil => rfl
  | cons a xs ih => cases h : p a <;> simp [h, ih, List.replicate_succ]

theorem eval_countBelow (bound : Expr n) (pred : Expr (n+1)) (v : Fin n → Word) :
    (countBelow bound pred).eval v =
      List.replicate (((List.range (bound.eval v).length).filter fun i =>
        (pred.eval (Fin.cons (List.replicate i true) v)).headD false).length) true := by
  exact flatMap_indicator _ _

private theorem exists_indicator {α : Type*} (xs : List α) (p : α → Bool) :
    (List.replicate (xs.filter p).length true).headD false = xs.any p := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases hx : p x with
    | false => simpa [hx] using ih
    | true => simp [hx, List.replicate_succ]

theorem eval_existsBelow (bound : Expr n) (pred : Expr (n+1)) (v : Fin n → Word) :
    (existsBelow bound pred).eval v =
      [(List.range (bound.eval v).length).any fun i =>
        (pred.eval (Fin.cons (List.replicate i true) v)).headD false] := by
  simp only [existsBelow, Expr.eval, eval_countBelow, exists_indicator]
  split <;> simp_all

private def accepted (p : ℕ → Bool) (B : ℕ) : List ℕ := (List.range B).filter p

private theorem accepted_succ (p : ℕ → Bool) (B : ℕ) :
    accepted p (B+1) = accepted p B ++ if p B then [B] else [] := by
  simp only [accepted, List.range_succ, List.filter_append]
  cases h : p B <;> simp [h]

/-- Count the positions at which the requested rank has not yet occurred.
This count is the accepted position at the given rank, or the bound itself. -/
private theorem count_prefix_eq_select (p : ℕ → Bool) (R B : ℕ) :
    ((List.range B).filter fun j => decide ((accepted p (j+1)).length ≤ R)).length =
      ((accepted p B)[R]?).getD B := by
  induction B with
  | zero => simp [accepted]
  | succ B ih =>
    rw [List.range_succ, List.filter_append, List.length_append, ih, accepted_succ p B]
    by_cases h : R < (accepted p B).length
    · cases hp : p B <;> simp [hp, h, accepted_succ, getElem?_pos, List.getElem?_append_left,
                               show ¬ (accepted p B).length ≤ R by omega,
                               show ¬ (accepted p B).length + 1 ≤ R by omega]
    · have hle : (accepted p B).length ≤ R := by omega
      rw [List.getElem?_eq_none hle]
      cases hp : p B with
      | false => simp [hp, h, hle, accepted_succ]
      | true =>
        by_cases heq : (accepted p B).length = R
        · subst R
          simp [hp, accepted_succ]
        · have hlt : (accepted p B).length + 1 ≤ R := by omega
          have hout : ((accepted p B) ++ [B])[R]? = none :=
            List.getElem?_eq_none (by simp; omega)
          simp [hp, hout, hlt, accepted_succ]

open DigitWireArithmetic

/-- Reindex an existing predicate below an outer iteration variable. -/
private def innerPred (p : Expr (n+1)) : Expr ((n+1)+1) :=
  renameE (Fin.cases 0 fun i : Fin n => i.succ.succ) p

private theorem eval_innerPred (p : Expr (n+1)) (x y : Word) (v : Fin n → Word) :
    (innerPred p).eval (Fin.cons x (Fin.cons y v)) = p.eval (Fin.cons x v) := by
  unfold innerPred
  rw [eval_renameE]
  apply congrArg p.eval
  funext i
  refine Fin.cases ?_ (fun j => ?_) i <;> simp

/-- Return the position of the zero-based accepted rank, with the upper bound
as the sentinel. All arithmetic is expressed by bounded unary words. -/
def selectBelow (bound : Expr n) (pred : Expr (n+1)) (rank : Expr n) : Expr n :=
  countBelow bound (leE
    (countBelow (.cat (.arg 0) (.lit [true])) (innerPred pred))
    (liftE rank))

theorem eval_selectBelow (bound : Expr n) (pred : Expr (n+1)) (rank : Expr n)
    (v : Fin n → Word) :
    (selectBelow bound pred rank).eval v = List.replicate
      ((((List.range (bound.eval v).length).filter fun i =>
        (pred.eval (Fin.cons (List.replicate i true) v)).headD false)[(rank.eval v).length]?).getD
        (bound.eval v).length) true := by
  simp only [selectBelow, eval_countBelow, eval_leE, eval_liftE, eval_innerPred,
    Expr.eval, Fin.cons_zero, List.length_append, List.length_replicate,
    List.length_cons, List.length_nil, Nat.zero_add, List.headD_cons]
  apply congrArg (List.replicate · true)
  exact count_prefix_eq_select _ _ _

end Sudoku.Frontier.PolySelect
