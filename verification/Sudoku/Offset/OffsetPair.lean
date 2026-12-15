import Sudoku.Offset.OffsetCode
import Sudoku.Digits.Wire.Arithmetic
import Sudoku.Digits.MaskCNF.Match

/-! Frame two binary words by writing the length of the first word in
terminated unary. Every projection and comparison is a fixed expression
in the language compiled to Boolean stack programs. -/
namespace Sudoku.Frontier.Offset
open DigitWireLang DigitWireArithmetic DigitWireMembershipMatch

def pair (x y : Bits) : Bits := List.replicate x.length true ++ [false] ++ x ++ y

@[simp] theorem pair_length (x y : Bits) :
    (pair x y).length = x.length + 1 + x.length + y.length := by
  simp [pair]
  omega

private def widthExpr : Expr 1 :=
  sumE (.arg 0)
    (.ifHead (sameE (add (.arg 0) (num 1))
      (.atBit (liftE (liftE (.arg 0))) (.arg 0)) (boolE true)) (num 1) (num 0))

private theorem first_false (x y : Bits) (i : ℕ) :
    (∀ j < i + 1, (pair x y)[j]?.getD false = true) ↔ i < x.length := by
  constructor
  · intro h
    by_contra! he
    have hz := h x.length (by omega)
    simp [pair, List.append_assoc] at hz
  · intro hi j hj
    have h : j < (List.replicate x.length true).length := by simp; omega
    simp [pair, List.append_assoc, List.getElem?_append_left h,
      show j < x.length by omega]

private theorem width_eval (x y : Bits) :
    widthExpr.eval (fun _ => pair x y) = List.replicate x.length true := by
  rw [widthExpr, eval_sumE]
  congr 1
  simp only [Expr.eval, head_sameE_true, eval_add, eval_num, eval_boolE,
    Fin.cons_zero, List.length_replicate, List.headD_cons, eval_liftE, first_false]
  simp only [apply_ite List.length, List.length_replicate, Finset.sum_boole]
  have e : (Finset.range (pair x y).length).filter (fun i => i < x.length) =
      Finset.range x.length := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range, pair_length]
    omega
  simp only [e, Finset.card_range, Nat.cast_id]

private def sliceExpr (offset count : Expr 1) : Expr 1 :=
  .tab count (.atBit (liftE (.arg 0)) (add (liftE offset) (.arg 0)))

private theorem slice_eval (p x y : Bits) (offset count : Expr 1)
    (a : (offset.eval (fun _ => p ++ x ++ y)).length = p.length)
    (n : (count.eval (fun _ => p ++ x ++ y)).length = x.length) :
    (sliceExpr offset count).eval (fun _ => p ++ x ++ y) = x := by
  simp only [sliceExpr, Expr.eval, eval_liftE, eval_add, a, n, Fin.cons_zero,
    List.length_replicate, ← List.map_eq_flatMap]
  apply List.ext_getElem (by simp)
  intro i hi hj
  simp only [List.getElem_map, List.getElem_range, List.append_assoc,
    List.getElem?_append_right (Nat.le_add_right p.length i), Nat.add_sub_cancel_left,
    List.getElem?_append_left hj, List.getElem?_eq_getElem hj, Option.getD_some]

def fstExpr : Expr 1 := sliceExpr (add widthExpr (num 1)) widthExpr

private def secondStart : Expr 1 := add (add widthExpr (num 1)) widthExpr

def sndExpr : Expr 1 := sliceExpr secondStart (sub (.arg 0) secondStart)

@[simp] theorem fst_eval (x y : Bits) : fstExpr.eval (fun _ => pair x y) = x := by
  apply slice_eval (List.replicate x.length true ++ [false]) x y
  · change ((add widthExpr (num 1)).eval (fun _ => pair x y)).length = _
    simp [width_eval]
  · change (widthExpr.eval (fun _ => pair x y)).length = _
    simp [width_eval]

@[simp] theorem snd_eval (x y : Bits) : sndExpr.eval (fun _ => pair x y) = y := by
  let p := List.replicate x.length true ++ [false] ++ x
  have h : (secondStart.eval (fun _ => pair x y)).length = p.length := by
    simp [secondStart, width_eval, p]
    omega
  have j := slice_eval p y [] secondStart (sub (.arg 0) secondStart)
  simp only [List.append_nil] at j
  apply j h
  change ((sub (.arg 0) secondStart).eval (fun _ => pair x y)).length = _
  simp only [eval_sub, Expr.eval, List.length_replicate, h, pair_length]
  simp only [p, List.length_append, List.length_replicate, List.length_cons, List.length_nil]
  omega

def eqExpr : Expr 1 :=
  andE (eqE fstExpr sndExpr)
    (sameE fstExpr (.atBit (liftE fstExpr) (.arg 0)) (.atBit (liftE sndExpr) (.arg 0)))

@[simp] theorem eq_eval (x y : Bits) :
    eqExpr.eval (fun _ => pair x y) = [decide (x = y)] := by
  rw [eqExpr, eval_andE]
  congr 1
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true, eval_eqE, fst_eval, snd_eval, List.headD_cons, head_sameE_true,
    Expr.eval, eval_liftE, Fin.cons_zero, List.length_replicate, decide_eq_true_eq]
  constructor
  · rintro ⟨hlen, he⟩
    apply List.ext_getElem hlen
    intro i hi hj
    simpa only [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj, Option.getD_some]
      using he i hi
  · rintro rfl
    simp

end Sudoku.Frontier.Offset
