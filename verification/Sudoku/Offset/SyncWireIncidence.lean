import Sudoku.Digits.Wire.AdvancedArithmetic
import Sudoku.SudokuStaticFamily

/-! Arithmetic incidence lookup for a retained-mask bit. The placement and
requirement indices use the same numbering as the raw Sudoku frontend. -/

namespace Sudoku.Frontier.SyncWire

open InputIndices DigitWireLang DigitWireArithmetic DigitWireAdvancedArithmetic

/-- Test the four requirement addresses of an arithmetic placement index. -/
def incident (b u p : ℕ) : Bool :=
  let q := b^2
  let c := p / q
  let s := p % q
  let r := c / q
  let t := c % q
  let h := t / b + b * (r / b)
  decide (u = c) || (decide (u = b^4 + (s + q*r)) ||
    (decide (u = 2*b^4 + (s + q*t)) || decide (u = 3*b^4 + (s + q*h))))

private theorem unpack_hi {n : ℕ} (lo : Fin n) (hi : ℕ) :
    (lo.val + n * hi) / n = hi := by
  rw [Nat.add_mul_div_left _ _ lo.pos, Nat.div_eq_of_lt lo.isLt, Nat.zero_add]

private theorem unpack_lo {n : ℕ} (lo : Fin n) (hi : ℕ) :
    (lo.val + n * hi) % n = lo.val := by
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt lo.isLt]

theorem incident_iff {b : ℕ} (u : Fin (4 * b ^ 4)) (p : Fin (b ^ 6)) :
    incident b u.val p.val = true ↔ u ∈ indexedEdge b p := by
  obtain ⟨e, rfl⟩ := (candidateEquiv b).surjective p
  have hc : (candidateEquiv b e).val / b^2 = (cellEquiv b e.1).val :=
    unpack_hi (coordEquiv b e.2) _
  have hs : (candidateEquiv b e).val % b^2 = (coordEquiv b e.2).val :=
    unpack_lo (coordEquiv b e.2) _
  have hr : (cellEquiv b e.1).val / b^2 = (coordEquiv b e.1.1).val :=
    unpack_hi (coordEquiv b e.1.2) _
  have ht : (cellEquiv b e.1).val % b^2 = (coordEquiv b e.1.2).val :=
    unpack_lo (coordEquiv b e.1.2) _
  have ho (j : Coord b) : (coordEquiv b j).val / b = j.1.val := unpack_hi j.2 _
  simp only [indexedEdge, Equiv.symm_apply_apply, List.mem_toFinset, scope,
    List.mem_cons, List.not_mem_nil, or_false, ← Fin.val_inj]
  simp only [incident, Bool.or_eq_true, decide_eq_true_eq, hc, hs, hr, ht, ho,
    requirementEquiv_cell_val, requirementEquiv_row_val, requirementEquiv_col_val,
    requirementEquiv_block_val]
  rfl

/-- The bounded-word expression computes exactly the same four comparisons. -/
def incidentE {n : ℕ} (b u p : Expr n) : Expr n :=
  let q := pow b 2
  let nreq := pow b 4
  let c := divE p q
  let s := modE p q
  let r := divE c q
  let t := modE c q
  let h := add (divE t b) (mul b (divE r b))
  let addr (tag a : Expr n) := add (mul tag nreq) (add s (mul q a))
  orE (eqE u c) (orE (eqE u (add nreq (add s (mul q r))))
    (orE (eqE u (addr (num 2) t)) (eqE u (addr (num 3) h))))

@[simp] theorem eval_incidentE {n : ℕ} (b u p : Expr n) (v : Fin n → Word) :
    (incidentE b u p).eval v =
      [incident (b.eval v).length (u.eval v).length (p.eval v).length] := by
  simp only [incidentE, incident, eval_orE, eval_eqE, eval_add, eval_mul, eval_pow,
    eval_num, divE_eval, modE_eval, List.length_replicate, List.headD_cons]

end Sudoku.Frontier.SyncWire
