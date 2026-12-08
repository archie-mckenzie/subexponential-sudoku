import Sudoku.Digits.MaskCNF.DomainRank
import Sudoku.FinMaskSelection
import Sudoku.SudokuInputIndices

/-! Count all enabled placements by first counting the symbols in each cell. -/

namespace Sudoku.Frontier.DigitWireDomain

private theorem filter_length_eq_sum (f : ℕ → Bool) (n : ℕ) :
    ((List.range n).filter f).length = ∑ i : Fin n, if f i.val then 1 else 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.filter_append, List.length_append, Fin.sum_univ_castSucc, ih]
    by_cases h : f n <;> simp [h]

/-- Enumerating cells, then enabled symbols, counts each true bit of the
decoded candidate mask exactly once in its arithmetic candidate position. -/
theorem sum_degree (b : ℕ) (bits : List Bool) (hlen : bits.length = b^6) :
    (∑ c : Fin (b^4), degree b bits c.val) = (FinMaskSelection.decode (b^6) bits).card := by
  classical
  let e : Fin (b^4) × Fin (b^2) ≃ Fin (b^6) :=
    finProdFinEquiv.trans (finCongr (by ring))
  let digit (j : Fin (b^6)) : ℕ := if j ∈ FinMaskSelection.decode (b^6) bits then 1 else 0
  have hbit (c : Fin (b^4)) (s : Fin (b^2)) :
      (if enabled b bits c.val s.val then 1 else 0) = digit (e (c,s)) := by
    have hpos : (e (c,s)).val = s.val + b^2*c.val := rfl
    have hl : (e (c,s)).val < bits.length := (e (c,s)).isLt.trans_le hlen.ge
    have heq : enabled b bits c.val s.val = true ↔ e (c,s) ∈ FinMaskSelection.decode (b^6) bits := by
      rw [FinMaskSelection.mem_decode, RecoveryProgramMask.mem_selected_at _ _ hl]
      simp only [enabled, ← hpos, List.getElem?_eq_getElem hl, Option.getD_some]
    simp only [digit, heq]
  calc
    _ = ∑ c : Fin (b^4), ∑ s : Fin (b^2), digit (e (c,s)) := by
      apply Finset.sum_congr rfl
      intro c _
      change ((List.range (b^2)).filter (enabled b bits c.val)).length = _
      rw [filter_length_eq_sum]
      exact Finset.sum_congr rfl fun s _ => hbit c s
    _ = ∑ p : Fin (b^4) × Fin (b^2), digit (e p) := (Fintype.sum_prod_type (fun p : Fin (b^4) × Fin (b^2) => digit (e p))).symm
    _ = ∑ j : Fin (b^6), digit j := e.sum_comp digit
    _ = _ := (Finset.card_eq_sum_ite (Finset.subset_univ _)).symm

end Sudoku.Frontier.DigitWireDomain
