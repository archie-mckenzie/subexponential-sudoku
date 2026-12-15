import Sudoku.Digits.Encoding.EncodingSudoku
import Sudoku.SudokuInputIndices

/-! Arithmetic row, column and block comparisons for numbered cells. -/
namespace Sudoku.Frontier.DigitWireDomain

open InputIndices

def peer (b c d : ℕ) : Prop :=
  c ≠ d ∧ (c / b^2 = d / b^2 ∨ c % b^2 = d % b^2 ∨
    (c / b^2 / b = d / b^2 / b ∧ c % b^2 / b = d % b^2 / b))

instance (b c d : ℕ) : Decidable (peer b c d) := by unfold peer; infer_instance

private theorem cell_row {b : ℕ} (c : Cell b) :
    (cellEquiv b c).val / b^2 = (coordEquiv b c.1).val := by
  have hb : 0 < b^2 := (coordEquiv b c.2).pos
  rw [cellEquiv_val, Nat.add_mul_div_left _ _ hb, Nat.div_eq_of_lt (coordEquiv b c.2).isLt,
    Nat.zero_add]

private theorem cell_col {b : ℕ} (c : Cell b) :
    (cellEquiv b c).val % b^2 = (coordEquiv b c.2).val := by
  rw [cellEquiv_val, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (coordEquiv b c.2).isLt]

private theorem coord_outer {b : ℕ} (r : Coord b) :
    (coordEquiv b r).val / b = r.1.val := by
  rw [coordEquiv_val, Nat.add_mul_div_left _ _ r.2.pos, Nat.div_eq_of_lt r.2.isLt, Nat.zero_add]

theorem peer_cellEquiv {b : ℕ} (c d : Cell b) :
    peer b (cellEquiv b c).val (cellEquiv b d).val ↔ Domains.Peer c d := by
  have distinct : (cellEquiv b c).val ≠ (cellEquiv b d).val ↔ c ≠ d :=
    not_congr (Fin.val_inj.trans (cellEquiv b).injective.eq_iff)
  simp only [peer, Domains.Peer, distinct, cell_row, cell_col, coord_outer, Fin.val_inj,
    Equiv.apply_eq_iff_eq, blockOf, Prod.mk.injEq]

end Sudoku.Frontier.DigitWireDomain
