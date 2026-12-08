import Sudoku.Digits.MaskCNF.Number
import Sudoku.Digits.MaskCNF.Code
import Sudoku.Digits.Encoding.EncodingDigits

/-! Numeric clause codes for a pair of fixed-digit cell choices. The
least-significant digit has index zero, as in Mathlib's finite function rank. -/

namespace Sudoku.Frontier.DigitWireMembershipPairs

open OAI.Algorithms.SubexponentialSAT

def digit (r t g : ℕ) : ℕ := t / r ^ g % r

theorem digit_unrank {r k : ℕ} (t : Fin (r ^ k)) (g : Fin k) :
    ((finFunctionFinEquiv.symm t) g).val = digit r t.val g.val := rfl

theorem digit_rank {r k : ℕ} (w : Fin k → Fin r) (g : Fin k) :
    digit r (finFunctionFinEquiv w).val g.val = (w g).val := by
  rw [← digit_unrank (finFunctionFinEquiv w) g, Equiv.symm_apply_apply]

def negCodes (k : ℕ) (r : ℕ → ℕ) (i t : ℕ) : List ℕ :=
  (List.range k).map fun g => 2 * DigitWireMembershipNumber.sel k r i g (digit (r i) t g)

def pairCodes (k : ℕ) (r : ℕ → ℕ) (i ti j tj : ℕ) : List ℕ :=
  negCodes k r i ti ++ negCodes k r j tj

abbrev CellRad (N : ℕ) (r : ℕ → ℕ) (i : Fin N) := r i.val

theorem negCodes_eq {k N : ℕ} (r : ℕ → ℕ) (p : Digits.Entry k (CellRad N r)) :
    (negCodes k r p.1.val (finFunctionFinEquiv p.2).val).toFinset =
      DigitWireMembershipRails.codeSet (fun v => (DigitWireMembershipNumber.index k r v).val)
        (Digits.negClause k (CellRad N r) p) := by
  ext z
  simp only [negCodes, List.mem_toFinset, List.mem_map, List.mem_range,
    DigitWireMembershipRails.codeSet, Digits.negClause, Finset.mem_image,
    Finset.mem_univ, true_and]
  constructor
  · rintro ⟨g, hg, rfl⟩
    let j : Fin k := ⟨g, hg⟩
    refine ⟨_, ⟨j, rfl⟩, ?_⟩
    change 2 * (DigitWireMembershipNumber.index k r (N := N)
      ⟨p.1,j,Sum.inl (p.2 j)⟩).val + 0 = _
    rw [DigitWireMembershipNumber.index_sel, Nat.add_zero, ← digit_rank p.2 j]
  · rintro ⟨_, ⟨g, rfl⟩, rfl⟩
    refine ⟨g.val, g.isLt, ?_⟩
    change _ = 2 * (DigitWireMembershipNumber.index k r (N := N)
      ⟨p.1,g,Sum.inl (p.2 g)⟩).val + 0
    rw [DigitWireMembershipNumber.index_sel, Nat.add_zero, ← digit_rank p.2 g]

theorem pairCodes_eq {k N : ℕ} (r : ℕ → ℕ) (p q : Digits.Entry k (CellRad N r)) :
    (pairCodes k r p.1.val (finFunctionFinEquiv p.2).val
      q.1.val (finFunctionFinEquiv q.2).val).toFinset =
      DigitWireMembershipRails.codeSet (fun v => (DigitWireMembershipNumber.index k r v).val)
        (Digits.pairClause k (CellRad N r) p q) := by
  rw [pairCodes, List.toFinset_append, negCodes_eq r p, negCodes_eq r q]
  simp only [Digits.pairClause, DigitWireMembershipRails.codeSet, Finset.image_union]

/-- Concrete codes after the typed digit formula has been renamed and numbered. -/
theorem pairCodes_eq_renamed {k N : ℕ} (r : ℕ → ℕ) (p q : Digits.Entry k (CellRad N r)) :
    (pairCodes k r p.1.val (finFunctionFinEquiv p.2).val
      q.1.val (finFunctionFinEquiv q.2).val).toFinset =
      (SparseCoverCNF.renameClause (DigitWireMembershipNumber.index k r)
        (Digits.pairClause k (CellRad N r) p q)).image Encoding.literalCode := by
  rw [pairCodes_eq]
  simp only [SparseCoverCNF.renameClause, Finset.image_image]
  rfl

end Sudoku.Frontier.DigitWireMembershipPairs
