import Sudoku.Digits.Recovery.RecoveryBackend
import Sudoku.Digits.Encoding.EncodingSudoku

/-! A global retained-candidate mask is a Sudoku board with unrestricted clues
and a binary availability test for each placement, including masks produced by
solution-recovery queries. -/

namespace Sudoku.Frontier.DigitWireDomain

open InputIndices RecoveryBackend

def blank (b : ℕ) : Board b := fun _ => none

def placementBit (b : ℕ) (bits : List Bool) (e : Candidate b) : Bool :=
  bits[(candidateEquiv b e).val]?.getD false

theorem wire_placementBit (b : ℕ) (bits : List Bool) (hlen : bits.length = b^6) :
    wire (blank b) (placementBit b bits) = bits := by
  apply List.ext_getElem
  · simpa using hlen.symm
  · intro i hi hj
    simp only [RecoveryBackend.wire, List.getElem_ofFn, allowed, blank, Bool.true_and, placementBit,
      Equiv.apply_symm_apply, List.getElem?_eq_getElem hj, Option.getD_some]

theorem placements_iff_cover (b : ℕ) (bits : List Bool) (hlen : bits.length = b^6) :
    (∃ f : Completion b, (∀ c, placementBit b bits (c, f c) = true) ∧
      ∀ c d, Domains.Peer c d → f c ≠ f d) ↔
      SudokuContainerFormulas.BoundedCover b (FinMaskSelection.decode (b^6) bits) := by
  have h := RecoveryBackend.answer_correct (blank b) (placementBit b bits)
  rw [RecoveryBackend.answer, wire_placementBit b bits hlen, NativeSudokuDecision.answer_eq_true] at h
  rw [h]
  simp only [Feasible, Domains.isSolution_iff_peer, blank, reduceCtorEq, false_implies,
    implies_true, true_and]
  exact exists_congr (fun _ => and_comm)

end Sudoku.Frontier.DigitWireDomain
