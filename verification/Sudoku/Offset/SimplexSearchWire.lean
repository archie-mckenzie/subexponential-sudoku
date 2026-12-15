import Sudoku.SudokuBoardEncoding
import Sudoku.RecoveryProgramSudoku

/-! One-hot serialization of a completed grid in native candidate order. -/
namespace Sudoku.Frontier.SimplexSearchWire
open InputIndices RecoveryProgramSudoku OAI.Algorithms.SubexponentialSAT
variable {b : ℕ}

/-- The bits are the graph of the returned filling. -/
def mask (f : Completion b) : List Bool := List.ofFn fun i : Fin (b^6) =>
  let a := (candidateEquiv b).symm i
  decide (f a.1 = a.2)

theorem represents (board : Board b) (f : Completion b) (hf : IsSolution board f) :
    RepresentsSolution board (mask f) := by
  let idx := indexSet (b^6) (RecoveryProgramMask.selected (mask f))
  have mem (a : Candidate b) : candidateEquiv b a ∈ idx ↔ f a.1 = a.2 := by
    have hi : (candidateEquiv b a).val < (mask f).length := by
      simpa only [mask, List.length_ofFn] using (candidateEquiv b a).isLt
    rw [mem_indexSet, RecoveryProgramMask.mem_selected_at _ _ hi]
    simp only [mask, List.getElem_ofFn, Fin.eta, Equiv.symm_apply_apply, decide_eq_true_eq]
  have image : idx.image (candidateEquiv b).symm = candidateSet f := by
    ext a
    rw [mem_candidateSet, ← mem]
    constructor
    · rintro h
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp h
      simpa using hi
    · exact fun h => Finset.mem_image.mpr ⟨_, h, (candidateEquiv b).symm_apply_apply a⟩
  refine ⟨by simp [mask], (indexedSmallCover_iff board idx).mpr ?_⟩
  rw [image]
  exact (SetCoverReduction.isExactCover_iff_smallCover board _).mp
    ((candidateSet_isExactCover_iff board _).mpr hf)

end Sudoku.Frontier.SimplexSearchWire
