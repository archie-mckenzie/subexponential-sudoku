import Sudoku.Offset.SimplexSearchWire
import Sudoku.Offset.MachineSolverComparison

/-! A successful tape is exactly the one-hot encoding of a filling,
in the native arithmetic candidate order. -/
namespace Sudoku.Frontier.Offset
open OAI.Algorithms.SubexponentialSAT InputIndices RecoveryProgramSudoku

variable {b : ℕ}

theorem output_iff (board : Board b) (w : List Bool) :
    RepresentsSolution board w ↔ ∃ f : Completion b, IsSolution board f ∧ w = SimplexSearchWire.mask f := by
  refine ⟨fun h => ?_, ?_⟩
  · let idx := indexSet (b^6) (RecoveryProgramMask.selected w)
    let E := idx.image (candidateEquiv b).symm
    have he := SetCoverReduction.isExactCover_of_smallCover board E
      ((indexedSmallCover_iff board idx).mp h.2)
    let f := completionOfCover board E he
    have mem (i : Fin (b^6)) : i ∈ idx ↔ f ((candidateEquiv b).symm i).1 =
        ((candidateEquiv b).symm i).2 := by
      rw [← mem_candidateSet]
      unfold f
      rw [candidateSet_completionOfCover board E he]
      constructor
      · exact fun hi => Finset.mem_image_of_mem _ hi
      · intro hh
        obtain ⟨k,hk,eq⟩ := Finset.mem_image.mp hh
        exact (candidateEquiv b).symm.injective eq ▸ hk
    refine ⟨f, completionOfCover_isSolution board E he, ?_⟩
    apply List.ext_getElem (by simp [h.1,SimplexSearchWire.mask])
    intro i hi _
    let j : Fin (b^6) := ⟨i,hi.trans_eq h.1⟩
    have p := mem j
    rw [mem_indexSet, RecoveryProgramMask.mem_selected_at _ _ hi] at p
    apply Bool.eq_iff_iff.mpr
    simp only [SimplexSearchWire.mask, List.getElem_ofFn, decide_eq_true_eq]
    exact p
  · rintro ⟨f,hf,rfl⟩
    exact SimplexSearchWire.represents board f hf

end Sudoku.Frontier.Offset
