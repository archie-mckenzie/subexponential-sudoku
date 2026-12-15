import Sudoku.Digits.Bounds.LeafRateDigitsSudoku
import Sudoku.SudokuContainerFormulas

/-! Translate a retained global placement mask to the domain of a digit leaf.
The translation uses the same ascending candidate ranks as the original
Sudoku formula serializer. -/

namespace Sudoku.Frontier.LeafRateDigitDecode

open OAI.Algorithms.SubexponentialSAT

variable {b : ℕ}

private def edgeOf (b : ℕ) (i : Fin (b ^ 6)) : Finset (Requirement b) :=
  candidateEdge ((InputIndices.candidateEquiv b).symm i)

private theorem edgeOf_injective (b : ℕ) : Function.Injective (edgeOf b) :=
  SetCoverReduction.candidateEdge_injective.comp (InputIndices.candidateEquiv b).symm.injective

def leaf (C : Finset (Fin (b^6))) : EncodingLeaf.Leaf b :=
  C.image (edgeOf b)

theorem card_leaf (C : Finset (Fin (b^6))) : (leaf C).card = C.card := by
  exact Finset.card_image_of_injective _ (edgeOf_injective b)

theorem card_leaf_le (C : Finset (Fin (b^6))) : (leaf C).card ≤ C.card :=
  (card_leaf C).le

theorem subset_setFamily (board : Board b) (C : Finset (Fin (b^6)))
    (hC : C ⊆ InputIndices.initialAvailable board) :
    leaf C ⊆ SetCoverReduction.setFamily board := by
  rw [← InputIndices.initialAvailable_image board]
  exact Finset.image_subset_image hC

private theorem boundedCover_iff {b : ℕ} (s : Finset (Fin (b ^ 6))) :
    (∃ chosen ⊆ s.image (edgeOf b), chosen.card ≤ b ^ 4 ∧
      ∀ u : Requirement b, ∃ edge ∈ chosen, u ∈ edge) ↔
    (∃ chosen ⊆ s, chosen.card ≤ b ^ 4 ∧
      ∀ u : Fin (4 * b ^ 4), ∃ i ∈ chosen, u ∈ InputIndices.indexedEdge b i) := by
  constructor
  · rintro ⟨chosen, hchosen, hcard, hcover⟩
    let ids := s.filter (fun i => edgeOf b i ∈ chosen)
    have himage : ids.image (edgeOf b) = chosen := by
      ext edge
      constructor
      · intro he
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp he
        exact (Finset.mem_filter.mp hi).2
      · intro he
        obtain ⟨i, hi, hie⟩ := Finset.mem_image.mp (hchosen he)
        refine Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨hi, ?_⟩, hie⟩
        simpa [hie] using he
    refine ⟨ids, Finset.filter_subset _ _, ?_, ?_⟩
    · have h := Finset.card_image_of_injective ids (edgeOf_injective b)
      rw [himage] at h
      omega
    · intro u
      obtain ⟨v, rfl⟩ := (InputIndices.requirementEquiv b).surjective u
      obtain ⟨edge, he, hv⟩ := hcover v
      rw [← himage] at he
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp he
      exact ⟨i, hi, (InputIndices.mem_indexedEdge v i).mpr hv⟩
  · rintro ⟨chosen, hchosen, hcard, hcover⟩
    refine ⟨chosen.image (edgeOf b), Finset.image_subset_image hchosen, ?_, ?_⟩
    · simpa only [Finset.card_image_of_injective _ (edgeOf_injective b)] using hcard
    · intro u
      obtain ⟨i, hi, hu⟩ := hcover (InputIndices.requirementEquiv b u)
      exact ⟨edgeOf b i, Finset.mem_image.mpr ⟨i, hi, rfl⟩,
        (InputIndices.mem_indexedEdge u i).mp hu⟩

/-- For every clue-compatible container, the decoded digit leaf accepts
exactly when that set of native placement indices contains a budgeted cover. -/
theorem satisfiable_iff_cover (k : ℕ) (hk : 0 < k) (board : Board b) (C : Finset (Fin (b^6)))
    (hC : C ⊆ InputIndices.initialAvailable board) :
    SAT.Satisfiable (LeafRateDigitsSudoku.formula k (leaf C)) ↔
      SudokuContainerFormulas.BoundedCover b C :=
  (LeafRateDigitsSudoku.satisfiable_iff k hk board (leaf C) (subset_setFamily board C hC)).trans
    ((SparseCoverApplication.boundedCover_iff_restrictedSolution board (leaf C)
      (subset_setFamily board C hC)).symm.trans (boundedCover_iff C))

end Sudoku.Frontier.LeafRateDigitDecode
