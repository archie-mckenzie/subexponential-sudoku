import Sudoku.SudokuInputIndices
import Sudoku.SetCoverReduction

/-! Exact finite semantics of the native global-position family interface. -/

namespace Sudoku.InputIndices

/-- Scope of one global arithmetic candidate rank. -/
def indexedEdge (b : ℕ) (i : Fin (b ^ 6)) : Finset (Fin (4 * b ^ 4)) :=
  (scope ((candidateEquiv b).symm i)).toFinset

@[simp] theorem indexedEdge_card (b : ℕ) (i : Fin (b ^ 6)) :
    (indexedEdge b i).card = 4 := by
  rw [indexedEdge, List.toFinset_card_of_nodup (scope_nodup _)]
  exact scope_length _

theorem indexedEdge_eq (b : ℕ) (i : Fin (b ^ 6)) :
    indexedEdge b i = (candidateEdge ((candidateEquiv b).symm i)).image
      (requirementEquiv b) := scope_toFinset _

@[simp] theorem mem_indexedEdge {b : ℕ} (u : Requirement b) (i : Fin (b ^ 6)) :
    requirementEquiv b u ∈ indexedEdge b i ↔ u ∈ candidateEdge ((candidateEquiv b).symm i) := by
  simp [indexedEdge]

/-- The initial availability set disables precisely the clue-incompatible
placements while leaving every global position in the static family. -/
def initialAvailable {b : ℕ} (board : Board b) : Finset (Fin (b ^ 6)) :=
  Finset.univ.filter fun i => allowed board ((candidateEquiv b).symm i) = true

@[simp] theorem mem_initialAvailable {b : ℕ} (board : Board b) (i : Fin (b ^ 6)) :
    i ∈ initialAvailable board ↔ Compatible board ((candidateEquiv b).symm i) := by
  simp [initialAvailable]

theorem allRecords_eq_indexedMasks (b : ℕ) :
    allRecords b = List.ofFn (fun i : Fin (b ^ 6) =>
      OAI.Algorithms.SubexponentialSAT.SqrtLog.Squarefree.encodeMask (indexedEdge b i)) := by
  rw [List.ofFn_eq_map]
  simp only [allRecords, allCandidates, List.map_map]
  apply List.map_congr_left
  intro i _
  change mask ((candidateEquiv b).symm i) = _
  rw [mask_eq_encodeMask, indexedEdge_eq]

theorem compatibilityMask_eq_indexedMask {b : ℕ} (board : Board b) :
    compatibilityMask board =
      OAI.Algorithms.SubexponentialSAT.SqrtLog.Squarefree.encodeMask (initialAvailable board) := by
  rw [OAI.Algorithms.SubexponentialSAT.SqrtLog.Squarefree.encodeMask, List.ofFn_eq_map]
  simp only [compatibilityMask, allCandidates, List.map_map]
  apply List.map_congr_left
  intro i _
  simp only [initialAvailable, Function.comp_apply, Finset.mem_filter,
    Finset.mem_univ, true_and, decide_eq_true_eq]
  cases allowed board ((candidateEquiv b).symm i) <;> rfl

/-- Removing the arithmetic rank labels recovers exactly the semantic family
from the original Sudoku-to-Set-Cover reduction. -/
theorem initialAvailable_image {b : ℕ} (board : Board b) :
    (initialAvailable board).image (fun i => candidateEdge ((candidateEquiv b).symm i)) =
      SetCoverReduction.setFamily board := by
  ext s
  simp only [Finset.mem_image, mem_initialAvailable, SetCoverReduction.setFamily,
    mem_compatibleCandidates]
  constructor
  · rintro ⟨i, hi, hs⟩
    exact ⟨(candidateEquiv b).symm i, hi, hs⟩
  · rintro ⟨e, he, hs⟩
    exact ⟨candidateEquiv b e, by simpa using he, by simpa using hs⟩

/-- Compact candidate order obtained by scanning the retained global bits.
This is the order used when original SAT variables are renumbered. -/
def rankCandidates {b : ℕ} (selected : Finset (Fin (b ^ 6))) : List (Candidate b) :=
  ((List.finRange (b ^ 6)).filter (fun i => decide (i ∈ selected))).map
    (candidateEquiv b).symm

theorem rankCandidates_nodup {b : ℕ} (selected : Finset (Fin (b ^ 6))) :
    (rankCandidates selected).Nodup :=
  ((List.nodup_finRange _).filter _).map (candidateEquiv b).symm.injective

@[simp] theorem mem_rankCandidates {b : ℕ} (selected : Finset (Fin (b ^ 6)))
    (e : Candidate b) : e ∈ rankCandidates selected ↔ candidateEquiv b e ∈ selected := by
  constructor
  · intro h
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp h
    simpa using hi
  · intro h
    exact List.mem_map.mpr ⟨candidateEquiv b e, by simp [h], by simp⟩

@[simp] theorem rankCandidates_length {b : ℕ} (selected : Finset (Fin (b ^ 6))) :
    (rankCandidates selected).length = selected.card := by
  let xs := (List.finRange (b ^ 6)).filter (fun i => decide (i ∈ selected))
  have hx : xs.toFinset = selected := by ext i; simp [xs]
  calc
    (rankCandidates selected).length = xs.length := by simp [rankCandidates, xs]
    _ = xs.toFinset.card := (List.toFinset_card_of_nodup ((List.nodup_finRange _).filter _)).symm
    _ = selected.card := congrArg Finset.card hx

theorem rankCandidates_compatible {b : ℕ} (board : Board b)
    (selected : Finset (Fin (b ^ 6))) (h : selected ⊆ initialAvailable board) :
    ∀ e ∈ rankCandidates selected, Compatible board e := by
  intro e he
  have hc := (mem_initialAvailable board (candidateEquiv b e)).mp (h ((mem_rankCandidates selected e).mp he))
  simpa using hc

/-- The exact bounded-cover problem on native global candidate positions. -/
def IsIndexedSmallCover {b : ℕ} (board : Board b) (selected : Finset (Fin (b ^ 6))) : Prop :=
  selected ⊆ initialAvailable board ∧
    (∀ u : Fin (4 * b ^ 4), ∃ i ∈ selected, u ∈ indexedEdge b i) ∧
      selected.card ≤ b ^ 4

theorem indexedSmallCover_iff {b : ℕ} (board : Board b) (selected : Finset (Fin (b ^ 6))) :
    IsIndexedSmallCover board selected ↔
      SetCoverReduction.IsSmallCover board (selected.image (candidateEquiv b).symm) := by
  have hcard := Finset.card_image_of_injective selected (candidateEquiv b).symm.injective
  constructor
  · rintro ⟨ha, hc, hn⟩
    refine ⟨?_, ?_, hcard.trans_le hn⟩
    · intro e he
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp he
      exact (mem_compatibleCandidates board _).mpr
        ((mem_initialAvailable board i).mp (ha hi))
    · intro u
      obtain ⟨i, hi, hu⟩ := hc (requirementEquiv b u)
      exact ⟨(candidateEquiv b).symm i, Finset.mem_image.mpr ⟨i, hi, rfl⟩,
        (mem_indexedEdge u i).mp hu⟩
  · rintro ⟨ha, hc, hn⟩
    refine ⟨?_, ?_, hcard.symm.trans_le hn⟩
    · intro i hi
      apply (mem_initialAvailable board i).mpr
      exact (mem_compatibleCandidates board _).mp
        (ha (Finset.mem_image.mpr ⟨i, hi, rfl⟩))
    · intro u
      obtain ⟨r, rfl⟩ := (requirementEquiv b).surjective u
      obtain ⟨e, he, hu⟩ := hc r
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp he
      exact ⟨i, hi, (mem_indexedEdge r i).mpr hu⟩

/-- Native sparsification may operate directly on `Fin (b⁶)` with its own
ascending order and the canonical rank weights. No order transport from
`Candidate b` is needed for this final cover-to-Sudoku implication. -/
theorem hasSolution_iff_indexedSmallCover {b : ℕ} (board : Board b) :
    (∃ f : Completion b, IsSolution board f) ↔
      ∃ selected : Finset (Fin (b ^ 6)), IsIndexedSmallCover board selected := by
  rw [SetCoverReduction.hasSolution_iff_smallCover]
  constructor
  · rintro ⟨selected, hs⟩
    refine ⟨selected.image (candidateEquiv b), (indexedSmallCover_iff board _).mpr ?_⟩
    simpa [Finset.image_image, Function.comp_def] using hs
  · rintro ⟨selected, hs⟩
    exact ⟨selected.image (candidateEquiv b).symm, (indexedSmallCover_iff board selected).mp hs⟩

end Sudoku.InputIndices
