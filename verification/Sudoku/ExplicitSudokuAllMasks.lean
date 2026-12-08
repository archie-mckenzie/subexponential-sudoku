import Sudoku.ExplicitSudokuRowsWire
import Sudoku.SudokuStaticFamily
import Sudoku.FinMaskSelection
import Sudoku.ContainerCNFBatchProgram

/-!
Every correctly sized global candidate mask has one explicit Sudoku CNF.
The native transpose, clause emitter and canonical serializer produce its
exact upstream encoding. Correctness is stated as a cover problem on the
selected arithmetic candidate ranks; no clue-compatibility premise is used.
-/

namespace Sudoku.ExplicitSudokuAllMasks

open OAI.Algorithms.SubexponentialSAT

/-- Interpret each global mask bit at its permanent arithmetic rank. -/
def selected (b : ℕ) (mask : List Bool) : Finset (Fin (b ^ 6)) :=
  FinMaskSelection.decode (b ^ 6) mask

/-- Compact original-variable order is the increasing order of selected ranks. -/
def candidates (b : ℕ) (mask : List Bool) : List (Candidate b) :=
  InputIndices.rankCandidates (selected b mask)

def variableCount (b : ℕ) (mask : List Bool) : ℕ :=
  ExplicitCNFIndices.variableCount (ExplicitSudokuRows.rows (candidates b mask))

def formula (b : ℕ) (mask : List Bool) : SAT.CNF (Fin (variableCount b mask)) :=
  ExplicitSudokuRows.formula (candidates b mask)

private theorem bits_eq_map_decode (m : ℕ) (bits : List Bool) (hlen : bits.length = m) :
    bits = (List.finRange m).map (fun i => decide (i ∈ FinMaskSelection.decode m bits)) := by
  apply List.ext_getElem
  · simp [hlen]
  · intro i hi hj
    simp only [List.getElem_map, List.getElem_finRange]
    apply Bool.eq_iff_iff.mpr
    simpa only [decide_eq_true_eq, FinMaskSelection.mem_decode, Fin.val_cast] using
      (RecoveryProgramMask.mem_selected_at bits i hi).symm

private def keepRank {b : ℕ} (s : Finset (Fin (b ^ 6))) (e : Candidate b) : Bool :=
  decide (InputIndices.candidateEquiv b e ∈ s)

private theorem mask_eq_map (b : ℕ) (mask : List Bool) (hlen : mask.length = b ^ 6) :
    mask = (InputIndices.allCandidates b).map (keepRank (selected b mask)) := by
  simpa [InputIndices.allCandidates, List.map_map, Function.comp_def, keepRank, selected] using
    bits_eq_map_decode (b ^ 6) mask hlen

private theorem filter_allCandidates {b : ℕ} (s : Finset (Fin (b ^ 6))) :
    (InputIndices.allCandidates b).filter (keepRank s) = InputIndices.rankCandidates s := by
  simp [InputIndices.allCandidates, InputIndices.rankCandidates, List.filter_map,
    Function.comp_def, keepRank]

/-- Actual retained-record compaction matches the ordered rank list. -/
theorem retainedRows_eq (b : ℕ) (mask : List Bool) (hlen : mask.length = b ^ 6) :
    CompactColumnProgram.retainedRows (InputIndices.allRecords b) mask =
      (candidates b mask).map InputIndices.mask := by
  conv_lhs => rw [mask_eq_map b mask hlen]
  rw [InputIndices.allRecords, ExplicitSudokuRowsWire.retainedRows_map, filter_allCandidates]
  rfl

@[simp] theorem candidates_length (b : ℕ) (mask : List Bool)
    (hlen : mask.length = b ^ 6) : (candidates b mask).length = mask.count true := by
  have h := CompactColumnProgram.retainedRows_length (InputIndices.allRecords b) mask
  rw [retainedRows_eq b mask hlen, List.length_map,
    CompactColumnProgram.retainedCount_eq _ _ (by simpa using hlen)] at h
  exact h

@[simp] theorem selected_card (b : ℕ) (mask : List Bool)
    (hlen : mask.length = b ^ 6) : (selected b mask).card = mask.count true := by
  simpa [candidates] using candidates_length b mask hlen

/-- One native scan emits the compact original-variable indices of one
explicitly indexed Sudoku incidence row. -/
theorem scan_eq (b : ℕ) (mask : List Bool) (hlen : mask.length = b ^ 6)
    (u : Fin (4 * b ^ 4)) :
    CompactColumnProgram.scan u.val 0 (InputIndices.allRecords b) mask =
      ExplicitSudokuRowsWire.row (candidates b mask) u := by
  rw [CompactColumnProgram.scan_compact, retainedRows_eq b mask hlen,
    ExplicitSudokuRowsWire.positions_map_mask]
  simp [ExplicitSudokuRowsWire.row]

private theorem rowsFrom_eq_range (q n : ℕ) (records : List (List Bool)) (mask : List Bool) :
    CompactIncidenceProgram.rowsFrom q n records mask =
      (List.range n).map (fun i => CompactColumnProgram.scan (q + i) 0 records mask) := by
  induction n generalizing q with
  | zero => rfl
  | succ n ih =>
      simp [CompactIncidenceProgram.rowsFrom, List.range_succ_eq_map,
        List.map_map, ih, Function.comp_def, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

/-- All native rows match the arithmetic finite encoder, for every valid
length mask, including masks that conflict with any particular clue board. -/
theorem nativeRows_eq (b : ℕ) (mask : List Bool) (hlen : mask.length = b ^ 6) :
    CompactIncidenceProgram.rows (4 * b ^ 4) (InputIndices.allRecords b) mask =
      ExplicitSudokuRowsWire.numericRows (candidates b mask) := by
  rw [CompactIncidenceProgram.rows, rowsFrom_eq_range]
  apply List.ext_getElem
  · simp [ExplicitSudokuRowsWire.numericRows]
  · intro i hi hj
    have hu : i < 4 * b ^ 4 := by simpa [ExplicitSudokuRowsWire.numericRows] using hj
    simpa [ExplicitSudokuRowsWire.numericRows] using scan_eq b mask hlen ⟨i, hu⟩

theorem numericRows_eq_rowNumbers {b : ℕ} (es : List (Candidate b)) :
    ExplicitSudokuRowsWire.numericRows es =
      RowClauseProgram.rowNumbers (ExplicitSudokuRows.rows es) := by
  simp [ExplicitSudokuRowsWire.numericRows, ExplicitSudokuRowsWire.row,
    RowClauseProgram.rowNumbers, List.ofFn_eq_map]

/-- The native leaf word is precisely the upstream SAT encoding, including
the canonical ordering, header, auxiliary indices and list escapes. -/
theorem leafWord_eq_encode (b : ℕ) (mask : List Bool) (hlen : mask.length = b ^ 6) :
    ContainerCNFBatchProgram.leafWord (4 * b ^ 4) (InputIndices.allRecords b) mask =
      Encoding.encodeCNF (formula b mask) := by
  apply ContainerCNFBatchProgram.leafWord_eq_encode (4 * b ^ 4)
    (InputIndices.allRecords b) mask (ExplicitSudokuRows.rows (candidates b mask))
  · exact (candidates_length b mask hlen).symm
  · rw [ContainerCNFBatchProgram.leafRows, nativeRows_eq b mask hlen,
      numericRows_eq_rowNumbers]

/-- Exact variable budget in terms of the actual native mask popcount. -/
theorem variableCount_eq (b : ℕ) (mask : List Bool) (hlen : mask.length = b ^ 6) :
    variableCount b mask = 5 * mask.count true + 4 * b ^ 4 := by
  rw [variableCount, ExplicitSudokuRows.variableCount_rows, candidates_length b mask hlen]

theorem formula_width (b : ℕ) (mask : List Bool) : SAT.WidthAtMost 3 (formula b mask) :=
  ExplicitSudokuRows.formula_width _

theorem formula_card_le_four_variables (b : ℕ) (mask : List Bool) :
    (formula b mask).card ≤ 4 * variableCount b mask :=
  ExplicitSudokuRows.formula_card_le_four_variables _

/-- All candidates are compatible with this fixed semantic board. It is used
only to reuse the proven exact-cover-to-completion equivalence. -/
def blankBoard (b : ℕ) : Board b := fun _ => none

@[simp] theorem compatible_blankBoard {b : ℕ} (e : Candidate b) :
    Compatible (blankBoard b) e := by simp [Compatible, blankBoard]

private def edgeOf (b : ℕ) (i : Fin (b ^ 6)) : Finset (Requirement b) :=
  candidateEdge ((InputIndices.candidateEquiv b).symm i)

private theorem edgeOf_injective (b : ℕ) : Function.Injective (edgeOf b) :=
  SetCoverReduction.candidateEdge_injective.comp (InputIndices.candidateEquiv b).symm.injective

private theorem available_rankCandidates {b : ℕ} (s : Finset (Fin (b ^ 6))) :
    ExplicitSudokuRows.available (InputIndices.rankCandidates s) = s.image (edgeOf b) := by
  ext edge
  simp only [ExplicitSudokuRows.available, Finset.mem_image, List.mem_toFinset,
    InputIndices.mem_rankCandidates]
  constructor
  · rintro ⟨e, he, h⟩
    exact ⟨InputIndices.candidateEquiv b e, he, by simpa [edgeOf] using h⟩
  · rintro ⟨i, hi, h⟩
    exact ⟨(InputIndices.candidateEquiv b).symm i, by simpa using hi, h⟩

/-- Relabeling the four-set family preserves bounded covers and the selected
candidate budget exactly, by injectivity of candidate scopes. -/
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

/-- The exact semantic predicate consumed by the native container controller.
This equivalence is independent of every board and does not need a mask-length
premise; length is required only to identify the emitted native word. -/
theorem formula_satisfiable_iff (b : ℕ) (mask : List Bool) :
    SAT.Satisfiable (formula b mask) ↔
      ∃ chosen ⊆ selected b mask, chosen.card ≤ b ^ 4 ∧
        ∀ u : Fin (4 * b ^ 4), ∃ i ∈ chosen, u ∈ InputIndices.indexedEdge b i := by
  change SAT.Satisfiable
    (ExplicitSudokuRows.formula (InputIndices.rankCandidates (selected b mask))) ↔ _
  have hc : ∀ e ∈ InputIndices.rankCandidates (selected b mask),
      Compatible (blankBoard b) e := by simp
  have hs := ExplicitSudokuRows.available_subset (blankBoard b)
    (InputIndices.rankCandidates (selected b mask)) hc
  rw [ExplicitSudokuRows.formula_restricted_correct (blankBoard b) _
    (InputIndices.rankCandidates_nodup (selected b mask)) hc,
    ← SparseCoverApplication.boundedCover_iff_restrictedSolution (blankBoard b) _ hs]
  rw [available_rankCandidates]
  exact boundedCover_iff (selected b mask)

end Sudoku.ExplicitSudokuAllMasks
