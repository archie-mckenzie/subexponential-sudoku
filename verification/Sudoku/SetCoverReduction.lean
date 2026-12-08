import Sudoku.Encoding

/-!
# Sudoku as a minimum-cardinality cover by four-element sets

The universe is the existing four families of Sudoku requirements. Covering
it with at most one placement per cell forces exact coverage, because every
placement has four requirements and the universe has four times as many
requirements as cells. This reduction does not postulate a Set Cover solver
or its complexity; it can be combined with a separately established solver.
-/

namespace Sudoku.SetCoverReduction

open scoped BigOperators

variable {b : ℕ}

/-- An ordinary set cover satisfying the exact-cover cardinality budget. -/
def IsSmallCover (board : Board b) (selected : Finset (Candidate b)) : Prop :=
  selected ⊆ compatibleCandidates board ∧
    (∀ u : Requirement b, ∃ e ∈ selected, u ∈ candidateEdge e) ∧
      selected.card ≤ b ^ 4

/-- Count incidences by requirements or by the four-element candidate scopes. -/
theorem sum_incidence_counts (selected : Finset (Candidate b)) :
    (∑ u : Requirement b, (selected.filter (fun e => u ∈ candidateEdge e)).card) =
      4 * selected.card := by
  classical
  calc
    _ = ∑ u : Requirement b, ∑ e ∈ selected,
        if u ∈ candidateEdge e then (1 : ℕ) else 0 := by
      apply Finset.sum_congr rfl
      intro u _
      exact (Finset.sum_boole (fun e => u ∈ candidateEdge e) selected).symm
    _ = ∑ e ∈ selected, ∑ u : Requirement b,
        if u ∈ candidateEdge e then (1 : ℕ) else 0 := Finset.sum_comm
    _ = ∑ e ∈ selected, (candidateEdge e).card := by
      apply Finset.sum_congr rfl
      intro e _
      simp
    _ = 4 * selected.card := by simp [Nat.mul_comm]

/-- An ordinary cover with at most `b^4` placements must be exact. -/
theorem isExactCover_of_smallCover (board : Board b) (selected : Finset (Candidate b))
    (h : IsSmallCover board selected) : IsExactCover board selected := by
  classical
  obtain ⟨hallowed, hcover, hcard⟩ := h
  have hone (u : Requirement b) :
      1 ≤ (selected.filter (fun e => u ∈ candidateEdge e)).card := by
    obtain ⟨e, he, hu⟩ := hcover u
    exact Finset.card_pos.mpr ⟨e, Finset.mem_filter.mpr ⟨he, hu⟩⟩
  have hupper :
      (∑ u : Requirement b, (selected.filter (fun e => u ∈ candidateEdge e)).card) ≤
        ∑ _u : Requirement b, (1 : ℕ) := by
    rw [sum_incidence_counts]
    simpa [card_requirement] using Nat.mul_le_mul_left 4 hcard
  have heq : (∑ _u : Requirement b, (1 : ℕ)) =
      ∑ u : Requirement b, (selected.filter (fun e => u ∈ candidateEdge e)).card :=
    Nat.le_antisymm (Finset.sum_le_sum (fun u _ => hone u)) hupper
  refine ⟨hallowed, ?_⟩
  intro u
  exact ((Finset.sum_eq_sum_iff_of_le (fun v _ => hone v)).mp heq u
    (Finset.mem_univ u)).symm

theorem isExactCover_iff_smallCover (board : Board b) (selected : Finset (Candidate b)) :
    IsExactCover board selected ↔ IsSmallCover board selected := by
  classical
  constructor
  · intro h
    refine ⟨h.1, ?_, ?_⟩
    · intro u
      have hp : 0 < (selected.filter (fun e => u ∈ candidateEdge e)).card := by
        rw [h.2 u]
        decide
      obtain ⟨e, he⟩ := Finset.card_pos.mp hp
      exact ⟨e, (Finset.mem_filter.mp he).1, (Finset.mem_filter.mp he).2⟩
    · exact (isExactCover_card board selected h).trans (card_cell b) |>.le
  · exact isExactCover_of_smallCover board selected

theorem hasSolution_iff_smallCover (board : Board b) :
    (∃ f : Completion b, IsSolution board f) ↔
      ∃ selected : Finset (Candidate b), IsSmallCover board selected := by
  constructor
  · rintro ⟨f, hf⟩
    exact ⟨candidateSet f, (isExactCover_iff_smallCover board _).mp
      ((candidateSet_isExactCover_iff board f).mpr hf)⟩
  · rintro ⟨selected, hs⟩
    have he := isExactCover_of_smallCover board selected hs
    exact ⟨completionOfCover board selected he, completionOfCover_isSolution board selected he⟩

/-- Distinct placements give distinct four-element sets. -/
theorem candidateEdge_injective : Function.Injective (@candidateEdge b) := by
  intro e f h
  have hcell : Requirement.cell e.1 ∈ candidateEdge f := by rw [← h]; simp
  have hsymbol : Requirement.rowSymbol e.1.1 e.2 ∈ candidateEdge f := by rw [← h]; simp
  exact Prod.ext ((cell_mem_candidateEdge e.1 f).mp hcell)
    (((rowSymbol_mem_candidateEdge e.1.1 e.2 f).mp hsymbol).2)

/-- The explicit family passed to a four-Set Cover algorithm. -/
noncomputable def setFamily (board : Board b) : Finset (Finset (Requirement b)) :=
  (compatibleCandidates board).image candidateEdge

theorem setFamily_set_card (board : Board b) (s : Finset (Requirement b))
    (hs : s ∈ setFamily board) : s.card = 4 := by
  obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp hs
  exact candidateEdge_card e

theorem setFamily_card (board : Board b) :
    (setFamily board).card = (compatibleCandidates board).card := by
  classical
  exact Finset.card_image_of_injective _ candidateEdge_injective

theorem setFamily_card_le (board : Board b) : (setFamily board).card ≤ b ^ 6 := by
  rw [setFamily_card]
  exact (Finset.card_le_univ _).trans_eq (card_candidate b)

/-- The explicitly listed set system has only polynomially many incidences. -/
theorem setFamily_incidence_card (board : Board b) :
    (∑ s ∈ setFamily board, s.card) = 4 * (setFamily board).card := by
  calc
    _ = ∑ _s ∈ setFamily board, (4 : ℕ) :=
      Finset.sum_congr rfl (fun s hs => setFamily_set_card board s hs)
    _ = _ := by simp [Nat.mul_comm]

theorem setFamily_incidence_card_le (board : Board b) :
    (∑ s ∈ setFamily board, s.card) ≤ 4 * b ^ 6 := by
  rw [setFamily_incidence_card]
  exact Nat.mul_le_mul_left 4 (setFamily_card_le board)

/-- A genuine subfamily formulation, without placement identifiers. -/
def IsSetCover (board : Board b) (chosen : Finset (Finset (Requirement b))) : Prop :=
  chosen ⊆ setFamily board ∧
    (∀ u : Requirement b, ∃ s ∈ chosen, u ∈ s) ∧ chosen.card ≤ b ^ 4

theorem smallCover_image (board : Board b) (selected : Finset (Candidate b))
    (h : IsSmallCover board selected) :
    IsSetCover board (selected.image candidateEdge) := by
  classical
  refine ⟨Finset.image_mono candidateEdge h.1, ?_, ?_⟩
  · intro u
    obtain ⟨e, he, hu⟩ := h.2.1 u
    exact ⟨candidateEdge e, Finset.mem_image.mpr ⟨e, he, rfl⟩, hu⟩
  · rw [Finset.card_image_of_injective _ candidateEdge_injective]
    exact h.2.2

/-- Pull any covering subfamily back to its unique compatible placements. -/
theorem smallCover_of_setCover (board : Board b)
    (chosen : Finset (Finset (Requirement b))) (h : IsSetCover board chosen) :
    ∃ selected : Finset (Candidate b), IsSmallCover board selected := by
  classical
  let selected := (compatibleCandidates board).filter (fun e => candidateEdge e ∈ chosen)
  have himage : selected.image candidateEdge = chosen := by
    ext s
    constructor
    · intro hs
      obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hs
      exact (Finset.mem_filter.mp he).2
    · intro hs
      obtain ⟨e, he, hes⟩ := Finset.mem_image.mp (h.1 hs)
      exact Finset.mem_image.mpr ⟨e, Finset.mem_filter.mpr ⟨he, by rwa [hes]⟩, hes⟩
  refine ⟨selected, Finset.filter_subset _ _, ?_, ?_⟩
  · intro u
    obtain ⟨s, hs, hu⟩ := h.2.1 u
    rw [← himage] at hs
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hs
    exact ⟨e, he, hu⟩
  · have hcard : selected.card = chosen.card := by
      rw [← himage, Finset.card_image_of_injective _ candidateEdge_injective]
    exact hcard.le.trans h.2.2

/-- Sudoku solvability is exactly a four-Set Cover instance with budget `N`.
Its universe has `4N` elements and its family has at most `b^6` sets. -/
theorem hasSolution_iff_setCover (board : Board b) :
    (∃ f : Completion b, IsSolution board f) ↔
      ∃ chosen : Finset (Finset (Requirement b)), IsSetCover board chosen := by
  rw [hasSolution_iff_smallCover]
  constructor
  · rintro ⟨selected, hs⟩
    exact ⟨selected.image candidateEdge, smallCover_image board selected hs⟩
  · rintro ⟨chosen, hc⟩
    exact smallCover_of_setCover board chosen hc

end Sudoku.SetCoverReduction
