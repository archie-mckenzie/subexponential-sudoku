import Sudoku.CoverSearch
import Sudoku.SetCoverReduction

/-!
# Searching for a Sudoku completion with a four-Set Cover oracle

The decision backend is supplied with an explicit correctness specification.
Deletion then recovers a covering family using at most `b^6` further oracle
calls. The backend's implementation and running-time theorem are not supplied
or assumed as axioms in this module.
-/

namespace Sudoku.CoverSearchApplication

open SetCoverReduction

variable {b : ℕ}

/-- The universe stays fixed throughout the deletion search. -/
def CoversRequirements (chosen : Finset (Finset (Requirement b))) : Prop :=
  ∀ u : Requirement b, ∃ s ∈ chosen, u ∈ s

/-- Required specification of an ordinary bounded-set-cover decision oracle. -/
def OracleCorrect (oracle : Finset (Finset (Requirement b)) → Bool) : Prop :=
  ∀ available, oracle available = true ↔
    ∃ chosen ⊆ available, chosen.card ≤ b ^ 4 ∧ CoversRequirements chosen

/-- The deletion search returns its remaining family and number of oracle
queries. This count excludes the initial feasibility test. -/
noncomputable def search (board : Board b)
    (oracle : Finset (Finset (Requirement b)) → Bool) :
    Finset (Finset (Requirement b)) × ℕ :=
  CoverSearch.run oracle (setFamily board).toList (setFamily board)

/-- Oracle feasibility is exactly ordinary Sudoku solvability on the encoded
instance. No property of an unverified oracle is silently assumed. -/
theorem decision_correct (board : Board b)
    (oracle : Finset (Finset (Requirement b)) → Bool) (hcorrect : OracleCorrect oracle) :
    oracle (setFamily board) = true ↔ ∃ f : Completion b, IsSolution board f := by
  rw [hasSolution_iff_setCover]
  constructor
  · intro h
    obtain ⟨chosen, hs, hc, hcover⟩ := (hcorrect _).mp h
    exact ⟨chosen, hs, hcover, hc⟩
  · rintro ⟨chosen, hs, hcover, hc⟩
    exact (hcorrect _).mpr ⟨chosen, hs, hc, hcover⟩

/-- On a feasible input, the actual family returned by deletion is a valid
cover of cardinality at most the number of cells. -/
theorem search_isSetCover (board : Board b)
    (oracle : Finset (Finset (Requirement b)) → Bool) (hcorrect : OracleCorrect oracle)
    (hfeasible : oracle (setFamily board) = true) :
    IsSetCover board (search board oracle).1 := by
  have h := CoverSearch.run_returns_cover oracle (b ^ 4) CoversRequirements hcorrect
    (setFamily board).toList (setFamily board)
    (fun s hs => Finset.mem_toList.mpr hs) hfeasible
  exact ⟨h.1, h.2.2.1, h.2.1⟩

/-- The returned family admits unique compatible placements and hence an
ordinary completion, using the already checked exact-cover bridge. -/
theorem search_result_hasSolution (board : Board b)
    (oracle : Finset (Finset (Requirement b)) → Bool) (hcorrect : OracleCorrect oracle)
    (hfeasible : oracle (setFamily board) = true) :
    ∃ selected : Finset (Candidate b),
      IsSmallCover board selected ∧
        ∃ f : Completion b, IsSolution board f := by
  obtain ⟨selected, hs⟩ := smallCover_of_setCover board (search board oracle).1
    (search_isSetCover board oracle hcorrect hfeasible)
  have he := isExactCover_of_smallCover board selected hs
  exact ⟨selected, hs, completionOfCover board selected he,
    completionOfCover_isSolution board selected he⟩

theorem search_query_count (board : Board b)
    (oracle : Finset (Finset (Requirement b)) → Bool) :
    (search board oracle).2 = (setFamily board).card := by
  simp only [search, CoverSearch.query_count, Finset.length_toList]

/-- At most `N^(3/2)` additional decision queries suffice, because there are
at most `b^6` candidate placements and `N=b^4` cells. -/
theorem search_query_bound (board : Board b)
    (oracle : Finset (Finset (Requirement b)) → Bool) :
    (search board oracle).2 ≤ b ^ 6 := by
  rw [search_query_count]
  exact setFamily_card_le board

theorem total_query_bound (board : Board b)
    (oracle : Finset (Finset (Requirement b)) → Bool) :
    1 + (search board oracle).2 ≤ 1 + b ^ 6 :=
  Nat.add_le_add_left (search_query_bound board oracle) 1

end Sudoku.CoverSearchApplication
