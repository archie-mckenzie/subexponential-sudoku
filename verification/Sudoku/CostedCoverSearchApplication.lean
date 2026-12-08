import Sudoku.CostedCoverSearch
import Sudoku.CoverSearchApplication

/-!
# Sudoku search with accumulated backend charges

The cost bound refers to the explicitly instrumented abstract model of
`CostedCoverSearch`. Backend correctness and per-query cost remain explicit
obligations; no implementation or primitive runtime is assumed as an axiom.
-/

namespace Sudoku.CostedCoverSearchApplication

open SetCoverReduction CoverSearchApplication

variable {b : ℕ}

noncomputable def solve (board : Board b)
    (backend : CostedCoverSearch.Backend (Finset (Requirement b))) :
    Option (Finset (Finset (Requirement b))) × ℕ :=
  CostedCoverSearch.solve backend (setFamily board).toList (setFamily board)

theorem solve_none_iff (board : Board b)
    (backend : CostedCoverSearch.Backend (Finset (Requirement b)))
    (hcorrect : OracleCorrect (fun available => (backend available).1)) :
    (solve board backend).1 = none ↔ ¬ ∃ f : Completion b, IsSolution board f := by
  rw [solve, CostedCoverSearch.solve_none_iff backend (b ^ 4)
    CoversRequirements hcorrect]
  rw [hasSolution_iff_setCover]
  apply not_congr
  constructor
  · rintro ⟨chosen, hsub, hcard, hcover⟩
    exact ⟨chosen, hsub, hcover, hcard⟩
  · rintro ⟨chosen, hsub, hcover, hcard⟩
    exact ⟨chosen, hsub, hcard, hcover⟩

theorem solve_some_isSetCover (board : Board b)
    (backend : CostedCoverSearch.Backend (Finset (Requirement b)))
    (hcorrect : OracleCorrect (fun available => (backend available).1))
    (chosen : Finset (Finset (Requirement b)))
    (hchosen : (solve board backend).1 = some chosen) :
    IsSetCover board chosen := by
  have h := CostedCoverSearch.solve_some_correct backend (b ^ 4)
    CoversRequirements hcorrect (setFamily board).toList (setFamily board) chosen
    (fun s hs => Finset.mem_toList.mpr hs) hchosen
  exact ⟨h.1, h.2.2, h.2.1⟩

/-- The instrumented search calls the supplied backend only on subfamilies
of the original Sudoku encoding, so a uniform bound on those suffices. -/
theorem solve_charged_cost_le (board : Board b)
    (backend : CostedCoverSearch.Backend (Finset (Requirement b))) (T : ℕ)
    (hcost : ∀ available ⊆ setFamily board, (backend available).2 ≤ T) :
    (solve board backend).2 ≤ (b ^ 6 + 1) * (T + b ^ 6 + 1) := by
  have h := CostedCoverSearch.solve_charged_cost_le backend (setFamily board)
    T hcost (setFamily board).toList
  simp only [Finset.length_toList] at h
  have hc := setFamily_card_le board
  exact h.trans (Nat.mul_le_mul (by omega) (by omega))

end Sudoku.CostedCoverSearchApplication
