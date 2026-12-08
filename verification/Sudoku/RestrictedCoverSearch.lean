import Sudoku.CostedCoverSearch

/-!
# Recovery needs correctness only on queried subfamilies

The actual deletion search only queries subfamilies of its initial input.
Consequently backend correctness outside that region is unnecessary. The
extension below is used solely in the proof: the program being executed
remains `CostedCoverSearch.solve backend` with its unchanged charged cost.
-/

namespace Sudoku.RestrictedCoverSearch

open CostedCoverSearch

variable {E : Type*} [DecidableEq E]

/-- Every actual query is a subfamily of the original input, so agreement
there suffices to preserve both the returned family and accumulated charge. -/
theorem run_congr_of_subset (first second : Backend E) (initial : Finset E)
    (hagree : ∀ available ⊆ initial, first available = second available)
    (todo : List E) (current : Finset E) (hcurrent : current ⊆ initial) :
    run first todo current = run second todo current := by
  induction todo generalizing current with
  | nil => rfl
  | cons e rest ih =>
    have hquery := hagree (current.erase e)
      ((Finset.erase_subset e current).trans hcurrent)
    have hnext : (if (second (current.erase e)).1 then current.erase e else current)
        ⊆ initial := by
      split
      · exact (Finset.erase_subset e current).trans hcurrent
      · exact hcurrent
    simp only [run, hquery, ih _ hnext]

theorem solve_congr_of_subset (first second : Backend E) (initial : Finset E)
    (hagree : ∀ available ⊆ initial, first available = second available)
    (todo : List E) : solve first todo initial = solve second todo initial := by
  have hquery := hagree initial (Finset.Subset.refl _)
  have hrun := run_congr_of_subset first second initial hagree todo initial
    (Finset.Subset.refl _)
  simp only [solve, hquery, hrun]

def LocalCorrect (backend : Backend E) (initial : Finset E) (budget : ℕ)
    (Covers : Finset E → Prop) : Prop :=
  ∀ available ⊆ initial, (backend available).1 = true ↔
    ∃ chosen ⊆ available, chosen.card ≤ budget ∧ Covers chosen

/-- A proof device only: assign arbitrary unqueried inputs their logical
answer. The original backend and all its charges are retained on queried
subfamilies, as the congruence theorem proves. -/
private noncomputable def correctExtension (backend : Backend E) (initial : Finset E)
    (budget : ℕ) (Covers : Finset E → Prop) : Backend E := by
  classical
  exact fun available => if available ⊆ initial then backend available
    else (decide (∃ chosen ⊆ available, chosen.card ≤ budget ∧ Covers chosen), 0)

private theorem correctExtension_agrees (backend : Backend E) (initial : Finset E)
    (budget : ℕ) (Covers : Finset E → Prop) (available : Finset E)
    (havailable : available ⊆ initial) :
    correctExtension backend initial budget Covers available = backend available := by
  classical
  simp only [correctExtension, havailable, ↓reduceIte]

private theorem correctExtension_correct (backend : Backend E) (initial : Finset E)
    (budget : ℕ) (Covers : Finset E → Prop)
    (hcorrect : LocalCorrect backend initial budget Covers) (available : Finset E) :
    (correctExtension backend initial budget Covers available).1 = true ↔
      ∃ chosen ⊆ available, chosen.card ≤ budget ∧ Covers chosen := by
  classical
  by_cases havailable : available ⊆ initial
  · rw [correctExtension_agrees backend initial budget Covers available havailable]
    exact hcorrect available havailable
  · simp only [correctExtension, havailable, ↓reduceIte, decide_eq_true_eq]

/-- An accepted result is a valid bounded cover. This uses correctness only
for subfamilies of `initial`, with no assertion about other inputs. -/
theorem solve_some_correct (backend : Backend E) (initial : Finset E)
    (budget : ℕ) (Covers : Finset E → Prop)
    (hcorrect : LocalCorrect backend initial budget Covers)
    (todo : List E) (result : Finset E) (hvisit : ∀ e ∈ initial, e ∈ todo)
    (hresult : (solve backend todo initial).1 = some result) :
    result ⊆ initial ∧ result.card ≤ budget ∧ Covers result := by
  have heq := solve_congr_of_subset
    (correctExtension backend initial budget Covers) backend initial
    (correctExtension_agrees backend initial budget Covers) todo
  apply CostedCoverSearch.solve_some_correct
    (correctExtension backend initial budget Covers) budget Covers
    (correctExtension_correct backend initial budget Covers hcorrect)
    todo initial result hvisit
  rwa [heq]

/-- An infeasible instance is rejected, and every rejection is infeasible.
The initial query alone needs the local specification for this equivalence. -/
theorem solve_none_iff (backend : Backend E) (initial : Finset E)
    (budget : ℕ) (Covers : Finset E → Prop)
    (hcorrect : LocalCorrect backend initial budget Covers) (todo : List E) :
    (solve backend todo initial).1 = none ↔
      ¬ ∃ chosen ⊆ initial, chosen.card ≤ budget ∧ Covers chosen := by
  have heq := solve_congr_of_subset
    (correctExtension backend initial budget Covers) backend initial
    (correctExtension_agrees backend initial budget Covers) todo
  rw [← heq]
  exact CostedCoverSearch.solve_none_iff
    (correctExtension backend initial budget Covers) budget Covers
    (correctExtension_correct backend initial budget Covers hcorrect) todo initial

/-- Local semantic correctness and a uniform bound on actual queried
charges jointly establish successful recovery and its cost bound. -/
theorem solve_some_correct_and_cost (backend : Backend E) (initial : Finset E)
    (budget : ℕ) (Covers : Finset E → Prop)
    (hcorrect : LocalCorrect backend initial budget Covers)
    (T : ℕ) (hcost : ∀ available ⊆ initial, (backend available).2 ≤ T)
    (todo : List E) (result : Finset E) (hvisit : ∀ e ∈ initial, e ∈ todo)
    (hresult : (solve backend todo initial).1 = some result) :
    (result ⊆ initial ∧ result.card ≤ budget ∧ Covers result) ∧
      (solve backend todo initial).2 ≤ (todo.length + 1) * (T + initial.card + 1) :=
  ⟨solve_some_correct backend initial budget Covers hcorrect todo result hvisit hresult,
    CostedCoverSearch.solve_charged_cost_le backend initial T hcost todo⟩

end Sudoku.RestrictedCoverSearch
