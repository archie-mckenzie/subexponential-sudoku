import Mathlib.Data.Finset.Erase
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Basic

/-!
# Recovering a cover from a decision oracle

The deletion procedure tries every listed set once, retaining a deletion
precisely when the oracle says a feasible subfamily still exists. Its second
output counts oracle calls. Correctness of the decision backend is an explicit
hypothesis; this module does not postulate a subexponential backend.
-/

namespace Sudoku.CoverSearch

variable {E : Type*} [DecidableEq E]

/-- Feasibility is monotone under adding available sets. -/
def OracleMonotone (oracle : Finset E → Bool) : Prop :=
  ∀ s t, s ⊆ t → oracle s = true → oracle t = true

/-- Try one deletion per item. The counter records the actual oracle queries
issued by this recursion, excluding any initial feasibility query. -/
def run (oracle : Finset E → Bool) : List E → Finset E → Finset E × ℕ
  | [], current => (current, 0)
  | e :: rest, current =>
    let next := if oracle (current.erase e) then current.erase e else current
    let result := run oracle rest next
    (result.1, result.2 + 1)

theorem query_count (oracle : Finset E → Bool) (todo : List E) (current : Finset E) :
    (run oracle todo current).2 = todo.length := by
  induction todo generalizing current with
  | nil => rfl
  | cons e rest ih => simp only [run, ih, List.length_cons]

theorem result_subset (oracle : Finset E → Bool) (todo : List E) (current : Finset E) :
    (run oracle todo current).1 ⊆ current := by
  induction todo generalizing current with
  | nil => exact Finset.Subset.refl current
  | cons e rest ih =>
    simp only [run]
    split
    · exact (ih _).trans (Finset.erase_subset e current)
    · exact ih _

theorem feasible_result (oracle : Finset E → Bool) (todo : List E) (current : Finset E)
    (hcurrent : oracle current = true) : oracle (run oracle todo current).1 = true := by
  induction todo generalizing current with
  | nil => exact hcurrent
  | cons e rest ih =>
    simp only [run]
    split
    · next h => exact ih _ h
    · exact ih _ hcurrent

/-- Once a retained item is found essential, later deletions cannot make it
dispensable, by monotonicity of the decision problem. -/
theorem retained_essential (oracle : Finset E → Bool) (hmono : OracleMonotone oracle)
    (todo : List E) (current : Finset E) (e : E)
    (he : e ∈ todo) (hretained : e ∈ (run oracle todo current).1) :
    oracle ((run oracle todo current).1.erase e) = false := by
  induction todo generalizing current with
  | nil => simp at he
  | cons a rest ih =>
    simp only [List.mem_cons] at he
    by_cases hquery : oracle (current.erase a) = true
    · simp only [run, hquery, ↓reduceIte] at hretained ⊢
      rcases he with rfl | he
      · exact False.elim ((Finset.notMem_erase e current)
          (result_subset oracle rest (current.erase e) hretained))
      · exact ih _ he hretained
    · have hfalse : oracle (current.erase a) = false := Bool.eq_false_iff.mpr hquery
      simp only [run, hfalse, Bool.false_eq_true, ↓reduceIte] at hretained ⊢
      rcases he with rfl | he
      · apply Bool.eq_false_iff.mpr
        intro htrue
        exact hquery (hmono _ _ (Finset.erase_subset_erase e
          (result_subset oracle rest current)) htrue)
      · exact ih _ he hretained

/-- If every available item was visited, no proper feasible subfamily of the
result remains. The enumeration may contain extra or repeated items. -/
theorem minimal_result (oracle : Finset E → Bool) (hmono : OracleMonotone oracle)
    (todo : List E) (current : Finset E) (hvisit : ∀ e ∈ current, e ∈ todo)
    (chosen : Finset E) (hchosen : chosen ⊆ (run oracle todo current).1)
    (hfeasible : oracle chosen = true) : chosen = (run oracle todo current).1 := by
  apply Finset.Subset.antisymm hchosen
  intro e he
  by_contra hnot
  have hsub : chosen ⊆ ((run oracle todo current).1.erase e) :=
    Finset.subset_erase.mpr ⟨hchosen, hnot⟩
  have hfalse := retained_essential oracle hmono todo current e
    (hvisit e (result_subset oracle todo current he)) he
  have htrue := hmono _ _ hsub hfeasible
  rw [hfalse] at htrue
  contradiction

omit [DecidableEq E] in
/-- The ordinary bounded-cover predicate is monotone, independently of the
particular property required of the chosen cover. -/
theorem monotone_of_correct (oracle : Finset E → Bool) (budget : ℕ)
    (Covers : Finset E → Prop)
    (hcorrect : ∀ available, oracle available = true ↔
      ∃ chosen ⊆ available, chosen.card ≤ budget ∧ Covers chosen) :
    OracleMonotone oracle := by
  intro s t hst hs
  obtain ⟨chosen, hchosen, hcard, hcover⟩ := (hcorrect s).mp hs
  exact (hcorrect t).mpr ⟨chosen, hchosen.trans hst, hcard, hcover⟩

/-- A correct budget oracle produces an actual bounded cover after at most
one query per available item. No counting oracle or enumeration of covers is
required. -/
theorem run_returns_cover (oracle : Finset E → Bool) (budget : ℕ)
    (Covers : Finset E → Prop)
    (hcorrect : ∀ available, oracle available = true ↔
      ∃ chosen ⊆ available, chosen.card ≤ budget ∧ Covers chosen)
    (todo : List E) (current : Finset E) (hvisit : ∀ e ∈ current, e ∈ todo)
    (hcurrent : oracle current = true) :
    (run oracle todo current).1 ⊆ current ∧
      (run oracle todo current).1.card ≤ budget ∧ Covers (run oracle todo current).1 ∧
        (run oracle todo current).2 = todo.length := by
  have hresult := feasible_result oracle todo current hcurrent
  obtain ⟨chosen, hchosen, hcard, hcover⟩ := (hcorrect _).mp hresult
  have hchosen_feasible : oracle chosen = true :=
    (hcorrect chosen).mpr ⟨chosen, Finset.Subset.refl _, hcard, hcover⟩
  have heq := minimal_result oracle (monotone_of_correct oracle budget Covers hcorrect)
    todo current hvisit chosen hchosen hchosen_feasible
  rw [heq] at hcard hcover
  exact ⟨result_subset oracle todo current, hcard, hcover, query_count oracle todo current⟩

end Sudoku.CoverSearch
