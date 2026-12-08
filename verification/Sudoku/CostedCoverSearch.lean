import Sudoku.CoverSearch

/-!
# Charging every call made by deletion search

This is an explicit abstract cost model: a backend returns its answer and
charged cost, and each deletion is charged `current.card + 1`. The cost is
accumulated by the same recursion that performs the search. The theorems
below do not identify these charges with primitive-machine running time;
that identification requires an implementation and a simulation proof.
-/

namespace Sudoku.CostedCoverSearch

variable {E : Type*} [DecidableEq E]

/-- A backend answer paired with the charge for that particular query. -/
abbrev Backend (E : Type*) := Finset E → Bool × ℕ

/-- Execute the actual backend once at each deletion step and accumulate
its reported charge together with an explicit linear deletion allowance. -/
def run (backend : Backend E) : List E → Finset E → Finset E × ℕ
  | [], current => (current, 0)
  | e :: rest, current =>
    let query := backend (current.erase e)
    let next := if query.1 then current.erase e else current
    let result := run backend rest next
    (result.1, query.2 + current.card + 1 + result.2)

/-- Instrumentation does not change the family returned by deletion. -/
theorem result_eq (backend : Backend E) (todo : List E) (current : Finset E) :
    (run backend todo current).1 =
      (CoverSearch.run (fun s => (backend s).1) todo current).1 := by
  induction todo generalizing current with
  | nil => rfl
  | cons e rest ih =>
    simpa only [run, CoverSearch.run] using ih
      (if (backend (current.erase e)).1 then current.erase e else current)

theorem result_subset (backend : Backend E) (todo : List E) (current : Finset E) :
    (run backend todo current).1 ⊆ current := by
  rw [result_eq]
  exact CoverSearch.result_subset _ _ _

/-- A uniform bound is needed only on subfamilies of the original instance.
The proof follows the actual recursion and includes the deletion charges. -/
theorem charged_cost_le (backend : Backend E) (initial : Finset E) (T : ℕ)
    (hcost : ∀ s ⊆ initial, (backend s).2 ≤ T)
    (todo : List E) (current : Finset E) (hsub : current ⊆ initial) :
    (run backend todo current).2 ≤ todo.length * (T + initial.card + 1) := by
  induction todo generalizing current with
  | nil => simp [run]
  | cons e rest ih =>
    have hquery := hcost (current.erase e) ((Finset.erase_subset e current).trans hsub)
    have hcard := Finset.card_le_card hsub
    have hnext : (if (backend (current.erase e)).1 then current.erase e else current)
        ⊆ initial := by
      split
      · exact (Finset.erase_subset e current).trans hsub
      · exact hsub
    have hrest := ih _ hnext
    simp only [run, List.length_cons]
    calc
      _ ≤ T + initial.card + 1 + rest.length * (T + initial.card + 1) := by omega
      _ = (rest.length + 1) * (T + initial.card + 1) := by
        rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]

/-- Include the initial feasibility call. A rejected instance returns
`none`; an accepted instance returns the actual deletion-search family. -/
def solve (backend : Backend E) (todo : List E) (initial : Finset E) :
    Option (Finset E) × ℕ :=
  let query := backend initial
  if query.1 then
    let result := run backend todo initial
    (some result.1, query.2 + 1 + result.2)
  else (none, query.2 + 1)

theorem solve_charged_cost_le (backend : Backend E) (initial : Finset E) (T : ℕ)
    (hcost : ∀ s ⊆ initial, (backend s).2 ≤ T) (todo : List E) :
    (solve backend todo initial).2 ≤ (todo.length + 1) * (T + initial.card + 1) := by
  have hquery := hcost initial (Finset.Subset.refl _)
  have hrun := charged_cost_le backend initial T hcost todo initial (Finset.Subset.refl _)
  dsimp only [solve]
  split
  · simp only
    calc
      _ ≤ T + initial.card + 1 + todo.length * (T + initial.card + 1) := by omega
      _ = _ := by rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
  · simp only
    have : T + initial.card + 1 ≤ (todo.length + 1) * (T + initial.card + 1) := by
      exact Nat.le_mul_of_pos_left _ (by omega)
    omega

/-- Successful output is a bounded cover and belongs to the input family. -/
theorem solve_some_correct (backend : Backend E) (budget : ℕ)
    (Covers : Finset E → Prop)
    (hcorrect : ∀ available, (backend available).1 = true ↔
      ∃ chosen ⊆ available, chosen.card ≤ budget ∧ Covers chosen)
    (todo : List E) (initial result : Finset E)
    (hvisit : ∀ e ∈ initial, e ∈ todo)
    (hresult : (solve backend todo initial).1 = some result) :
    result ⊆ initial ∧ result.card ≤ budget ∧ Covers result := by
  dsimp only [solve] at hresult
  split at hresult
  · next htrue =>
    simp only [Option.some.injEq] at hresult
    have h := CoverSearch.run_returns_cover (fun s => (backend s).1)
      budget Covers hcorrect todo initial hvisit htrue
    rw [← result_eq, hresult] at h
    exact ⟨h.1, h.2.1, h.2.2.1⟩
  · simp at hresult

/-- Rejection is equivalent to absence of any bounded cover. -/
theorem solve_none_iff (backend : Backend E) (budget : ℕ)
    (Covers : Finset E → Prop)
    (hcorrect : ∀ available, (backend available).1 = true ↔
      ∃ chosen ⊆ available, chosen.card ≤ budget ∧ Covers chosen)
    (todo : List E) (initial : Finset E) :
    (solve backend todo initial).1 = none ↔
      ¬ ∃ chosen ⊆ initial, chosen.card ≤ budget ∧ Covers chosen := by
  rw [← hcorrect]
  dsimp only [solve]
  split <;> simp_all

end Sudoku.CostedCoverSearch
