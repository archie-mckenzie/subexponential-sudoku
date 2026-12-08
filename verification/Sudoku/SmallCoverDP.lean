import Mathlib.Data.ENat.Monoid
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.List.Basic
import Mathlib.Data.List.Sublists
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# A materialized dynamic program on a small requirement universe

The table contains all subsets of the target universe, and is rebuilt once
per available set. Association-list lookup is deliberately explicit: its
comparison count is at most `4^r` per row, rather than claiming constant-time
access. Thus the checked abstract-operation bound is `O(m * 4^r)`. This is
not a bit-machine runtime theorem; set and integer operations still need an
implementation cost bound. No powerset of the available family is searched.
-/

namespace Sudoku.SmallCoverDP

variable {E U : Type*} [DecidableEq E] [DecidableEq U]

/-- Requirements covered by a selected list of sets. -/
def covered (edge : E → Finset U) : List E → Finset U
  | [] => ∅
  | e :: es => edge e ∪ covered edge es

/-- Additive objective, including a consistent tie-breaking perturbation. -/
def cost (weight : E → ℕ) (chosen : List E) : ℕ :=
  (chosen.map weight).sum

/-- Mathematical recurrence; `run` below materializes each level. -/
def value (edge : E → Finset U) (weight : E → ℕ) : List E → Finset U → ℕ∞
  | [], x => if x = ∅ then 0 else ⊤
  | e :: es, x => min (value edge weight es x)
      ((weight e : ℕ∞) + value edge weight es (x \ edge e))

/-- The recurrence never exceeds the weight of any covering sublist. -/
theorem value_le_cost (edge : E → Finset U) (weight : E → ℕ)
    (available chosen : List E) (x : Finset U)
    (hsub : chosen.Sublist available) (hcover : x ⊆ covered edge chosen) :
    value edge weight available x ≤ (cost weight chosen : ℕ∞) := by
  induction available generalizing chosen x with
  | nil =>
    have hc : chosen = [] := List.sublist_nil.mp hsub
    subst chosen
    have hx : x = ∅ := Finset.subset_empty.mp hcover
    simp [value, hx, cost]
  | cons e es ih =>
    rcases List.sublist_cons_iff.mp hsub with hskip | ⟨cs, rfl, htake⟩
    · exact (min_le_left _ _).trans (ih chosen x hskip hcover)
    · have hx : x \ edge e ⊆ covered edge cs := by
        intro u hu
        have hux := Finset.mem_sdiff.mp hu
        exact (Finset.mem_union.mp (hcover hux.1)).resolve_left hux.2
      calc
        value edge weight (e :: es) x ≤
            (weight e : ℕ∞) + value edge weight es (x \ edge e) := min_le_right _ _
        _ ≤ (weight e : ℕ∞) + (cost weight cs : ℕ∞) :=
          add_le_add_right (ih cs _ htake hx) _
        _ = (cost weight (e :: cs) : ℕ∞) := by simp [cost]

/-- Every finite value is attained by an actual sublist of the input. -/
theorem value_attained (edge : E → Finset U) (weight : E → ℕ)
    (available : List E) (x : Finset U)
    (hfinite : value edge weight available x ≠ ⊤) :
    ∃ chosen : List E, chosen.Sublist available ∧ x ⊆ covered edge chosen ∧
      (cost weight chosen : ℕ∞) = value edge weight available x := by
  induction available generalizing x with
  | nil =>
    by_cases hx : x = ∅
    · exact ⟨[], List.Sublist.refl _, by simp [hx, covered], by simp [value, hx, cost]⟩
    · simp [value, hx] at hfinite
  | cons e es ih =>
    by_cases hle : value edge weight es x ≤
        (weight e : ℕ∞) + value edge weight es (x \ edge e)
    · have hv : value edge weight (e :: es) x = value edge weight es x := min_eq_left hle
      obtain ⟨chosen, hs, hc, hw⟩ := ih x (by rwa [hv] at hfinite)
      exact ⟨chosen, hs.cons e, hc, hw.trans hv.symm⟩
    · have hv : value edge weight (e :: es) x =
          (weight e : ℕ∞) + value edge weight es (x \ edge e) := min_eq_right (le_of_not_ge hle)
      have htail : value edge weight es (x \ edge e) ≠ ⊤ := by
        intro ht
        apply hfinite
        simp [hv, ht]
      obtain ⟨chosen, hs, hc, hw⟩ := ih _ htail
      refine ⟨e :: chosen, hs.cons_cons e, ?_, ?_⟩
      · intro u hu
        simp only [covered, Finset.mem_union]
        by_cases he : u ∈ edge e
        · exact Or.inl he
        · exact Or.inr (hc (Finset.mem_sdiff.mpr ⟨hu, he⟩))
      · rw [hv, ← hw]
        simp [cost]

theorem value_le_iff (edge : E → Finset U) (weight : E → ℕ)
    (available : List E) (x : Finset U) (budget : ℕ) :
    value edge weight available x ≤ (budget : ℕ∞) ↔
      ∃ chosen : List E, chosen.Sublist available ∧ x ⊆ covered edge chosen ∧
        cost weight chosen ≤ budget := by
  constructor
  · intro h
    have hf : value edge weight available x ≠ ⊤ := by
      obtain ⟨v, hv, _⟩ := ENat.le_natCast_iff.mp h
      simp [hv]
    obtain ⟨chosen, hs, hc, hw⟩ := value_attained edge weight available x hf
    exact ⟨chosen, hs, hc, ENat.natCast_le_natCast.mp (hw.trans_le h)⟩
  · rintro ⟨chosen, hs, hc, hw⟩
    exact (value_le_cost edge weight available chosen x hs hc).trans
      (ENat.natCast_le_natCast.mpr hw)

/-- Association-list read with its actual key-comparison count. -/
def read (x : Finset U) : List (Finset U × ℕ∞) → ℕ∞ × ℕ
  | [] => (⊤, 0)
  | (y, v) :: rest => if x = y then (v, 1) else
      let ans := read x rest
      (ans.1, ans.2 + 1)

theorem read_comparisons_le (x : Finset U) (table : List (Finset U × ℕ∞)) :
    (read x table).2 ≤ table.length := by
  induction table with
  | nil => simp [read]
  | cons p rest ih =>
    rcases p with ⟨y,v⟩
    simp only [read, List.length_cons]
    split <;> simp_all only [Prod.snd] <;> omega

theorem read_graph (xs : List (Finset U)) (f : Finset U → ℕ∞)
    (x : Finset U) (hx : x ∈ xs) :
    (read x (xs.map (fun y => (y, f y)))).1 = f x := by
  induction xs with
  | nil => simp at hx
  | cons y ys ih =>
    simp only [List.mem_cons] at hx
    simp only [List.map_cons, read]
    split
    · next h => simpa [h]
    · next h => exact ih (hx.resolve_left h)

/-- Rebuild one complete table, charging two reads and one min-plus operation
per subset. The source table is an already materialized list. -/
def step (edge : Finset U) (weight : ℕ) (old : List (Finset U × ℕ∞)) :
    List (Finset U) → List (Finset U × ℕ∞) × ℕ
  | [] => ([], 0)
  | x :: xs =>
    let a := read x old
    let b := read (x \ edge) old
    let tail := step edge weight old xs
    ((x, min a.1 ((weight : ℕ∞) + b.1)) :: tail.1,
      a.2 + b.2 + 1 + tail.2)

theorem step_table (edge : Finset U) (weight : ℕ)
    (old : List (Finset U × ℕ∞)) (xs : List (Finset U)) :
    (step edge weight old xs).1 = xs.map (fun x =>
      (x, min (read x old).1 ((weight : ℕ∞) + (read (x \ edge) old).1))) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [step, List.map_cons, ih]

theorem step_work_le (edge : Finset U) (weight : ℕ)
    (old : List (Finset U × ℕ∞)) (xs : List (Finset U)) :
    (step edge weight old xs).2 ≤ xs.length * (2 * old.length + 1) := by
  induction xs with
  | nil => simp [step]
  | cons x xs ih =>
    have ha := read_comparisons_le x old
    have hb := read_comparisons_le (x \ edge) old
    simp only [step, List.length_cons]
    calc
      _ ≤ old.length + old.length + 1 + xs.length * (2 * old.length + 1) := by omega
      _ = _ := by ring

/-- Executable engine with a supplied list of states. In particular this
avoids the noncomputable ordering operation `Finset.toList`. -/
def runStates (states : List (Finset U)) (edge : E → Finset U) (weight : E → ℕ) :
    List E → List (Finset U × ℕ∞) × ℕ
  | [] => (states.map (fun x => (x, if x = ∅ then 0 else ⊤)), states.length)
  | e :: es =>
    let old := runStates states edge weight es
    let next := step (edge e) (weight e) old.1 states
    (next.1, old.2 + next.2)

theorem runStates_table (states : List (Finset U)) (edge : E → Finset U)
    (weight : E → ℕ) (available : List E)
    (hclosed : ∀ x ∈ states, ∀ e ∈ available, x \ edge e ∈ states) :
    (runStates states edge weight available).1 =
      states.map (fun x => (x, value edge weight available x)) := by
  induction available with
  | nil => rfl
  | cons e es ih =>
    have ht : ∀ x ∈ states, ∀ a ∈ es, x \ edge a ∈ states :=
      fun x hx a ha => hclosed x hx a (List.mem_cons_of_mem _ ha)
    simp only [runStates, step_table, ih ht]
    apply List.map_congr_left
    intro x hx
    rw [read_graph _ _ _ hx, read_graph _ _ _ (hclosed x hx e (by simp))]
    rfl

theorem runStates_length (states : List (Finset U)) (edge : E → Finset U)
    (weight : E → ℕ) (available : List E) :
    (runStates states edge weight available).1.length = states.length := by
  cases available <;> simp [runStates, step_table]

theorem runStates_work_le (states : List (Finset U)) (edge : E → Finset U)
    (weight : E → ℕ) (available : List E) :
    (runStates states edge weight available).2 ≤ states.length +
      available.length * (states.length * (2 * states.length + 1)) := by
  induction available with
  | nil => simp [runStates]
  | cons e es ih =>
    have hs := step_work_le (edge e) (weight e)
      (runStates states edge weight es).1 states
    rw [runStates_length] at hs
    simp only [runStates, List.length_cons]
    calc
      _ ≤ (states.length + es.length * (states.length * (2 * states.length + 1))) +
          states.length * (2 * states.length + 1) := Nat.add_le_add ih hs
      _ = _ := by ring

/-- Computable enumeration of subsets of an explicitly listed small universe.
Repeated universe elements may cause repeated table rows but do not affect
correctness; the size bound uses the supplied list length. -/
def listStates (target : List U) : List (Finset U) :=
  target.sublists.map List.toFinset

theorem mem_listStates (target : List U) (x : Finset U) :
    x ∈ listStates target ↔ x ⊆ target.toFinset := by
  constructor
  · intro hx
    obtain ⟨ys, hy, rfl⟩ := List.mem_map.mp hx
    intro u hu
    exact List.mem_toFinset.mpr ((List.mem_sublists.mp hy).subset (List.mem_toFinset.mp hu))
  · intro hx
    let ys := target.filter (fun u => u ∈ x)
    have heq : ys.toFinset = x := by
      ext u
      simp only [List.mem_toFinset, ys, List.mem_filter, decide_eq_true_eq]
      exact ⟨fun h => h.2, fun h => ⟨List.mem_toFinset.mp (hx h), h⟩⟩
    exact List.mem_map.mpr ⟨ys, List.mem_sublists.mpr (List.filter_sublist), heq⟩

theorem listStates_length (target : List U) :
    (listStates target).length = 2 ^ target.length := by
  simp [listStates, List.length_sublists]

/-- Fully executable solver from explicit lists. The counter includes table
work and the final table read. It does not charge the initial subset listing. -/
def solveList (target : List U) (edge : E → Finset U) (weight : E → ℕ)
    (available : List E) : ℕ∞ × ℕ :=
  let table := runStates (listStates target) edge weight available
  let answer := read target.toFinset table.1
  (answer.1, table.2 + answer.2)

theorem solveList_value (target : List U) (edge : E → Finset U) (weight : E → ℕ)
    (available : List E) :
    (solveList target edge weight available).1 = value edge weight available target.toFinset := by
  have hc : ∀ x ∈ listStates target, ∀ e ∈ available, x \ edge e ∈ listStates target := by
    intro x hx e _
    exact (mem_listStates _ _).mpr (Finset.sdiff_subset.trans ((mem_listStates _ _).mp hx))
  simp only [solveList, runStates_table _ _ _ _ hc]
  exact read_graph _ _ _ ((mem_listStates _ _).mpr (Finset.Subset.refl _))

theorem solveList_correct (target : List U) (edge : E → Finset U) (weight : E → ℕ)
    (available : List E) (budget : ℕ) :
    (solveList target edge weight available).1 ≤ (budget : ℕ∞) ↔
      ∃ chosen : List E, chosen.Sublist available ∧ target.toFinset ⊆ covered edge chosen ∧
        cost weight chosen ≤ budget := by
  rw [solveList_value]
  exact value_le_iff edge weight available target.toFinset budget

theorem solveList_work_le (target : List U) (edge : E → Finset U) (weight : E → ℕ)
    (available : List E) :
    (solveList target edge weight available).2 ≤
      2 * 2 ^ target.length + available.length *
        (2 ^ target.length * (2 * 2 ^ target.length + 1)) := by
  have hr := runStates_work_le (listStates target) edge weight available
  have hl := read_comparisons_le target.toFinset
    (runStates (listStates target) edge weight available).1
  rw [runStates_length] at hl
  rw [listStates_length] at hr hl
  simp only [solveList]
  omega

/-- A simple exponential envelope for the explicit table-operation counter. -/
theorem solveList_work_le_four_pow (target : List U) (edge : E → Finset U)
    (weight : E → ℕ) (available : List E) :
    (solveList target edge weight available).2 ≤
      (3 * available.length + 2) * 4 ^ target.length := by
  have h := solveList_work_le target edge weight available
  have hp : 1 ≤ 2 ^ target.length := Nat.one_le_pow _ _ (by decide)
  have heq : 4 ^ target.length = (2 ^ target.length) ^ 2 := by
    rw [← pow_mul, Nat.mul_comm target.length 2, pow_mul]
    rfl
  rw [heq]
  calc
    _ ≤ 2 * 2 ^ target.length + available.length *
        (2 ^ target.length * (2 * 2 ^ target.length + 1)) := h
    _ ≤ (3 * available.length + 2) * (2 ^ target.length) ^ 2 := by
      have hp' : 2 ^ target.length ≤ (2 ^ target.length) ^ 2 := by
        simpa only [pow_two, mul_one] using Nat.mul_le_mul_left (2 ^ target.length) hp
      have hm := Nat.mul_le_mul_left available.length hp'
      nlinarith

/-- Eager subset-table recursion. Each preceding table is evaluated once and
then used for every state of the next table. -/
noncomputable def run (target : Finset U) (edge : E → Finset U) (weight : E → ℕ) :
    List E → List (Finset U × ℕ∞) × ℕ
  | [] =>
    let states := target.powerset.toList
    (states.map (fun x => (x, if x = ∅ then 0 else ⊤)), states.length)
  | e :: es =>
    let old := run target edge weight es
    let next := step (edge e) (weight e) old.1 target.powerset.toList
    (next.1, old.2 + next.2)

theorem run_table (target : Finset U) (edge : E → Finset U) (weight : E → ℕ)
    (available : List E) :
    (run target edge weight available).1 = target.powerset.toList.map
      (fun x => (x, value edge weight available x)) := by
  induction available with
  | nil => rfl
  | cons e es ih =>
    simp only [run, step_table, ih]
    apply List.map_congr_left
    intro x hx
    have hx' : x ⊆ target := Finset.mem_powerset.mp (Finset.mem_toList.mp hx)
    have hd : x \ edge e ∈ target.powerset.toList :=
      Finset.mem_toList.mpr (Finset.mem_powerset.mpr ((Finset.sdiff_subset).trans hx'))
    rw [read_graph _ _ _ hx, read_graph _ _ _ hd]
    rfl

theorem run_table_length (target : Finset U) (edge : E → Finset U) (weight : E → ℕ)
    (available : List E) : (run target edge weight available).1.length = 2 ^ target.card := by
  rw [run_table]
  simp

/-- Count of actual table operations, including association-list lookup
comparisons. Arithmetic and finite-set operations are counted as single units. -/
theorem run_work_le (target : Finset U) (edge : E → Finset U) (weight : E → ℕ)
    (available : List E) :
    (run target edge weight available).2 ≤
      2 ^ target.card + available.length *
        (2 ^ target.card * (2 * 2 ^ target.card + 1)) := by
  induction available with
  | nil => simp [run]
  | cons e es ih =>
    have hs := step_work_le (edge e) (weight e) (run target edge weight es).1
      target.powerset.toList
    rw [run_table_length] at hs
    simp only [Finset.length_toList, Finset.card_powerset] at hs
    simp only [run, List.length_cons]
    calc
      _ ≤ (2 ^ target.card + es.length *
        (2 ^ target.card * (2 * 2 ^ target.card + 1))) +
        2 ^ target.card * (2 * 2 ^ target.card + 1) := Nat.add_le_add ih hs
      _ = _ := by ring

/-- Retrieve the optimum cost after filling the table. -/
noncomputable def solve (target : Finset U) (edge : E → Finset U) (weight : E → ℕ)
    (available : List E) : ℕ∞ × ℕ :=
  let table := run target edge weight available
  let answer := read target table.1
  (answer.1, table.2 + answer.2)

theorem solve_value (target : Finset U) (edge : E → Finset U) (weight : E → ℕ)
    (available : List E) :
    (solve target edge weight available).1 = value edge weight available target := by
  simp only [solve, run_table]
  apply read_graph
  simp

/-- End-to-end correctness for the materialized table, including infeasible
instances: finite budget acceptance is precisely the existence of a cover. -/
theorem solve_correct (target : Finset U) (edge : E → Finset U) (weight : E → ℕ)
    (available : List E) (budget : ℕ) :
    (solve target edge weight available).1 ≤ (budget : ℕ∞) ↔
      ∃ chosen : List E, chosen.Sublist available ∧ target ⊆ covered edge chosen ∧
        cost weight chosen ≤ budget := by
  rw [solve_value]
  exact value_le_iff edge weight available target budget

theorem solve_work_le (target : Finset U) (edge : E → Finset U) (weight : E → ℕ)
    (available : List E) :
    (solve target edge weight available).2 ≤
      2 * 2 ^ target.card + available.length *
        (2 ^ target.card * (2 * 2 ^ target.card + 1)) := by
  have hr := run_work_le target edge weight available
  have hl := read_comparisons_le target (run target edge weight available).1
  rw [run_table_length] at hl
  simp only [solve]
  omega

end Sudoku.SmallCoverDP
