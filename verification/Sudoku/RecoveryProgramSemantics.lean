import Sudoku.RestrictedCoverSearch
import Sudoku.RecoveryProgramMask
import Mathlib.Data.List.Forall2
import Mathlib.Data.List.Range

/-!
# Stable-position Boolean-mask deletion search

The sweep visits one original bit position at a time. Its processed prefix is
stored in reverse order, as in the stack implementation. Deleting a candidate
changes its bit to `false`; it never renumbers any remaining candidate.

`traceCost` sums the charges of the precise queries made by this recursion.
It does not assert that a supplied charge measures a machine: the executing
controller separately proves that connection.
-/

namespace Sudoku.RecoveryProgramSemantics

abbrev Mask := List Bool

/-- Bitwise inclusion, including equality of the lengths. -/
def Submask (left right : Mask) : Prop :=
  List.Forall₂ (fun a b => a = true → b = true) left right

theorem Submask.refl (mask : Mask) : Submask mask mask := by
  induction mask with
  | nil => exact .nil
  | cons bit rest ih => exact .cons (fun h => h) ih

theorem Submask.trans {a b c : Mask} (hab : Submask a b) (hbc : Submask b c) :
    Submask a c := by
  induction hab generalizing c with
  | nil => cases hbc; exact .nil
  | cons hhead htail ih =>
    cases hbc with
    | cons hhead' htail' => exact .cons (fun h => hhead' (hhead h)) (ih htail')

theorem Submask.length_eq {left right : Mask} (h : Submask left right) :
    left.length = right.length := List.Forall₂.length_eq h

theorem Submask.append {a b c d : Mask} (hab : Submask a b) (hcd : Submask c d) :
    Submask (a ++ c) (b ++ d) := List.rel_append hab hcd

theorem Submask.selected_subset {left right : Mask} (h : Submask left right) :
    RecoveryProgramMask.selected left ⊆ RecoveryProgramMask.selected right :=
  RecoveryProgramMask.selected_subset_of_forall₂ h

/-- Rebuild the full current membership word from its two stack segments. -/
def current (prefixRev todo : Mask) : Mask := prefixRev.reverse ++ todo

def query (prefixRev tail : Mask) : Mask := current prefixRev (false :: tail)

def nextBit (backend : Mask → Bool) (prefixRev : Mask) (head : Bool) (tail : Mask) : Bool :=
  head && !(backend (query prefixRev tail))

theorem nextBit_eq (backend : Mask → Bool) (prefixRev : Mask) (head : Bool) (tail : Mask) :
    nextBit backend prefixRev head tail =
      if backend (query prefixRev tail) then false else head := by
  unfold nextBit
  cases backend (query prefixRev tail) <;> cases head <;> rfl

/-- The processed prefix is accumulated in reverse order. Every position,
including an already absent candidate, receives exactly one deletion query. -/
def run (backend : Mask → Bool) (prefixRev : Mask) : Mask → Mask
  | [] => prefixRev.reverse
  | head :: tail => run backend (nextBit backend prefixRev head tail :: prefixRev) tail

/-- The actual query order of `run`. -/
def queries (backend : Mask → Bool) (prefixRev : Mask) : Mask → List Mask
  | [] => []
  | head :: tail => query prefixRev tail ::
      queries backend (nextBit backend prefixRev head tail :: prefixRev) tail

def traceCost (backend : Mask → Bool) (charge : Mask → ℕ) (prefixRev : Mask) : Mask → ℕ
  | [] => 0
  | head :: tail => charge (query prefixRev tail) +
      traceCost backend charge (nextBit backend prefixRev head tail :: prefixRev) tail

def solve (backend : Mask → Bool) (initial : Mask) : Option Mask :=
  if backend initial then some (run backend [] initial) else none

def totalTraceCost (backend : Mask → Bool) (charge : Mask → ℕ) (initial : Mask) : ℕ :=
  charge initial + if backend initial then traceCost backend charge [] initial else 0

theorem current_cons (bit : Bool) (prefixRev tail : Mask) :
    current (bit :: prefixRev) tail = current prefixRev (bit :: tail) := by
  simp [current, List.reverse_cons, List.append_assoc]

theorem query_submask (prefixRev : Mask) (head : Bool) (tail : Mask) :
    Submask (query prefixRev tail) (current prefixRev (head :: tail)) := by
  exact (Submask.refl _).append (.cons (by simp) (Submask.refl _))

theorem next_submask (backend : Mask → Bool) (prefixRev : Mask)
    (head : Bool) (tail : Mask) :
    Submask (current (nextBit backend prefixRev head tail :: prefixRev) tail)
      (current prefixRev (head :: tail)) := by
  rw [current_cons]
  apply (Submask.refl _).append
  refine .cons ?_ (Submask.refl _)
  cases head <;> simp [nextBit]

theorem run_submask (backend : Mask → Bool) (prefixRev todo : Mask) :
    Submask (run backend prefixRev todo) (current prefixRev todo) := by
  induction todo generalizing prefixRev with
  | nil => simpa [run, current] using Submask.refl prefixRev.reverse
  | cons head tail ih =>
    exact (ih _).trans (next_submask backend prefixRev head tail)

theorem run_length (backend : Mask → Bool) (prefixRev todo : Mask) :
    (run backend prefixRev todo).length = prefixRev.length + todo.length := by
  simpa [current] using (run_submask backend prefixRev todo).length_eq

/-- Rejected or accepted deletions never alter already processed bits. -/
theorem run_prefix (backend : Mask → Bool) (prefixRev todo : Mask) :
    ∃ suffix, run backend prefixRev todo = prefixRev.reverse ++ suffix ∧
      Submask suffix todo := by
  induction todo generalizing prefixRev with
  | nil => exact ⟨[], by simp [run], .nil⟩
  | cons head tail ih =>
    obtain ⟨suffix, heq, hsub⟩ := ih (nextBit backend prefixRev head tail :: prefixRev)
    refine ⟨nextBit backend prefixRev head tail :: suffix, ?_, .cons ?_ hsub⟩
    · simpa [run, List.reverse_cons, List.append_assoc] using heq
    · cases head <;> simp [nextBit]

theorem queries_length (backend : Mask → Bool) (prefixRev todo : Mask) :
    (queries backend prefixRev todo).length = todo.length := by
  induction todo generalizing prefixRev with
  | nil => rfl
  | cons head tail ih => simp only [queries, List.length_cons, ih]

theorem queries_submask (backend : Mask → Bool) (prefixRev todo : Mask)
    (word : Mask) (hword : word ∈ queries backend prefixRev todo) :
    Submask word (current prefixRev todo) := by
  induction todo generalizing prefixRev with
  | nil => simp [queries] at hword
  | cons head tail ih =>
    simp only [queries, List.mem_cons] at hword
    rcases hword with rfl | hword
    · exact query_submask _ _ _
    · exact (ih _ hword).trans (next_submask backend prefixRev head tail)

theorem traceCost_eq_sum (backend : Mask → Bool) (charge : Mask → ℕ)
    (prefixRev todo : Mask) :
    traceCost backend charge prefixRev todo =
      ((queries backend prefixRev todo).map charge).sum := by
  induction todo generalizing prefixRev with
  | nil => rfl
  | cons head tail ih => simp only [traceCost, queries, List.map_cons, List.sum_cons, ih]

/-- Each query is a submask of the same fixed original mask. -/
theorem traceCost_le (backend : Mask → Bool) (charge : Mask → ℕ)
    (initial : Mask) (T : ℕ) (hbound : ∀ word, Submask word initial → charge word ≤ T)
    (prefixRev todo : Mask) (hcurrent : Submask (current prefixRev todo) initial) :
    traceCost backend charge prefixRev todo ≤ todo.length * T := by
  induction todo generalizing prefixRev with
  | nil => simp [traceCost]
  | cons head tail ih =>
    have hquery := hbound _ ((query_submask prefixRev head tail).trans hcurrent)
    have hrest := ih _ ((next_submask backend prefixRev head tail).trans hcurrent)
    simp only [traceCost, List.length_cons, Nat.add_mul, Nat.one_mul]
    omega

theorem totalTraceCost_le (backend : Mask → Bool) (charge : Mask → ℕ)
    (initial : Mask) (T : ℕ) (hbound : ∀ word, Submask word initial → charge word ≤ T) :
    totalTraceCost backend charge initial ≤ (initial.length + 1) * T := by
  have hi := hbound initial (Submask.refl initial)
  have hr := traceCost_le backend charge initial T hbound [] initial
    (by simpa [current] using Submask.refl initial)
  simp only [totalTraceCost, Nat.add_mul, Nat.one_mul]
  split <;> omega

theorem solve_some_submask (backend : Mask → Bool) (initial result : Mask)
    (hresult : solve backend initial = some result) : Submask result initial := by
  simp only [solve] at hresult
  split at hresult
  · have heq : run backend [] initial = result := Option.some.inj hresult
    rw [← heq]
    simpa [current] using run_submask backend [] initial
  · simp at hresult

theorem solve_some_length (backend : Mask → Bool) (initial result : Mask)
    (hresult : solve backend initial = some result) : result.length = initial.length :=
  (solve_some_submask backend initial result hresult).length_eq

/-- One answer bit followed, on success, by the unchanged-length final mask. -/
def outputWire (backend : Mask → Bool) (initial : Mask) : List Bool :=
  if backend initial then true :: run backend [] initial else [false]

theorem outputWire_length_le (backend : Mask → Bool) (initial : Mask) :
    (outputWire backend initial).length ≤ initial.length + 1 := by
  unfold outputWire
  split <;> simp [run_length]

theorem outputWire_of_some (backend : Mask → Bool) (initial result : Mask)
    (hresult : solve backend initial = some result) :
    outputWire backend initial = true :: result := by
  simp only [solve] at hresult
  unfold outputWire
  split at hresult
  · next h =>
    simp only [h, ↓reduceIte, Option.some.injEq] at hresult ⊢
    rw [hresult]
  · simp at hresult

theorem outputWire_of_none (backend : Mask → Bool) (initial : Mask)
    (hresult : solve backend initial = none) : outputWire backend initial = [false] := by
  simp only [solve] at hresult
  unfold outputWire
  split at hresult
  · simp at hresult
  · next h => simp only [h, Bool.false_eq_true, ↓reduceIte]

theorem outputWire_eq_true_cons_iff (backend : Mask → Bool) (initial result : Mask) :
    outputWire backend initial = true :: result ↔ solve backend initial = some result := by
  by_cases h : backend initial = true <;> simp [outputWire, solve, h]

theorem outputWire_eq_false_iff (backend : Mask → Bool) (initial : Mask) :
    outputWire backend initial = [false] ↔ solve backend initial = none := by
  by_cases h : backend initial = true <;> simp [outputWire, solve, h]

theorem run_feasible (backend : Mask → Bool) (prefixRev todo : Mask)
    (hcurrent : backend (current prefixRev todo) = true) :
    backend (run backend prefixRev todo) = true := by
  induction todo generalizing prefixRev with
  | nil => simpa [run, current] using hcurrent
  | cons head tail ih =>
    apply ih
    rw [current_cons]
    by_cases hquery : backend (query prefixRev tail) = true
    · rw [nextBit_eq]
      simp only [hquery, ↓reduceIte]
      exact hquery
    · have hfalse := Bool.eq_false_iff.mpr hquery
      simpa [nextBit, hfalse] using hcurrent

/-- Agreement on words of the original fixed length suffices. A backend is
never asked to interpret a different number of candidate positions. -/
theorem run_congr_of_length (first second : Mask → Bool) (n : ℕ)
    (hagree : ∀ word, word.length = n → first word = second word)
    (prefixRev todo : Mask) (hlen : prefixRev.length + todo.length = n) :
    run first prefixRev todo = run second prefixRev todo := by
  induction todo generalizing prefixRev with
  | nil => rfl
  | cons head tail ih =>
    have hquery : first (query prefixRev tail) = second (query prefixRev tail) := by
      apply hagree
      simpa [query, current] using hlen
    have hnext : nextBit first prefixRev head tail =
        nextBit second prefixRev head tail := by simp only [nextBit, hquery]
    simp only [run, hnext]
    apply ih
    simpa only [List.length_cons, Nat.add_assoc, Nat.add_comm 1] using hlen

open RecoveryProgramMask in
/-- The list program is exactly ordinary finite-set deletion on permanent
positions, even when the initial word already contains absent candidates. -/
theorem run_selected (oracle : Finset ℕ → Bool) (prefixRev todo : Mask) :
    selected (run (fun word => oracle (selected word)) prefixRev todo) =
      (CoverSearch.run oracle (List.range' prefixRev.length todo.length)
        (selected (current prefixRev todo))).1 := by
  induction todo generalizing prefixRev with
  | nil => simp [run, CoverSearch.run, current]
  | cons head tail ih =>
    have hquery : selected (query prefixRev tail) =
        (selected (current prefixRev (head :: tail))).erase prefixRev.length :=
      selected_query prefixRev tail head
    have hnext : selected (current
        (nextBit (fun word => oracle (selected word)) prefixRev head tail :: prefixRev)
        tail) =
        if oracle ((selected (current prefixRev (head :: tail))).erase prefixRev.length)
        then (selected (current prefixRev (head :: tail))).erase prefixRev.length
        else selected (current prefixRev (head :: tail)) := by
      rw [current_cons, nextBit_eq]
      change selected (prefixRev.reverse ++
        (if oracle (selected (query prefixRev tail)) then false else head) :: tail) = _
      rw [selected_next, hquery]
      rfl
    rw [run, ih]
    simp only [List.length_cons, List.range'_succ, CoverSearch.run, hnext]

open RecoveryProgramMask in
/-- Interpret a native mask backend as a finite-set oracle at the one fixed
input length. This conversion only re-encodes the same candidate positions. -/
def indexedOracle (backend : Mask → Bool) (count : ℕ) (chosen : Finset ℕ) : Bool :=
  backend (maskOf count chosen)

open RecoveryProgramMask in
theorem indexedOracle_selected (backend : Mask → Bool) (count : ℕ) (mask : Mask)
    (hlen : mask.length = count) :
    indexedOracle backend count (selected mask) = backend mask := by
  subst count
  simp [indexedOracle, maskOf_selected]

open RecoveryProgramMask in
/-- Both the initial decision and every deletion query have the same meaning
as the finite-set recovery proof; no correctness outside that family is used. -/
theorem solve_selected (backend : Mask → Bool) (initial : Mask) :
    (solve backend initial).map selected =
      (CostedCoverSearch.solve
        (fun chosen => (indexedOracle backend initial.length chosen, 0))
        (List.range initial.length) (selected initial)).1 := by
  have hagree : ∀ word, word.length = initial.length →
      backend word = indexedOracle backend initial.length (selected word) := by
    intro word hword
    exact (indexedOracle_selected backend initial.length word hword).symm
  have hrun := run_congr_of_length backend
    (fun word => indexedOracle backend initial.length (selected word)) initial.length
    hagree [] initial (by simp)
  have hselected := run_selected (indexedOracle backend initial.length) [] initial
  rw [← hrun] at hselected
  have hfirst := indexedOracle_selected backend initial.length initial rfl
  have hr : selected (run backend [] initial) =
      (CoverSearch.run (indexedOracle backend initial.length) (List.range initial.length)
        (selected initial)).1 := by
    simpa only [List.length_nil, current, List.reverse_nil, List.nil_append,
      List.range_eq_range'] using hselected
  by_cases h : backend initial = true
  · simpa only [solve, CostedCoverSearch.solve, hfirst, h, ↓reduceIte,
      Option.map_some, CostedCoverSearch.result_eq] using congrArg some hr
  · simp [solve, CostedCoverSearch.solve, hfirst, h]

open RecoveryProgramMask in
/-- A correct local decision backend yields an actual bounded cover. The
correctness premise ranges only over subfamilies of the original input. -/
theorem solve_some_correct (backend : Mask → Bool) (initial result : Mask)
    (budget : ℕ) (Covers : Finset ℕ → Prop)
    (hcorrect : ∀ available ⊆ selected initial,
      backend (maskOf initial.length available) = true ↔
        ∃ chosen ⊆ available, chosen.card ≤ budget ∧ Covers chosen)
    (hresult : solve backend initial = some result) :
    selected result ⊆ selected initial ∧
      (selected result).card ≤ budget ∧ Covers (selected result) := by
  have heq := solve_selected backend initial
  rw [hresult, Option.map_some] at heq
  exact RestrictedCoverSearch.solve_some_correct
    (fun chosen => (indexedOracle backend initial.length chosen, 0)) (selected initial)
    budget Covers hcorrect (List.range initial.length) (selected result)
    (fun index hindex => List.mem_range.mpr (selected_membership_lt hindex)) heq.symm

open RecoveryProgramMask in
theorem solve_none_iff (backend : Mask → Bool) (initial : Mask)
    (budget : ℕ) (Covers : Finset ℕ → Prop)
    (hcorrect : ∀ available ⊆ selected initial,
      backend (maskOf initial.length available) = true ↔
        ∃ chosen ⊆ available, chosen.card ≤ budget ∧ Covers chosen) :
    solve backend initial = none ↔
      ¬ ∃ chosen ⊆ selected initial, chosen.card ≤ budget ∧ Covers chosen := by
  have heq := solve_selected backend initial
  have hnone := RestrictedCoverSearch.solve_none_iff
    (fun chosen => (indexedOracle backend initial.length chosen, 0)) (selected initial)
    budget Covers hcorrect (List.range initial.length)
  rw [← heq] at hnone
  simpa only [Option.map_eq_none_iff] using hnone

end Sudoku.RecoveryProgramSemantics
