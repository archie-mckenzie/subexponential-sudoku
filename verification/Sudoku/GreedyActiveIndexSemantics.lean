import Sudoku.GreedyIndexRecordsProgram
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.OfFn

/-!
The active-set indicator is read in ordinary coordinate order by the fixed
index-record generator. Its resulting unary records represent exactly the
increasing list of active vertices. This module identifies the actual
encoded output; it does not charge sorting as a free machine operation.
The executable generator itself creates these records directly from the mask.
-/

namespace Sudoku.GreedyActiveIndexSemantics

open OAI.Algorithms.SubexponentialSAT
open GreedyIndexRecordsProgram

/-- Input orientation for the forward-scanning index-record program. -/
def mask {m : ℕ} (s : Finset (Fin m)) : List Bool :=
  List.ofFn (fun v : Fin m => decide (v ∈ s))

/-- The semantic candidate order; the machine obtains this order by scanning
coordinates, rather than by invoking an uncharged sort. -/
def candidates {m : ℕ} (s : Finset (Fin m)) : List (Fin m) :=
  s.sort (· ≤ ·)

@[simp] theorem mask_length {m : ℕ} (s : Finset (Fin m)) : (mask s).length = m := by
  simp [mask]

@[simp] theorem candidates_mem {m : ℕ} (s : Finset (Fin m)) (v : Fin m) :
    v ∈ candidates s ↔ v ∈ s := by
  simp [candidates]

@[simp] theorem candidates_toFinset {m : ℕ} (s : Finset (Fin m)) :
    (candidates s).toFinset = s := by
  simp [candidates]

@[simp] theorem candidates_length {m : ℕ} (s : Finset (Fin m)) :
    (candidates s).length = s.card := by
  simp [candidates]

theorem candidates_nodup {m : ℕ} (s : Finset (Fin m)) : (candidates s).Nodup := by
  simp [candidates]

theorem candidates_sorted {m : ℕ} (s : Finset (Fin m)) :
    (candidates s).Pairwise (· < ·) :=
  s.sortedLT_sort.pairwise

theorem candidate_values_sorted {m : ℕ} (s : Finset (Fin m)) :
    ((candidates s).map (fun v => v.val)).Pairwise (· < ·) := by
  rw [List.pairwise_map]
  exact candidates_sorted s

/-- The index generator selects precisely the set's vertices, with the
same increasing order used by the greedy tie-breaking rule. -/
theorem selectedIndices_eq_candidates {m : ℕ} (s : Finset (Fin m)) :
    selectedIndices 0 (mask s) = (candidates s).map (fun v => v.val) := by
  apply (selectedIndices_sorted 0 (mask s)).eq_of_mem_iff (candidate_values_sorted s)
  intro i
  rw [List.mem_map]
  by_cases hi : i < m
  · have hm : i ∈ selectedIndices 0 (mask s) ↔ (⟨i, hi⟩ : Fin m) ∈ s := by
      simpa [mask, hi] using selectedIndices_mem 0 (mask s) i
    rw [hm]
    constructor
    · intro hv
      exact ⟨⟨i, hi⟩, (candidates_mem s _).mpr hv, rfl⟩
    · rintro ⟨v, hv, he⟩
      have heq : v = (⟨i, hi⟩ : Fin m) := Fin.ext he
      simpa only [heq] using (candidates_mem s v).mp hv
  · have hm : i ∉ selectedIndices 0 (mask s) := by
      simpa [mask, hi] using selectedIndices_mem 0 (mask s) i
    constructor
    · intro h
      exact False.elim (hm h)
    · rintro ⟨v, _, he⟩
      exact False.elim (hi (he ▸ v.isLt))

/-- Exact false-unary syntax produced by the actual mask scanner. -/
theorem records_eq_candidates {m : ℕ} (s : Finset (Fin m)) :
    records 0 (mask s) = (candidates s).map (fun v => unary v.val) := by
  simpa only [records_eq_map, List.map_map, Function.comp_def] using
    congrArg (List.map unary) (selectedIndices_eq_candidates s)

private theorem selectedIndices_length_eq_count (k : ℕ) (bits : List Bool) :
    (selectedIndices k bits).length = bits.count true := by
  induction bits generalizing k with
  | nil => simp [selectedIndices]
  | cons b bits ih =>
    cases b <;> simp [selectedIndices, List.count_cons, ih]

/-- The unary degree-counter primitive on this mask returns the number of
active vertices. -/
theorem mask_count_true {m : ℕ} (s : Finset (Fin m)) :
    (mask s).count true = s.card := by
  rw [← selectedIndices_length_eq_count 0 (mask s), selectedIndices_eq_candidates,
    List.length_map, candidates_length]

/-- The actual output stack is the exact candidate-record wire expected by
the degree-table producer. -/
theorem final_output {m : ℕ} (s : Finset (Fin m)) :
    (GreedyIndexRecordsProgram.final (mask s)).stacks 0 =
      ProgramEncoding.encodeRecords ((candidates s).map (fun v => unary v.val)) := by
  simp [GreedyIndexRecordsProgram.final, stackWords, records_eq_candidates]

/-- Uniform native execution bound in the ground-set width, including
counter construction, record escaping, and output reversal. -/
theorem program_candidates_runs {m : ℕ} (s : Finset (Fin m)) :
    BitProgram.RunsIn GreedyIndexRecordsProgram.program (100 * (m + 1) ^ 2)
      (BitProgram.initial GreedyIndexRecordsProgram.program (mask s))
      (GreedyIndexRecordsProgram.final (mask s)) := by
  simpa only [mask_length] using GreedyIndexRecordsProgram.program_runsIn (mask s)

end Sudoku.GreedyActiveIndexSemantics
