import Sudoku.SudokuCandidateIteratorProgram
import Sudoku.SudokuInputArithmetic

/-! Ordered correspondence between the native Cartesian iterator and the
explicit arithmetic candidate enumeration. -/

namespace Sudoku.SudokuCandidateIteratorSudoku

open SudokuCandidateIteratorProgram

/-- Positional value of the listed digits, with the rightmost digit fastest. -/
def radixRank : List (Fin 6) → ℕ → (Fin 6 → ℕ) → ℕ
  | [], _, _ => 0
  | i :: rest, b, values => values i * b ^ rest.length + radixRank rest b values

theorem range_blocks (blocks width : ℕ) :
    (List.range blocks).flatMap (fun k => (List.range width).map (fun j => k * width + j)) =
      List.range (blocks * width) := by
  induction blocks with
  | zero => simp
  | succ blocks ih =>
    simp only [List.range_succ, List.flatMap_append, List.flatMap_cons,
      List.flatMap_nil, List.append_nil, ih]
    rw [Nat.succ_mul, List.range_add]

/-- The generated tuple ranks form an ordered interval, not merely the
correct underlying finite set. -/
theorem tuple_ranks (is : List (Fin 6)) (hn : is.Nodup) (b : ℕ) (values : Fin 6 → ℕ) :
    (tuples is b values).map (radixRank is b) = List.range (b ^ is.length) := by
  induction is generalizing values with
  | nil => simp [tuples, radixRank]
  | cons i is ih =>
    have hni : i ∉ is := (List.nodup_cons.mp hn).1
    have hnt : is.Nodup := hn.of_cons
    simp only [tuples, List.map_flatMap]
    have hblock : ∀ k,
        (tuples is b (Function.update values i k)).map (radixRank (i :: is) b) =
          (List.range (b ^ is.length)).map (fun j => k * b ^ is.length + j) := by
      intro k
      calc
        (tuples is b (Function.update values i k)).map (radixRank (i :: is) b) =
            ((tuples is b (Function.update values i k)).map (radixRank is b)).map
              (fun j => k * b ^ is.length + j) := by
          rw [List.map_map]
          apply List.map_congr_left
          intro result hr
          have hi : result i = k := by
            have hh := ((mem_tuples is hnt b (Function.update values i k) result).mp hr).2 i hni
            simpa using hh
          simp [radixRank, hi]
        _ = _ := by rw [ih hnt]
    simp only [hblock]
    simpa [pow_succ, Nat.mul_comm] using range_blocks b (b ^ is.length)

/-- A tuple of bounded digits is an actual candidate, by six explicit `Fin`
constructors. No finite-type choice or search is involved. -/
def toCandidate (b : ℕ) (values : Fin 6 → ℕ) (h : ∀ i, values i < b) : Candidate b :=
  (((⟨values 0, h 0⟩, ⟨values 1, h 1⟩),
    (⟨values 2, h 2⟩, ⟨values 3, h 3⟩)),
    (⟨values 4, h 4⟩, ⟨values 5, h 5⟩))

def candidateValues {b : ℕ} (e : Candidate b) : Fin 6 → ℕ :=
  ![e.1.1.1.val, e.1.1.2.val, e.1.2.1.val, e.1.2.2.val, e.2.1.val, e.2.2.val]

@[simp] theorem candidateValues_toCandidate (b : ℕ) (values : Fin 6 → ℕ)
    (h : ∀ i, values i < b) : candidateValues (toCandidate b values h) = values := by
  funext i
  fin_cases i <;> rfl

theorem toCandidate_rank (b : ℕ) (values : Fin 6 → ℕ) (h : ∀ i, values i < b) :
    (InputIndices.candidateEquiv b (toCandidate b values h)).val =
      radixRank allCoordinates b values := by
  rw [InputIndices.candidate_rank_horner]
  simp only [toCandidate, InputIndices.pack4, allCoordinates, radixRank,
    List.length_cons, List.length_nil]
  ring

/-- The proof attached to each list element only certifies its coordinate
bounds; all data and the list order are computed by the native iterator. -/
def candidateList (b : ℕ) : List (Candidate b) :=
  (tuples allCoordinates b (fun _ => 0)).attach.map fun result =>
    toCandidate b result.val ((tuple_coverage b result.val).mp result.property)

theorem candidateList_ranks (b : ℕ) :
    (candidateList b).map (fun e => (InputIndices.candidateEquiv b e).val) =
      List.range (b ^ 6) := by
  unfold candidateList
  simp only [List.map_map, Function.comp_def]
  have hmap :
      (tuples allCoordinates b (fun _ => 0)).attach.map
        (fun result => (InputIndices.candidateEquiv b
          (toCandidate b result.val ((tuple_coverage b result.val).mp result.property))).val) =
      (tuples allCoordinates b (fun _ => 0)).attach.map
        (fun result => radixRank allCoordinates b result.val) := by
    apply List.map_congr_left
    intro result _
    exact toCandidate_rank b _ _
  rw [hmap, List.attach_map_val]
  simpa [allCoordinates] using tuple_ranks allCoordinates (by decide) b (fun _ => 0)

/-- Exact order agreement with the static candidate ranks used by weighted
rows, incidence masks, deletion queries, and solution recovery. -/
theorem candidateList_eq_allCandidates (b : ℕ) :
    candidateList b = InputIndices.allCandidates b := by
  have hi : Function.Injective (fun e : Candidate b => (InputIndices.candidateEquiv b e).val) :=
    (show Function.Injective (fun i : Fin (b ^ 6) => i.val) from Fin.val_injective).comp
      (InputIndices.candidateEquiv b).injective
  apply (List.map_injective_iff.mpr hi)
  rw [candidateList_ranks]
  have hrange : (List.finRange (b ^ 6)).map (fun i => i.val) = List.range (b ^ 6) := by
    apply List.ext_getElem
    · simp
    · intro i h₁ h₂
      simp
  simpa only [InputIndices.allCandidates, List.map_map, Function.comp_def,
    Equiv.apply_symm_apply] using hrange.symm

@[simp] theorem candidateList_masks (b : ℕ) :
    (candidateList b).map InputIndices.mask = (InputIndices.allCandidates b).map InputIndices.mask := by
  rw [candidateList_eq_allCandidates]


/-- Any verified native leaf can be read as a fold over the exact static
candidate order, provided its valid-digit behavior matches the candidate step. -/
theorem nestedWith_eq_candidate_fold (b : ℕ)
    (leafStep : (Fin 6 → ℕ) → List Bool → List Bool)
    (candidateStep : Candidate b → List Bool → List Bool)
    (hstep : ∀ values (hv : ∀ i, values i < b) out,
      leafStep values out = candidateStep (toCandidate b values hv) out)
    (out : List Bool) :
    nestedWith leafStep allCoordinates b (fun _ => 0) out =
      (InputIndices.allCandidates b).foldl (fun acc e => candidateStep e acc) out := by
  rw [nestedWith_eq_foldl, ← candidateList_eq_allCandidates]
  unfold candidateList
  rw [List.foldl_map, ← List.foldl_attach (f := fun acc value => leafStep value acc)]
  congr 1
  funext acc result
  exact hstep result.val ((tuple_coverage b result.val).mp result.property) acc

end Sudoku.SudokuCandidateIteratorSudoku
