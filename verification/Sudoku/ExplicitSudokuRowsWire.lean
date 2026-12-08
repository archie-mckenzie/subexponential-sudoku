import Sudoku.ExplicitSudokuRows
import Sudoku.CompactIncidenceProgram

/-!
The native retained-mask transpose emits exactly the compact natural-number
incidence rows used by the computable Sudoku CNF encoder. The accompanying
length theorems concern the emitted representation; execution costs belong
to `CompactColumnProgram` and `CompactIncidenceProgram`.
-/

namespace Sudoku.ExplicitSudokuRowsWire

open OAI.Algorithms.SubexponentialSAT
open scoped BigOperators

variable {b : ℕ}

/-- Numeric fields for one compact incidence row. -/
def row (es : List (Candidate b)) (u : Fin (4 * b ^ 4)) : List ℕ :=
  (ExplicitSudokuRows.rows es u).map Fin.val

/-- Rows occur in arithmetic requirement order, including empty rows. -/
def numericRows (es : List (Candidate b)) : List (List ℕ) :=
  (List.finRange (4 * b ^ 4)).map (row es)

@[simp] theorem row_length (es : List (Candidate b)) (u : Fin (4 * b ^ 4)) :
    (row es u).length = (ExplicitSudokuRows.rows es u).length := by simp [row]

@[simp] theorem numericRows_length (es : List (Candidate b)) :
    (numericRows es).length = 4 * b ^ 4 := by simp [numericRows]

theorem row_index_lt (es : List (Candidate b)) (u : Fin (4 * b ^ 4))
    (j : ℕ) (hj : j ∈ row es u) : j < es.length := by
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hj
  exact i.isLt

/-- The native scanner reads the same coordinate membership predicate as the
finite incidence encoder. No requirement numbering is chosen abstractly. -/
@[simp] theorem columnBit_mask (e : Candidate b) (u : Fin (4 * b ^ 4)) :
    CompactColumnProgram.columnBit u.val (InputIndices.mask e) =
      decide (u ∈ InputIndices.scope e) := by
  simp [CompactColumnProgram.columnBit, InputIndices.mask,
    List.head?_eq_getElem?, u.isLt]

/-- Scan positions agree with arithmetic list indices, including an arbitrary
initial counter value used by the native loop invariant. -/
theorem positions_map_mask (es : List (Candidate b)) (u : Fin (4 * b ^ 4)) (k : ℕ) :
    CompactColumnProgram.positions u.val k (es.map InputIndices.mask) =
      (ExplicitSudokuRows.rows es u).map (fun i => k + i.val) := by
  induction es generalizing k with
  | nil => simp [CompactColumnProgram.positions, ExplicitSudokuRows.rows]
  | cons e es ih =>
      have hrows : ExplicitSudokuRows.rows (e :: es) u =
          if decide (u ∈ InputIndices.scope e) then
            0 :: (ExplicitSudokuRows.rows es u).map Fin.succ
          else (ExplicitSudokuRows.rows es u).map Fin.succ := by
        unfold ExplicitSudokuRows.rows
        change (List.finRange (es.length + 1)).filter
          (fun j => decide (u ∈ InputIndices.scope ((e :: es).get j))) = _
        rw [List.finRange_succ, List.filter_cons, List.filter_map]
        rfl
      rw [List.map_cons, CompactColumnProgram.positions, columnBit_mask, hrows]
      cases h : decide (u ∈ InputIndices.scope e) <;>
        simp [h, ih, List.map_map, Function.comp_def,
          Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

/-- Selecting records and then scanning uses compact indices of the selected
list, rather than the original global candidate indices. -/
theorem retainedRows_map (es : List (Candidate b)) (keep : Candidate b → Bool) :
    CompactColumnProgram.retainedRows (es.map InputIndices.mask) (es.map keep) =
      (es.filter keep).map InputIndices.mask := by
  induction es with
  | nil => rfl
  | cons e es ih =>
      cases h : keep e <;> simp [CompactColumnProgram.retainedRows, h, ih]

theorem scan_map_keep (es : List (Candidate b)) (keep : Candidate b → Bool)
    (u : Fin (4 * b ^ 4)) :
    CompactColumnProgram.scan u.val 0 (es.map InputIndices.mask) (es.map keep) =
      row (es.filter keep) u := by
  rw [CompactColumnProgram.scan_compact, retainedRows_map, positions_map_mask]
  simp [row]

/-- The availability word combines the clues with the retained family. -/
def keep (board : Board b) (family : Finset (Finset (Requirement b)))
    (e : Candidate b) : Bool :=
  InputIndices.allowed board e && decide (candidateEdge e ∈ family)

def keepMask (board : Board b) (family : Finset (Finset (Requirement b))) : List Bool :=
  (InputIndices.allCandidates b).map (keep board family)

@[simp] theorem keepMask_length (board : Board b)
    (family : Finset (Finset (Requirement b))) :
    (keepMask board family).length = b ^ 6 := by simp [keepMask]

theorem retained_eq_filter (board : Board b)
    (family : Finset (Finset (Requirement b))) :
    ExplicitSudokuRows.retained board family =
      (InputIndices.allCandidates b).filter (keep board family) := by
  change ExplicitSudokuRows.retained board family =
    (InputIndices.allCandidates b).filter
      (fun e => InputIndices.allowed board e && decide (candidateEdge e ∈ family))
  simp [ExplicitSudokuRows.retained, InputIndices.candidates_eq_filter,
    List.filter_filter, Bool.and_comm]

theorem count_map_true (es : List (Candidate b)) (p : Candidate b → Bool) :
    (es.map p).count true = (es.filter p).length := by
  induction es with
  | nil => rfl
  | cons e es ih => cases h : p e <;> simp [h, ih]

@[simp] theorem keepMask_count (board : Board b)
    (family : Finset (Finset (Requirement b))) :
    (keepMask board family).count true = (ExplicitSudokuRows.retained board family).length := by
  rw [keepMask, count_map_true, retained_eq_filter]

theorem scan_staticFamily (board : Board b)
    (family : Finset (Finset (Requirement b))) (u : Fin (4 * b ^ 4)) :
    CompactColumnProgram.scan u.val 0 (InputIndices.allRecords b) (keepMask board family) =
      row (ExplicitSudokuRows.retained board family) u := by
  simpa [InputIndices.allRecords, keepMask, ← retained_eq_filter] using
    scan_map_keep (InputIndices.allCandidates b) (keep board family) u

private theorem rowsFrom_eq_range (q n : ℕ) (records : List (List Bool)) (mask : List Bool) :
    CompactIncidenceProgram.rowsFrom q n records mask =
      (List.range n).map (fun i => CompactColumnProgram.scan (q + i) 0 records mask) := by
  induction n generalizing q with
  | zero => rfl
  | succ n ih =>
      simp [CompactIncidenceProgram.rowsFrom, List.range_succ_eq_map,
        List.map_map, ih, Function.comp_def, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

/-- The whole native transpose has exactly the finite encoder's row order
and compact variable names. -/
theorem nativeRows_eq (board : Board b)
    (family : Finset (Finset (Requirement b))) :
    CompactIncidenceProgram.rows (4 * b ^ 4) (InputIndices.allRecords b)
      (keepMask board family) = numericRows (ExplicitSudokuRows.retained board family) := by
  rw [CompactIncidenceProgram.rows, rowsFrom_eq_range]
  apply List.ext_getElem
  · simp [numericRows]
  · intro i hi hj
    have hu : i < 4 * b ^ 4 := by simpa [numericRows] using hj
    simpa [numericRows] using scan_staticFamily board family ⟨i, hu⟩

/-- This is an incidence-input wire, with the compact original-variable count
as header. It is not yet the serialized SAT formula. -/
def wire (es : List (Candidate b)) : List Bool :=
  Encoding.encodeNat es.length ++
    SerializationWire.rawList (SerializationWire.rawList Encoding.encodeNat) (numericRows es)

/-- Exact bytes at the boundary between the native transpose and the
subsequent sequential-counter CNF emitter. -/
theorem nativeWire_eq (board : Board b)
    (family : Finset (Finset (Requirement b))) :
    CompactIncidenceProgram.wire (4 * b ^ 4) (InputIndices.allRecords b)
      (keepMask board family) = wire (ExplicitSudokuRows.retained board family) := by
  simp [CompactIncidenceProgram.wire, nativeRows_eq, wire]

/-- The raw incidence payload has exactly four entries per retained candidate. -/
@[simp] theorem literalCount_numericRows (es : List (Candidate b)) :
    SerializationWire.literalCount (numericRows es) = 4 * es.length := by
  unfold SerializationWire.literalCount numericRows
  simp only [List.map_map, Function.comp_def, row_length]
  rw [← Fin.sum_univ_def]
  exact ExplicitSudokuRows.sum_rows_length es

private theorem sum_vals_le {m : ℕ} (xs : List (Fin m)) :
    (xs.map Fin.val).sum ≤ m * xs.length := by
  induction xs with
  | nil => simp
  | cons i xs ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.mul_add, Nat.mul_one]
      have hi := i.isLt.le
      omega

theorem codeSum_numericRows_le (es : List (Candidate b)) :
    SerializationWire.codeSum (numericRows es) ≤ 4 * es.length ^ 2 := by
  unfold SerializationWire.codeSum numericRows
  simp only [List.map_map, Function.comp_def]
  rw [← Fin.sum_univ_def]
  calc
    _ ≤ ∑ u : Fin (4 * b ^ 4), es.length * (ExplicitSudokuRows.rows es u).length :=
      Finset.sum_le_sum (fun u _ => sum_vals_le (ExplicitSudokuRows.rows es u))
    _ = es.length * ∑ u : Fin (4 * b ^ 4), (ExplicitSudokuRows.rows es u).length :=
      (Finset.mul_sum _ _ _).symm
    _ = 4 * es.length ^ 2 := by rw [ExplicitSudokuRows.sum_rows_length]; ring

/-- Polynomial bit size of the actual unary-index incidence wire. -/
theorem wire_length_le (es : List (Candidate b)) :
    (wire es).length ≤ 4 * es.length ^ 2 + 9 * es.length + 8 * b ^ 4 + 2 := by
  simp only [wire, List.length_append, Encoding.length_encodeNat,
    SerializationWire.length_rawBody, literalCount_numericRows, numericRows_length]
  have hs := codeSum_numericRows_le es
  omega

/-- The header and subsequent CNF variable count use the very same retained
family cardinality, including for arbitrary sparsifier output subfamilies. -/
theorem retained_counts (board : Board b)
    (family : Finset (Finset (Requirement b)))
    (hf : family ⊆ SetCoverReduction.setFamily board) :
    (keepMask board family).count true = family.card ∧
      SerializationWire.literalCount
        (numericRows (ExplicitSudokuRows.retained board family)) = 4 * family.card ∧
      ExplicitCNFIndices.variableCount
        (ExplicitSudokuRows.rows (ExplicitSudokuRows.retained board family)) =
        5 * family.card + 4 * b ^ 4 := by
  simp [ExplicitSudokuRows.retained_length board family hf,
    ExplicitSudokuRows.retained_variableCount board family hf]

end Sudoku.ExplicitSudokuRowsWire
