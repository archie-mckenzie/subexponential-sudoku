import Sudoku.GreedyContainerProgram

/-!
Input-size bounds and list-index decompositions used to connect the measured
minimum selector with the measured record lookup. These estimates concern
the concrete framed words consumed by those programs.
-/

namespace Sudoku.GreedySelectionBounds

open OAI.Algorithms.SubexponentialSAT
open Subexp

/-- A successful indexed read supplies exactly the prior and suffix used by
the fixed record-indexing program. -/
theorem split_of_getElem? {A : Type*} (xs : List A) (k : ℕ) (v : A)
    (h : xs[k]? = some v) :
    ∃ prior suffix, xs = prior ++ v :: suffix ∧ prior.length = k := by
  induction xs generalizing k with
  | nil => simp at h
  | cons a xs ih =>
    cases k with
    | zero =>
      have ha : a = v := by simpa using h
      subst a
      exact ⟨[], xs, rfl, rfl⟩
    | succ k =>
      obtain ⟨prior, suffix, heq, hlen⟩ := ih k (by simpa using h)
      exact ⟨a :: prior, suffix, by simp [heq], by simp [hlen]⟩

theorem prefix_cost_eq (prior : List (List Bool)) :
    (prior.map (fun row => 8 * row.length + 10)).sum =
      8 * (prior.map List.length).sum + 10 * prior.length := by
  induction prior with
  | nil => simp
  | cons row prior ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, ih]
    omega

/-- The complete indexed lookup cost is linear in its actual framed input.
The expression on the left is the proved source trace length. -/
theorem lookup_cost_le_encodedLength (prior : List (List Bool)) (row : List Bool)
    (suffix : List (List Bool)) :
    (prior.map (fun bits => 8 * bits.length + 10)).sum + 9 * row.length + 11 ≤
      5 * (Encoding.encodeList id (prior ++ row :: suffix)).length + 11 := by
  rw [prefix_cost_eq]
  change _ ≤ 5 * (ProgramEncoding.encodeRecords (prior ++ row :: suffix)).length + 11
  rw [ProgramEncoding.encodeRecords_length]
  simp only [List.map_append, List.sum_append, List.length_append,
    List.map_cons, List.sum_cons, List.length_cons]
  omega

variable {E : Type*} [LinearOrder E]

/-- Unary degree values are bounded by the number of family rows. Including
all escaping, list tags and frame terminators preserves this linear bound. -/
theorem preparedInput_length_le (pool : Finset (Finset E)) (candidates : List E) :
    (GreedyContainerProgram.preparedInput pool candidates).length ≤
      1 + (2 * pool.card + 2) * candidates.length := by
  have h := Encoding.length_encodeList_upper id
    (GreedyContainerProgram.degreeRecords pool candidates) pool.card (by
      intro row hrow
      obtain ⟨v, _, rfl⟩ := List.mem_map.mp hrow
      simpa [UnaryCompare.encode] using GreedyContainerProgram.degree_le_pool pool v)
  simpa [GreedyContainerProgram.preparedInput, ProgramEncoding.encodeRecords,
    GreedyContainerProgram.degreeRecords] using h

/-- Vertex identifiers use at most `m` unary bits on a ground set `Fin m`.
This also counts the actual record framing consumed during lookup. -/
theorem vertexInput_length_le {m : ℕ} (candidates : List (Fin m)) :
    (ProgramEncoding.encodeRecords
      (candidates.map (fun v => UnaryCompare.encode v.val))).length ≤
      1 + (2 * m + 2) * candidates.length := by
  have h := Encoding.length_encodeList_upper id
    (candidates.map (fun v => UnaryCompare.encode v.val)) m (by
      intro row hrow
      obtain ⟨v, _, rfl⟩ := List.mem_map.mp hrow
      simpa [UnaryCompare.encode] using v.isLt.le)
  simpa [ProgramEncoding.encodeRecords] using h

end Sudoku.GreedySelectionBounds
