import Sudoku.GreedyContainers
import Mathlib.Data.List.OfFn

/-!
Incidence rows for the measured greedy degree scan. Rows are stored in
reverse coordinate order because the framed-record reader reverses its
payload. The selected bit therefore has the ordinary finite coordinate.
This module proves the representation correspondence; creating the words
is a separate machine operation.
-/

namespace Sudoku.GreedyColumnSemantics

/-- The row orientation compensates for the framed parser's reversal. -/
def incidenceRow {width : ℕ} (s : Finset (Fin width)) : List Bool :=
  (List.ofFn (fun i : Fin width => decide (i ∈ s))).reverse

@[simp] theorem incidenceRow_length {width : ℕ} (s : Finset (Fin width)) :
    (incidenceRow s).length = width := by
  simp [incidenceRow]

/-- A runtime column lookup reads exactly membership in the represented set. -/
theorem read_incidenceRow {width : ℕ} (s : Finset (Fin width)) (q : Fin width) :
    (((incidenceRow s).reverse.drop q.val).head?).getD false = decide (q ∈ s) := by
  simp [incidenceRow, q.isLt]

theorem incidenceRows_width {width : ℕ} (members : List (Finset (Fin width))) :
    ∀ row ∈ members.map incidenceRow, row.length = width := by
  intro row hr
  obtain ⟨s, _, rfl⟩ := List.mem_map.mp hr
  exact incidenceRow_length s

/-- The materialized matrix has exactly width times row-count payload bits. -/
theorem incidenceRows_payload_length {width : ℕ}
    (members : List (Finset (Fin width))) :
    ((members.map incidenceRow).map List.length).sum = members.length * width := by
  induction members with
  | nil => simp
  | cons s members ih =>
    simp only [List.map_cons, List.sum_cons, incidenceRow_length, List.length_cons, ih]
    simp [Nat.add_mul, Nat.add_comm]

/-- Exact semantics for any actual supplied list of distinct family members.
This is the form used by an executable enumerator; no finite-set choice
operation is needed to construct the rows. -/
theorem count_read_rows {width : ℕ} (members : List (Finset (Fin width)))
    (hn : members.Nodup) (q : Fin width) :
    ((members.map incidenceRow).map
      (fun row => ((row.reverse.drop q.val).head?).getD false)).count true =
        GreedyContainers.degree members.toFinset q := by
  have hm : (members.map incidenceRow).map
      (fun row => ((row.reverse.drop q.val).head?).getD false) =
        members.map (fun s => decide (q ∈ s)) := by
    simp only [List.map_map]
    apply List.map_congr_left
    intro s _
    exact read_incidenceRow s q
  rw [hm]
  have h := List.Nodup.card_eq_countP (P := fun s : Finset (Fin width) => q ∈ s) hn
  simpa [GreedyContainers.degree, List.count_eq_countP, List.countP_map,
    Function.comp_def] using h.symm

/-- Semantic presentation of a finite pool; execution uses a supplied list
as in `count_read_rows`, rather than the choice operation `Finset.toList`. -/
noncomputable def degreeRows {width : ℕ} (pool : Finset (Finset (Fin width))) : List (List Bool) :=
  pool.toList.map incidenceRow

@[simp] theorem degreeRows_length {width : ℕ} (pool : Finset (Finset (Fin width))) :
    (degreeRows pool).length = pool.card := by
  simp [degreeRows]

theorem degreeRows_width {width : ℕ} (pool : Finset (Finset (Fin width))) :
    ∀ row ∈ degreeRows pool, row.length = width := by
  intro row hr
  obtain ⟨s, _, rfl⟩ := List.mem_map.mp hr
  exact incidenceRow_length s

/-- The selected bits are exactly the family's incidence column. -/
theorem map_read_degreeRows {width : ℕ} (pool : Finset (Finset (Fin width)))
    (q : Fin width) :
    (degreeRows pool).map (fun row => ((row.reverse.drop q.val).head?).getD false) =
      pool.toList.map (fun s => decide (q ∈ s)) := by
  simp only [degreeRows, List.map_map]
  apply List.map_congr_left
  intro s _
  exact read_incidenceRow s q

/-- Thus the unary counter produced by the column scan is the same degree
used by the finite greedy query rule. -/
theorem count_read_degreeRows {width : ℕ} (pool : Finset (Finset (Fin width)))
    (q : Fin width) :
    ((degreeRows pool).map
      (fun row => ((row.reverse.drop q.val).head?).getD false)).count true =
        GreedyContainers.degree pool q := by
  rw [map_read_degreeRows]
  have h := List.Nodup.card_eq_countP (P := fun s : Finset (Fin width) => q ∈ s)
    pool.nodup_toList
  simpa [GreedyContainers.degree, List.count_eq_countP, List.countP_map,
    Function.comp_def] using h.symm

/-- The index is within every row, including when the pool is empty. -/
theorem query_valid {width : ℕ} (pool : Finset (Finset (Fin width))) (q : Fin width) :
    ∀ row ∈ degreeRows pool, q.val ≤ row.length := by
  intro row hr
  rw [degreeRows_width pool row hr]
  exact Nat.le_of_lt q.isLt

/-- Every scanned column has at most one positive bit per family member. -/
theorem count_read_degreeRows_le {width : ℕ}
    (pool : Finset (Finset (Fin width))) (q : Fin width) :
    ((degreeRows pool).map
      (fun row => ((row.reverse.drop q.val).head?).getD false)).count true ≤ pool.card := by
  simpa using (List.count_le_length (a := true)
    (l := (degreeRows pool).map (fun row => ((row.reverse.drop q.val).head?).getD false)))

end Sudoku.GreedyColumnSemantics
