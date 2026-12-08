import Sudoku.GreedyActiveMaskProgram
import Sudoku.GreedyActiveProgram
import Sudoku.GreedyCandidateFilterProgram
import Sudoku.GreedyColumnSemantics
import Sudoku.GreedyQueryUpdateSemantics

/-!
Common data representations at the concrete greedy round's phase boundaries.
The family filter emits its selected rows in reverse list order; each row is
itself a reversed incidence mask. These two reversals have distinct roles and
are accounted for explicitly below.
-/

namespace Sudoku.GreedyRoundRepresentations

open OAI.Algorithms.SubexponentialSAT

variable {m : ℕ}

@[simp] theorem filterMask_length (s : Finset (Fin m)) :
    (GreedyMaskFiltersProgram.mask s).length = m := by
  simp [GreedyMaskFiltersProgram.mask]

@[simp] theorem activeMask_eq_filterMask (s : Finset (Fin m)) :
    GreedyActiveMaskProgram.mask s = GreedyMaskFiltersProgram.mask s := rfl

@[simp] theorem insertionMask_eq_filterMask (s : Finset (Fin m)) :
    GreedyActiveProgram.mask s = GreedyMaskFiltersProgram.mask s := rfl

@[simp] theorem updateMask_eq_filterMask (s : Finset (Fin m)) :
    GreedyQueryUpdateSemantics.mask s = GreedyMaskFiltersProgram.mask s := rfl

@[simp] theorem activeRecord_eq_rowCode (s : Finset (Fin m)) :
    GreedyActiveMaskProgram.record s = GreedyCandidateFilterProgram.rowCode s := rfl

@[simp] theorem rowCode_eq_incidenceRow (s : Finset (Fin m)) :
    GreedyCandidateFilterProgram.rowCode s = GreedyColumnSemantics.incidenceRow s := rfl

theorem activeRecords_eq_rowCodes (rows : List (Finset (Fin m))) :
    rows.map GreedyActiveMaskProgram.record = GreedyCandidateFilterProgram.rowsCode rows := rfl

theorem rowCodes_eq_incidenceRows (rows : List (Finset (Fin m))) :
    GreedyCandidateFilterProgram.rowsCode rows = rows.map GreedyColumnSemantics.incidenceRow := rfl

/-- Actual order of the semantic rows emitted by the family filter. -/
def selected (rows : List (Finset (Fin m))) (st : GreedyContainers.State (Fin m)) :
    List (Finset (Fin m)) :=
  (GreedyCandidateFilterProgram.selectedRows st.accepted st.rejected rows).reverse

theorem selected_nodup (rows : List (Finset (Fin m)))
    (st : GreedyContainers.State (Fin m)) (h : rows.Nodup) :
    (selected rows st).Nodup :=
  List.nodup_reverse.mpr
    (GreedyCandidateFilterProgram.selectedRows_nodup st.accepted st.rejected rows h)

theorem selected_length_le (rows : List (Finset (Fin m)))
    (st : GreedyContainers.State (Fin m)) :
    (selected rows st).length ≤ rows.length := by
  simpa only [selected, List.length_reverse] using
    GreedyCandidateFilterProgram.selectedRows_length_le st.accepted st.rejected rows

theorem selected_card_le (rows : List (Finset (Fin m)))
    (st : GreedyContainers.State (Fin m)) :
    (selected rows st).toFinset.card ≤ rows.length :=
  (List.toFinset_card_le _).trans (selected_length_le rows st)

theorem selected_card_eq_length (rows : List (Finset (Fin m)))
    (st : GreedyContainers.State (Fin m)) (h : rows.Nodup) :
    (selected rows st).toFinset.card = (selected rows st).length :=
  List.toFinset_card_of_nodup (selected_nodup rows st h)

/-- Materialized input rows that already meet the small-set bound are fixed
by the mathematical `small` filter. -/
theorem small_rows_eq (rows : List (Finset (Fin m))) (ell : ℕ)
    (hsmall : ∀ row ∈ rows, row.card ≤ ell) :
    GreedyContainers.small rows.toFinset ell = rows.toFinset := by
  apply Finset.filter_eq_self.mpr
  intro row hrow
  exact hsmall row (List.mem_toFinset.mp hrow)

/-- The bit filter's actual output order represents precisely the candidate
pool used by the finite greedy construction. -/
theorem selected_toFinset (rows : List (Finset (Fin m))) (ell : ℕ)
    (st : GreedyContainers.State (Fin m))
    (hsmall : ∀ row ∈ rows, row.card ≤ ell) :
    (selected rows st).toFinset =
      GreedyContainers.candidates rows.toFinset ell st := by
  simpa only [selected, List.toFinset_reverse] using
    GreedyCandidateFilterProgram.selectedRows_candidates rows.toFinset ell st rows
      (small_rows_eq rows ell hsmall).symm

theorem candidates_card_le_rows (rows : List (Finset (Fin m))) (ell : ℕ)
    (st : GreedyContainers.State (Fin m))
    (hsmall : ∀ row ∈ rows, row.card ≤ ell) :
    (GreedyContainers.candidates rows.toFinset ell st).card ≤ rows.length := by
  rw [← selected_toFinset rows ell st hsmall]
  exact selected_card_le rows st

theorem selected_small (rows : List (Finset (Fin m))) (ell : ℕ)
    (st : GreedyContainers.State (Fin m))
    (hsmall : ∀ row ∈ rows, row.card ≤ ell) :
    ∀ row ∈ selected rows st, row.card ≤ ell := by
  intro row hrow
  simp only [selected, GreedyCandidateFilterProgram.selectedRows,
    List.mem_reverse, List.mem_filter] at hrow
  exact hsmall row hrow.1

/-- The family-filter output is already the incidence matrix expected by
the degree-table producer; no bit permutation or uncharged conversion occurs. -/
theorem filtered_output_eq_incidenceRows (rows : List (Finset (Fin m)))
    (st : GreedyContainers.State (Fin m)) :
    (GreedyCandidateFilterProgram.rowsCode
      (GreedyCandidateFilterProgram.selectedRows st.accepted st.rejected rows)).reverse =
        (selected rows st).map GreedyColumnSemantics.incidenceRow := by
  simp only [selected, rowCodes_eq_incidenceRows, List.map_reverse]

theorem filtered_output_eq_activeRecords (rows : List (Finset (Fin m)))
    (st : GreedyContainers.State (Fin m)) :
    (GreedyCandidateFilterProgram.rowsCode
      (GreedyCandidateFilterProgram.selectedRows st.accepted st.rejected rows)).reverse =
        (selected rows st).map GreedyActiveMaskProgram.record := by
  simpa only [activeRecords_eq_rowCodes, rowCodes_eq_incidenceRows] using
    filtered_output_eq_incidenceRows rows st

theorem selected_degree_eq (rows : List (Finset (Fin m))) (ell : ℕ)
    (st : GreedyContainers.State (Fin m)) (hsmall : ∀ row ∈ rows, row.card ≤ ell)
    (v : Fin m) :
    GreedyContainers.degree (selected rows st).toFinset v =
      GreedyContainers.degree (GreedyContainers.candidates rows.toFinset ell st) v := by
  rw [selected_toFinset rows ell st hsmall]

/-- The next phase's actual column counter reads precisely the degrees of
the finite greedy candidate pool, even though the row list was reversed. -/
theorem selected_count_read_rows (rows : List (Finset (Fin m))) (ell : ℕ)
    (st : GreedyContainers.State (Fin m)) (hnodup : rows.Nodup)
    (hsmall : ∀ row ∈ rows, row.card ≤ ell) (v : Fin m) :
    (((GreedyCandidateFilterProgram.rowsCode
      (GreedyCandidateFilterProgram.selectedRows st.accepted st.rejected rows)).reverse).map
      (fun row => ((row.reverse.drop v.val).head?).getD false)).count true =
        GreedyContainers.degree (GreedyContainers.candidates rows.toFinset ell st) v := by
  rw [filtered_output_eq_incidenceRows]
  exact (GreedyColumnSemantics.count_read_rows (selected rows st)
    (selected_nodup rows st hnodup) v).trans (selected_degree_eq rows ell st hsmall v)

theorem filtered_wire_length_le (rows : List (Finset (Fin m)))
    (st : GreedyContainers.State (Fin m)) :
    (Encoding.encodeList id
      (GreedyCandidateFilterProgram.rowsCode
        (GreedyCandidateFilterProgram.selectedRows st.accepted st.rejected rows)).reverse).length ≤
      rows.length * (2 * m + 2) + 1 := by
  have hrepr :
      (GreedyCandidateFilterProgram.rowsCode
        (GreedyCandidateFilterProgram.selectedRows st.accepted st.rejected rows)).reverse =
        GreedyCandidateFilterProgram.rowsCode (selected rows st) := by
    simp only [GreedyCandidateFilterProgram.rowsCode, selected, List.map_reverse]
  rw [hrepr, GreedyCandidateFilterProgram.serialized_rows_length]
  exact Nat.add_le_add_right
    (Nat.mul_le_mul_right (2 * m + 2) (selected_length_le rows st)) 1

end Sudoku.GreedyRoundRepresentations
