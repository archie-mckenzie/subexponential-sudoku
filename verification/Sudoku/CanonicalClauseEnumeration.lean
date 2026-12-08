import Sudoku.CanonicalClauseOrder
import OAI.Algorithms.SubexponentialSAT.Encoding

/-!
# Canonical clauses from three bounded unary counters

Filtering the fixed lexicographic traversal by actual clause-set membership
gives the precise canonical list used by the SAT wire encoding. Repeated
source clauses and repeated literals are harmless. This module proves the
finite-data identity; instruction costs belong to the native driver.
-/

namespace Sudoku.CanonicalClauseEnumeration

open OAI.Algorithms.SubexponentialSAT

theorem decoded_spec (a b c B : ℕ) (ha : a < B + 1) (hb : b < B + 1)
    (hc : c < B + 1) (hv : Valid a b c) :
    (decoded a b c).Pairwise (· < ·) ∧ (decoded a b c).length ≤ 3 ∧
      ∀ x ∈ decoded a b c, x < B := by
  cases a <;> cases b <;> cases c <;>
    simp_all [Valid, CanonicalClauseData.Valid, decoded, CanonicalClauseData.decoded,
      List.pairwise_cons] <;> omega

theorem candidate_spec {C : List ℕ} {B : ℕ} (h : C ∈ candidates (B + 1)) :
    C.Pairwise (· < ·) ∧ C.length ≤ 3 ∧ ∀ x ∈ C, x < B := by
  obtain ⟨a, b, c, ha, hb, hc, hv, rfl⟩ := (mem_candidates C (B + 1)).mp h
  exact decoded_spec a b c B ha hb hc hv

theorem mem_candidates_iff (C : List ℕ) (B : ℕ) :
    C ∈ candidates (B + 1) ↔
      C.Pairwise (· < ·) ∧ C.length ≤ 3 ∧ ∀ x ∈ C, x < B := by
  refine ⟨candidate_spec, ?_⟩
  rintro ⟨hp, hl, hb⟩
  apply (mem_candidates C (B + 1)).mpr
  cases C with
  | nil => exact ⟨0, 0, 0, by omega, by omega, by omega, valid_zero, decoded_zero⟩
  | cons a C =>
    have ha : a < B := hb a (by simp)
    cases C with
    | nil =>
      exact ⟨a + 1, 0, 0, by omega, by omega, by omega, valid_one a, decoded_one a⟩
    | cons b C =>
      have hb' : b < B := hb b (by simp)
      have hab : a < b := (List.pairwise_cons.mp hp).1 b (by simp)
      cases C with
      | nil =>
        exact ⟨a + 1, b + 1, 0, by omega, by omega, by omega,
          (valid_two a b).mpr hab, decoded_two a b⟩
      | cons c C =>
        have hc : c < B := hb c (by simp)
        have hbc : b < c := (List.pairwise_cons.mp (List.pairwise_cons.mp hp).2).1 c (by simp)
        have hnil : C = [] := by
          have hlen : C.length = 0 := by
            simp only [List.length_cons] at hl
            omega
          exact List.length_eq_zero_iff.mp hlen
        subst C
        exact ⟨a + 1, b + 1, c + 1, by omega, by omega, by omega,
          (valid_three a b c).mpr ⟨hab, hbc⟩, decoded_three a b c⟩

def contains (rows : List (List ℕ)) (C : List ℕ) : Bool :=
  rows.any fun row => decide (row.toFinset = C.toFinset)

@[simp] theorem contains_eq_true (rows : List (List ℕ)) (C : List ℕ) :
    contains rows C = true ↔ ∃ row ∈ rows, row.toFinset = C.toFinset := by
  simp [contains]

def selected (B : ℕ) (rows : List (List ℕ)) : List (List ℕ) :=
  (candidates (B + 1)).filter (contains rows)

theorem selected_pairwise (B : ℕ) (rows : List (List ℕ)) :
    (selected B rows).Pairwise (· < ·) :=
  (candidates_pairwise (B + 1)).filter _

theorem selected_nodup (B : ℕ) (rows : List (List ℕ)) :
    (selected B rows).Nodup := (selected_pairwise B rows).nodup

theorem mem_selected (C : List ℕ) (B : ℕ) (rows : List (List ℕ)) :
    C ∈ selected B rows ↔ C ∈ candidates (B + 1) ∧
      ∃ row ∈ rows, row.toFinset = C.toFinset := by
  simp [selected]

theorem normalized_candidate (row : List ℕ) (B : ℕ)
    (hw : row.length ≤ 3) (hb : ∀ x ∈ row, x < B) :
    row.toFinset.sort (· ≤ ·) ∈ candidates (B + 1) := by
  apply (mem_candidates_iff _ _).mpr
  refine ⟨row.toFinset.sortedLT_sort.pairwise, ?_, ?_⟩
  · simpa only [Finset.length_sort] using row.toFinset_card_le.trans hw
  · intro x hx
    exact hb x (by simpa using hx)

/-- The bounded traversal orders and deduplicates complete clause sets.
The source lists themselves may contain duplicate clauses or literals. -/
theorem selected_eq_sort (B : ℕ) (rows : List (List ℕ))
    (hw : ∀ row ∈ rows, row.length ≤ 3)
    (hb : ∀ row ∈ rows, ∀ x ∈ row, x < B) :
    selected B rows =
      (rows.map (fun row => row.toFinset.sort (· ≤ ·))).toFinset.sort (· ≤ ·) := by
  apply (selected_pairwise B rows).eq_of_mem_iff
    ((rows.map (fun row => row.toFinset.sort (· ≤ ·))).toFinset.sortedLT_sort.pairwise)
  intro C
  simp only [Finset.mem_sort, List.mem_toFinset, List.mem_map]
  constructor
  · intro h
    obtain ⟨hc, row, hr, he⟩ := (mem_selected C B rows).mp h
    have hp := (candidate_spec hc).1
    have hs : C.toFinset.sort (· ≤ ·) = C :=
      (List.toFinset_sort (· ≤ ·) hp.nodup).mpr (hp.imp fun h => le_of_lt h)
    exact ⟨row, hr, by rw [he, hs]⟩
  · rintro ⟨row, hr, rfl⟩
    apply (mem_selected _ B rows).mpr
    exact ⟨normalized_candidate row B (hw row hr) (hb row hr), row, hr, by simp⟩

/-- The finite formula semantics supplied by the executable clause producer
determine exactly the upstream canonical clause-number list. -/
theorem selected_eq_cnfNumbers {n : ℕ} (F : SAT.CNF (Fin n)) (rows : List (List ℕ))
    (hw : ∀ row ∈ rows, row.length ≤ 3)
    (hb : ∀ row ∈ rows, ∀ x ∈ row, x < 2 * n)
    (hsem : (rows.map List.toFinset).toFinset =
      F.image (fun C => C.image Encoding.literalCode)) :
    selected (2 * n) rows = Encoding.cnfNumbers F := by
  rw [selected_eq_sort _ _ hw hb]
  unfold Encoding.cnfNumbers
  congr 1
  ext C
  simp only [List.mem_toFinset, List.mem_map, Finset.mem_image]
  constructor
  · rintro ⟨row, hr, rfl⟩
    have hrow : row.toFinset ∈ (rows.map List.toFinset).toFinset := by
      simp only [List.mem_toFinset, List.mem_map]
      exact ⟨row, hr, rfl⟩
    rw [hsem] at hrow
    obtain ⟨clause, hc, he⟩ := Finset.mem_image.mp hrow
    exact ⟨clause, hc, by simp only [Encoding.clauseNumbers, he]⟩
  · rintro ⟨clause, hc, rfl⟩
    have hclause : clause.image Encoding.literalCode ∈
        F.image (fun C => C.image Encoding.literalCode) := Finset.mem_image.mpr ⟨clause, hc, rfl⟩
    rw [← hsem] at hclause
    obtain ⟨row, hr, he⟩ := List.mem_map.mp (List.mem_toFinset.mp hclause)
    exact ⟨row, hr, by simp only [Encoding.clauseNumbers, he]⟩

end Sudoku.CanonicalClauseEnumeration
