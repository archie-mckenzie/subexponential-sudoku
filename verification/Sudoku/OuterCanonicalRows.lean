import Sudoku.CanonicalFamilyPreparedWordBudget
import Sudoku.GreedyRoundProgram
import Sudoku.GreedyAllFingerprintsCorrectness

/-!
# The canonical program's physical rows are the greedy family wire

The canonical iterator emits reversed full-width candidate masks. These
are exactly the incidence rows consumed by the greedy program. Decoding
here specifies their finite-set meaning; the wire identity requires no
additional runtime conversion or reindexing.
-/

namespace Sudoku.OuterCanonicalRows

open OAI.Algorithms.SubexponentialSAT
open SmallCoverDPFamilySemantics FinMaskSelection

abbrev Word := List Bool

variable {m N : ℕ}

theorem drop_head_getD (bits : Word) (i : ℕ) (hi : i < bits.length) :
    ((bits.drop i).head?).getD false = bits[i] := by
  induction bits generalizing i with
  | nil => simp at hi
  | cons bit bits ih =>
    cases i with
    | zero => rfl
    | succ i =>
      have ht : i < bits.length := by
        simp only [List.length_cons] at hi
        omega
      change ((bits.drop i).head?).getD false = bits[i]
      exact ih i ht

/-- Both semantic consumers interpret the same physical reversed record,
including truncated words, whose absent positions are false. -/
theorem decode_greedy_eq (bits : Word) :
    GreedyAllFingerprintsCorrectness.decode (m := m) bits = decode m bits.reverse := by
  ext i
  simp only [GreedyAllFingerprintsCorrectness.decode, Finset.mem_filter,
    Finset.mem_univ, true_and, mem_decode]
  by_cases hi : i.val < bits.reverse.length
  · rw [drop_head_getD bits.reverse i.val hi]
    exact (RecoveryProgramMask.mem_selected_at bits.reverse i.val hi).symm
  · have hdrop : bits.reverse.drop i.val = [] :=
      List.drop_eq_nil_of_le (Nat.le_of_not_gt hi)
    have hnot : i.val ∉ RecoveryProgramMask.selected bits.reverse :=
      fun h => hi (RecoveryProgramMask.mem_selected_lt_length h)
    simp [hdrop, hnot]

/-- The retained input word already is the greedy ground-set mask. -/
theorem mask_decode (bits : Word) (hlen : bits.length = m) :
    GreedyActiveProgram.mask (decode m bits) = bits := by
  apply List.ext_getElem (by simp [hlen])
  intro i hleft hright
  simp only [GreedyActiveProgram.mask, List.getElem_ofFn]
  apply Bool.eq_iff_iff.mpr
  simpa only [decide_eq_true_eq, mem_decode] using
    RecoveryProgramMask.mem_selected_at bits i hright

/-- The record parser's reversal matches the canonical emitter's reversal. -/
theorem incidenceRow_decode (bits : Word) (hlen : bits.length = m) :
    GreedyColumnSemantics.incidenceRow (decode m bits.reverse) = bits := by
  change (GreedyActiveProgram.mask (decode m bits.reverse)).reverse = bits
  rw [mask_decode bits.reverse (by simpa only [List.length_reverse] using hlen),
    List.reverse_reverse]

def decodedRows (m : ℕ) (words : List Word) : List (Finset (Fin m)) :=
  words.map (fun word => decode m word.reverse)

theorem incidenceRows_decodedRows (words : List Word)
    (hwidth : ∀ word ∈ words, word.length = m) :
    (decodedRows m words).map GreedyColumnSemantics.incidenceRow = words := by
  simp only [decodedRows, List.map_map]
  have hmap : words.map (fun word =>
      GreedyColumnSemantics.incidenceRow (decode m word.reverse)) = words.map id := by
    apply List.map_congr_left
    intro word hword
    exact incidenceRow_decode word (hwidth word hword)
  simpa only [Function.comp_def, List.map_id] using hmap

theorem familyWire_decodedRows (words : List Word)
    (hwidth : ∀ word ∈ words, word.length = m) :
    GreedyRoundProgram.familyWire (decodedRows m words) =
      ProgramEncoding.encodeRecords words := by
  change Encoding.encodeList id ((decodedRows m words).map
    GreedyColumnSemantics.incidenceRow) = Encoding.encodeList id words
  rw [incidenceRows_decodedRows words hwidth]

theorem decodedRows_nodup (words : List Word) (hnodup : words.Nodup)
    (hwidth : ∀ word ∈ words, word.length = m) : (decodedRows m words).Nodup := by
  apply List.Nodup.of_map GreedyColumnSemantics.incidenceRow
  rw [incidenceRows_decodedRows words hwidth]
  exact hnodup

@[simp] theorem decodedRows_length (words : List Word) :
    (decodedRows m words).length = words.length := by simp [decodedRows]

/-- Exactly the physical output expression of the fixed canonical program,
using the parameter machine's actual unary threshold word. -/
abbrev words (edge : Fin m → Finset (Fin N))
    (states : List (Finset (Fin N))) (initial budget : Word) : List Word :=
  CanonicalFamilyProgram.rows (CoverSentinelProgram.word m) (masks states)
    (records edge CanonicalWeightBits.word (List.finRange m)) initial
    (CoverFiniteBudgetProgram.word m) budget

def rows (edge : Fin m → Finset (Fin N))
    (states : List (Finset (Fin N))) (initial budget : Word) : List (Finset (Fin m)) :=
  decodedRows m (words edge states initial budget)

theorem words_eq_smallRows (edge : Fin m → Finset (Fin N))
    (states : List (Finset (Fin N))) (initial budget : Word) (ell : ℕ)
    (hbudget : budget.length = ell + 1) :
    words edge states initial budget =
      CanonicalTargetCorrectness.smallRows edge states initial states ell := by
  exact (CanonicalFamilyPreparedWordBudget.rows_eq edge states initial budget ell hbudget).trans
    (CanonicalTargetCorrectness.program_rows_eq edge states initial ell)

theorem words_width (edge : Fin m → Finset (Fin N))
    (states : List (Finset (Fin N))) (initial budget : Word) (ell : ℕ)
    (hlen : initial.length = m) (hbudget : budget.length = ell + 1)
    (word : Word) (hword : word ∈ words edge states initial budget) : word.length = m := by
  rw [words_eq_smallRows edge states initial budget ell hbudget] at hword
  exact CanonicalTargetCorrectness.smallRows_width edge states initial states ell hlen word hword

theorem familyWire_rows (edge : Fin m → Finset (Fin N))
    (states : List (Finset (Fin N))) (initial budget : Word) (ell : ℕ)
    (hlen : initial.length = m) (hbudget : budget.length = ell + 1) :
    GreedyRoundProgram.familyWire (rows edge states initial budget) =
      ProgramEncoding.encodeRecords (words edge states initial budget) :=
  familyWire_decodedRows _ (words_width edge states initial budget ell hlen hbudget)

theorem rows_nodup (edge : Fin m → Finset (Fin N))
    (states : List (Finset (Fin N))) (initial budget : Word) (ell : ℕ)
    (hlen : initial.length = m) (hbudget : budget.length = ell + 1)
    (hclosed : ∀ e, ∀ s ∈ states, s \ edge e ∈ states) (hnodup : states.Nodup) :
    (rows edge states initial budget).Nodup := by
  apply decodedRows_nodup _ ?_ (words_width edge states initial budget ell hlen hbudget)
  rw [words_eq_smallRows edge states initial budget ell hbudget]
  exact CanonicalTargetCorrectness.smallRows_nodup edge states states initial ell
    hlen hclosed (fun _ h => h) hnodup

theorem rows_length_le (edge : Fin m → Finset (Fin N))
    (states : List (Finset (Fin N))) (initial budget : Word) :
    (rows edge states initial budget).length ≤ states.length := by
  rw [rows, decodedRows_length]
  exact (CanonicalFamilyProgram.rows_length_le _ _ _ _ _ _).trans_eq (masks_length states)

theorem rows_toFinset_smallFamily (edge : Fin m → Finset (Fin N))
    (states : List (Finset (Fin N))) (initial budget : Word) (ell : ℕ)
    (hlen : initial.length = m) (hbudget : budget.length = ell + 1)
    (hclosed : ∀ e, ∀ s ∈ states, s \ edge e ∈ states) :
    (rows edge states initial budget).toFinset =
      CanonicalTargetCorrectness.smallFamily edge initial states ell := by
  unfold rows decodedRows
  rw [words_eq_smallRows edge states initial budget ell hbudget]
  exact CanonicalTargetCorrectness.decoded_smallRows edge states states initial ell
    hlen hclosed (fun _ h => h)

theorem rows_membership (edge : Fin m → Finset (Fin N))
    (states : List (Finset (Fin N))) (initial budget : Word) (ell : ℕ)
    (hlen : initial.length = m) (hbudget : budget.length = ell + 1)
    (hclosed : ∀ e, ∀ s ∈ states, s \ edge e ∈ states) (row : Finset (Fin m)) :
    row ∈ rows edge states initial budget ↔
      CanonicalCover.IsCanonical (decode m initial) edge CanonicalWeights.weight row ∧
      CanonicalCover.covered edge row ∈ states ∧ row.card ≤ ell := by
  rw [← List.mem_toFinset,
    rows_toFinset_smallFamily edge states initial budget ell hlen hbudget hclosed]
  exact CanonicalTargetCorrectness.mem_smallFamily edge initial states ell row

theorem rows_card_le (edge : Fin m → Finset (Fin N))
    (states : List (Finset (Fin N))) (initial budget : Word) (ell : ℕ)
    (hlen : initial.length = m) (hbudget : budget.length = ell + 1)
    (hclosed : ∀ e, ∀ s ∈ states, s \ edge e ∈ states)
    (row : Finset (Fin m)) (hrow : row ∈ rows edge states initial budget) : row.card ≤ ell :=
  ((rows_membership edge states initial budget ell hlen hbudget hclosed row).mp hrow).2.2

theorem rows_subset_initial (edge : Fin m → Finset (Fin N))
    (states : List (Finset (Fin N))) (initial budget : Word) (ell : ℕ)
    (hlen : initial.length = m) (hbudget : budget.length = ell + 1)
    (hclosed : ∀ e, ∀ s ∈ states, s \ edge e ∈ states)
    (row : Finset (Fin m)) (hrow : row ∈ rows edge states initial budget) :
    row ⊆ decode m initial :=
  ((rows_membership edge states initial budget ell hlen hbudget hclosed row).mp hrow).1.1

/-- Completeness for a bounded-target basis; the Sudoku specialization has
four requirement coordinates per candidate. -/
theorem rows_toFinset (edge : Fin m → Finset (Fin N))
    (states : List (Finset (Fin N))) (initial budget : Word) (k ell : ℕ)
    (hlen : initial.length = m) (hbudget : budget.length = ell + 1)
    (hclosed : ∀ e, ∀ s ∈ states, s \ edge e ∈ states)
    (hwidth : ∀ e, (edge e).card ≤ k)
    (hstates : ∀ target : Finset (Fin N), target.card ≤ k * ell → target ∈ states) :
    (rows edge states initial budget).toFinset =
      (CanonicalCover.family (decode m initial) edge CanonicalWeights.weight).filter
        (fun chosen => chosen.card ≤ ell) := by
  rw [rows_toFinset_smallFamily edge states initial budget ell hlen hbudget hclosed]
  exact CanonicalTargetCorrectness.smallFamily_complete edge states initial k ell hwidth hstates

theorem rows_toFinset_four (edge : Fin m → Finset (Fin N))
    (states : List (Finset (Fin N))) (initial budget : Word) (ell : ℕ)
    (hlen : initial.length = m) (hbudget : budget.length = ell + 1)
    (hclosed : ∀ e, ∀ s ∈ states, s \ edge e ∈ states)
    (hwidth : ∀ e, (edge e).card ≤ 4)
    (hstates : ∀ target : Finset (Fin N), target.card ≤ 4 * ell → target ∈ states) :
    (rows edge states initial budget).toFinset =
      (CanonicalCover.family (decode m initial) edge CanonicalWeights.weight).filter
        (fun chosen => chosen.card ≤ ell) :=
  rows_toFinset edge states initial budget 4 ell hlen hbudget hclosed hwidth hstates

theorem familyWire_length_le (edge : Fin m → Finset (Fin N))
    (states : List (Finset (Fin N))) (initial budget : Word) (ell : ℕ)
    (hlen : initial.length = m) (hbudget : budget.length = ell + 1) :
    (GreedyRoundProgram.familyWire (rows edge states initial budget)).length ≤
      (2 * m + 2) * states.length + 1 := by
  rw [familyWire_rows edge states initial budget ell hlen hbudget,
    words_eq_smallRows edge states initial budget ell hbudget]
  exact CanonicalTargetCorrectness.smallRows_bits_le edge states initial states ell hlen

end Sudoku.OuterCanonicalRows
