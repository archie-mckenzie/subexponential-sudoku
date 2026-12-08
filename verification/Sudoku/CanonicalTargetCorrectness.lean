import Sudoku.CanonicalRecoveryCallback
import Sudoku.CanonicalMaskRecoveryCorrectness
import Sudoku.CanonicalTargetList
import Sudoku.FinMaskCardinality
import Sudoku.CanonicalFamilyProgram

/-!
# The concrete canonical-family output stream

The native iterator emits reversed membership masks, and the native support
filter retains precisely covers of at most `ell` candidates. This module
identifies that stream with the canonical covers whose targets were
enumerated. Recovered targets determine their masks' covered unions, so no
deduplication pass is needed.
-/

namespace Sudoku.CanonicalTargetCorrectness

open OAI.Algorithms.SubexponentialSAT
open SmallCoverDPFamilySemantics
open FinMaskSelection

abbrev Word := List Bool
abbrev Records := List Word

variable {m N : ℕ}

/-- The actual callback's semantic function, with the original full family
and the direct binary words for its permanent candidate indices. -/
def callback (edge : Fin m → Finset (Fin N))
    (states : List (Finset (Fin N))) (initial : Word) : Word → Option Word :=
  CanonicalRecoveryCallback.recover (CoverSentinelProgram.word m) (masks states)
    (records edge CanonicalWeightBits.word (List.finRange m)) initial
    (CoverFiniteBudgetProgram.word m)

/-- Physical records retain reversed candidate masks. -/
def rows (edge : Fin m → Finset (Fin N)) (states : List (Finset (Fin N)))
    (initial : Word) (targets : List (Finset (Fin N))) : Records :=
  CanonicalTargetDriver.recoveredRows (callback edge states initial) (masks targets)

/-- This is the exact record order after the native iterator and filter,
which each reverse the order of their input records. -/
def smallRows (edge : Fin m → Finset (Fin N)) (states : List (Finset (Fin N)))
    (initial : Word) (targets : List (Finset (Fin N))) (ell : ℕ) : Records :=
  (((rows edge states initial targets).reverse.filter
    (SqrtLog.SupportProgram.Filter.keep (ell + 1))).reverse)

def key (edge : Fin m → Finset (Fin N)) (bits : Word) : Word :=
  mask (CanonicalCover.covered edge (decode m bits))

/-- The semantic family selected by an explicit target list and cover-size
limit. This definition uses the stable global index weights. -/
def smallFamily (edge : Fin m → Finset (Fin N)) (initial : Word)
    (targets : List (Finset (Fin N))) (ell : ℕ) : Finset (Finset (Fin m)) :=
  (CanonicalCover.family (decode m initial) edge CanonicalWeights.weight).filter
    (fun chosen => CanonicalCover.covered edge chosen ∈ targets ∧ chosen.card ≤ ell)

theorem callback_eq (edge : Fin m → Finset (Fin N))
    (states : List (Finset (Fin N))) (initial target : Word) :
    callback edge states initial target =
      CanonicalMaskRecoveryCorrectness.recover (CoverSentinelProgram.word m) (masks states)
        (records edge CanonicalWeightBits.word (List.finRange m))
        initial (CoverFiniteBudgetProgram.word m) target := rfl

theorem callback_width (edge : Fin m → Finset (Fin N))
    (states : List (Finset (Fin N))) (initial target result : Word)
    (hlen : initial.length = m) (hresult : callback edge states initial target = some result) :
    result.length = m :=
  (CanonicalRecoveryCallback.recovered_length _ _ _ _ _ _ _ hresult).trans hlen

theorem callback_correct (edge : Fin m → Finset (Fin N))
    (states : List (Finset (Fin N))) (initial : Word) (hlen : initial.length = m)
    (hclosed : ∀ e, ∀ s ∈ states, s \ edge e ∈ states)
    (target : Finset (Fin N)) (htarget : target ∈ states) (result : Word)
    (hresult : callback edge states initial (mask target) = some result) :
    result.length = m ∧ CanonicalCover.covered edge (decode m result) = target ∧
      CanonicalCover.IsCanonical (decode m initial) edge CanonicalWeights.weight
        (decode m result) := by
  obtain ⟨hr, hc, hn, _⟩ := CanonicalMaskRecoveryCorrectness.canonical_recover_correct
    edge states target initial result hlen hclosed htarget hresult
  exact ⟨hr, hc, hn⟩

theorem callback_key_on (edge : Fin m → Finset (Fin N))
    (states targets : List (Finset (Fin N))) (initial : Word)
    (hlen : initial.length = m)
    (hclosed : ∀ e, ∀ s ∈ states, s \ edge e ∈ states)
    (htargets : ∀ target ∈ targets, target ∈ states)
    (target : Word) (htarget : target ∈ masks targets) (result : Word)
    (hresult : callback edge states initial target = some result) :
    key edge result = target := by
  obtain ⟨target, ht, rfl⟩ := List.mem_map.mp htarget
  exact congrArg mask
    (callback_correct edge states initial hlen hclosed target (htargets target ht)
      result hresult).2.1

theorem smallRows_eq_filter (edge : Fin m → Finset (Fin N))
    (states : List (Finset (Fin N))) (initial : Word)
    (targets : List (Finset (Fin N))) (ell : ℕ) :
    smallRows edge states initial targets ell =
      (rows edge states initial targets).filter (SqrtLog.SupportProgram.Filter.keep (ell + 1)) :=
  CanonicalTargetDriver.filtered_order (callback edge states initial) (masks targets) ell

/-- Every raw callback record has exactly the original number of candidate
positions. This also covers zero-length candidate families. -/
theorem rows_width (edge : Fin m → Finset (Fin N))
    (states : List (Finset (Fin N))) (initial : Word)
    (targets : List (Finset (Fin N))) (hlen : initial.length = m)
    (row : Word) (hrow : row ∈ rows edge states initial targets) : row.length = m := by
  obtain ⟨target, _, hresult⟩ :=
    (CanonicalTargetList.recoveredRows_mem_iff _ _ row).mp hrow
  simpa only [List.length_reverse] using
    callback_width edge states initial target row.reverse hlen hresult

theorem smallRows_width (edge : Fin m → Finset (Fin N))
    (states : List (Finset (Fin N))) (initial : Word)
    (targets : List (Finset (Fin N))) (ell : ℕ) (hlen : initial.length = m)
    (row : Word) (hrow : row ∈ smallRows edge states initial targets ell) : row.length = m := by
  rw [smallRows_eq_filter] at hrow
  exact rows_width edge states initial targets hlen row (List.mem_filter.mp hrow).1

theorem keep_iff_card (ell : ℕ) (bits : Word) (hlen : bits.length = m) :
    SqrtLog.SupportProgram.Filter.keep (ell + 1) bits.reverse = true ↔
      (decode m bits).card ≤ ell := by
  rw [CanonicalTargetDriver.keep_iff, decide_eq_true_eq,
    ← FinMaskCardinality.decode_card_count bits hlen]

/-- The physical mask stream has no duplicate records. The key equation is
required only on targets actually passed to the callback. -/
theorem rows_nodup (edge : Fin m → Finset (Fin N))
    (states targets : List (Finset (Fin N))) (initial : Word)
    (hlen : initial.length = m)
    (hclosed : ∀ e, ∀ s ∈ states, s \ edge e ∈ states)
    (htargets : ∀ target ∈ targets, target ∈ states) (hnodup : targets.Nodup) :
    (rows edge states initial targets).Nodup := by
  apply CanonicalTargetList.recoveredRows_nodup_on (callback edge states initial)
    (key edge) (masks targets)
  · exact hnodup.map (SmallCoverMaskSemantics.mask_injective N)
  · exact callback_key_on edge states targets initial hlen hclosed htargets

theorem smallRows_nodup (edge : Fin m → Finset (Fin N))
    (states targets : List (Finset (Fin N))) (initial : Word) (ell : ℕ)
    (hlen : initial.length = m)
    (hclosed : ∀ e, ∀ s ∈ states, s \ edge e ∈ states)
    (htargets : ∀ target ∈ targets, target ∈ states) (hnodup : targets.Nodup) :
    (smallRows edge states initial targets ell).Nodup := by
  rw [smallRows_eq_filter]
  exact (rows_nodup edge states targets initial hlen hclosed htargets hnodup).filter _

/-- A physical output record is precisely a full-width mask of a canonical
small cover whose covered target was included in the generated list. -/
theorem mem_smallRows_iff (edge : Fin m → Finset (Fin N))
    (states targets : List (Finset (Fin N))) (initial : Word) (ell : ℕ)
    (hlen : initial.length = m)
    (hclosed : ∀ e, ∀ s ∈ states, s \ edge e ∈ states)
    (htargets : ∀ target ∈ targets, target ∈ states) (row : Word) :
    row ∈ smallRows edge states initial targets ell ↔
      row.length = m ∧
      CanonicalCover.IsCanonical (decode m initial) edge CanonicalWeights.weight
        (decode m row.reverse) ∧
      CanonicalCover.covered edge (decode m row.reverse) ∈ targets ∧
      (decode m row.reverse).card ≤ ell := by
  rw [smallRows_eq_filter, List.mem_filter]
  constructor
  · rintro ⟨hrow, hkeep⟩
    obtain ⟨targetWord, htWord, hresult⟩ :=
      (CanonicalTargetList.recoveredRows_mem_iff _ _ row).mp hrow
    obtain ⟨target, htTarget, rfl⟩ := List.mem_map.mp htWord
    obtain ⟨hr, hc, hcanon⟩ := callback_correct edge states initial hlen hclosed target
      (htargets target htTarget) row.reverse hresult
    refine ⟨by simpa only [List.length_reverse] using hr, hcanon, ?_, ?_⟩
    · simpa only [hc] using htTarget
    · apply (keep_iff_card ell row.reverse hr).mp
      simpa only [List.reverse_reverse] using hkeep
  · rintro ⟨hr, hcanon, ht, hcard⟩
    have hrev : row.reverse.length = m := by simpa only [List.length_reverse] using hr
    have hresult := CanonicalMaskRecoveryCorrectness.canonical_recover_complete edge states
      (CanonicalCover.covered edge (decode m row.reverse)) initial hlen hclosed
      (htargets _ ht) (decode m row.reverse) hcanon rfl
    rw [maskOf_indices_decode row.reverse hrev] at hresult
    refine ⟨?_, ?_⟩
    · apply (CanonicalTargetList.recoveredRows_mem_iff _ _ row).mpr
      refine ⟨mask (CanonicalCover.covered edge (decode m row.reverse)), ?_, hresult⟩
      exact List.mem_map.mpr ⟨_, ht, rfl⟩
    · have h := (keep_iff_card ell row.reverse hrev).mpr hcard
      simpa only [List.reverse_reverse] using h

@[simp] theorem mem_smallFamily (edge : Fin m → Finset (Fin N))
    (initial : Word) (targets : List (Finset (Fin N))) (ell : ℕ) (chosen : Finset (Fin m)) :
    chosen ∈ smallFamily edge initial targets ell ↔
      CanonicalCover.IsCanonical (decode m initial) edge CanonicalWeights.weight chosen ∧
      CanonicalCover.covered edge chosen ∈ targets ∧ chosen.card ≤ ell := by
  simp only [smallFamily, Finset.mem_filter, CanonicalCover.mem_family]

/-- Direct membership in the canonical family determines the exact reversed
word stored in the physical stream. -/
theorem mem_smallRows_iff_family (edge : Fin m → Finset (Fin N))
    (states targets : List (Finset (Fin N))) (initial : Word) (ell : ℕ)
    (hlen : initial.length = m)
    (hclosed : ∀ e, ∀ s ∈ states, s \ edge e ∈ states)
    (htargets : ∀ target ∈ targets, target ∈ states) (row : Word) :
    row ∈ smallRows edge states initial targets ell ↔
      ∃ chosen ∈ smallFamily edge initial targets ell,
        (RecoveryProgramMask.maskOf m (indices chosen)).reverse = row := by
  rw [mem_smallRows_iff edge states targets initial ell hlen hclosed htargets row]
  constructor
  · rintro ⟨hr, hcanon, ht, hcard⟩
    refine ⟨decode m row.reverse, (mem_smallFamily _ _ _ _ _).mpr ⟨hcanon, ht, hcard⟩, ?_⟩
    rw [maskOf_indices_decode row.reverse (by simpa only [List.length_reverse] using hr),
      List.reverse_reverse]
  · rintro ⟨chosen, hchosen, rfl⟩
    obtain ⟨hc, ht, hs⟩ := (mem_smallFamily _ _ _ _ _).mp hchosen
    simpa only [List.length_reverse, RecoveryProgramMask.maskOf_length,
      List.reverse_reverse, decode_maskOf_indices] using
      (show m = m ∧ CanonicalCover.IsCanonical (decode m initial) edge
        CanonicalWeights.weight chosen ∧ CanonicalCover.covered edge chosen ∈ targets ∧
        chosen.card ≤ ell from ⟨rfl, hc, ht, hs⟩)

/-- Exact finite-set identification of the encoded canonical family. -/
theorem smallRows_toFinset (edge : Fin m → Finset (Fin N))
    (states targets : List (Finset (Fin N))) (initial : Word) (ell : ℕ)
    (hlen : initial.length = m)
    (hclosed : ∀ e, ∀ s ∈ states, s \ edge e ∈ states)
    (htargets : ∀ target ∈ targets, target ∈ states) :
    (smallRows edge states initial targets ell).toFinset =
      (smallFamily edge initial targets ell).image
        (fun chosen => (RecoveryProgramMask.maskOf m (indices chosen)).reverse) := by
  ext row
  rw [List.mem_toFinset, Finset.mem_image]
  exact mem_smallRows_iff_family edge states targets initial ell hlen hclosed htargets row

/-- Parsing the reversed payloads gives exactly the canonical finite family. -/
theorem decoded_smallRows (edge : Fin m → Finset (Fin N))
    (states targets : List (Finset (Fin N))) (initial : Word) (ell : ℕ)
    (hlen : initial.length = m)
    (hclosed : ∀ e, ∀ s ∈ states, s \ edge e ∈ states)
    (htargets : ∀ target ∈ targets, target ∈ states) :
    ((smallRows edge states initial targets ell).map
      (fun row => decode m row.reverse)).toFinset = smallFamily edge initial targets ell := by
  ext chosen
  simp only [List.mem_toFinset, List.mem_map]
  constructor
  · rintro ⟨row, hrow, rfl⟩
    obtain ⟨_, hc, ht, hs⟩ :=
      (mem_smallRows_iff edge states targets initial ell hlen hclosed htargets row).mp hrow
    exact (mem_smallFamily _ _ _ _ _).mpr ⟨hc, ht, hs⟩
  · intro hc
    refine ⟨(RecoveryProgramMask.maskOf m (indices chosen)).reverse, ?_, ?_⟩
    · exact (mem_smallRows_iff_family edge states targets initial ell hlen hclosed htargets _).mpr
        ⟨chosen, hc, rfl⟩
    · simp only [List.reverse_reverse, decode_maskOf_indices]

theorem smallRows_length_le (edge : Fin m → Finset (Fin N))
    (states : List (Finset (Fin N))) (initial : Word)
    (targets : List (Finset (Fin N))) (ell : ℕ) :
    (smallRows edge states initial targets ell).length ≤ targets.length := by
  rw [smallRows_eq_filter]
  exact (List.length_filter_le _ _).trans
    ((CanonicalTargetDriver.recoveredRows_length_le _ _).trans_eq (masks_length targets))

theorem smallRows_bits_le (edge : Fin m → Finset (Fin N))
    (states : List (Finset (Fin N))) (initial : Word)
    (targets : List (Finset (Fin N))) (ell : ℕ) (hlen : initial.length = m) :
    (ProgramEncoding.encodeRecords (smallRows edge states initial targets ell)).length ≤
      (2 * m + 2) * targets.length + 1 := by
  exact (CanonicalTargetDriver.records_bits_le _ m
    (fun row hr => (smallRows_width edge states initial targets ell hlen row hr).le)).trans
    (Nat.add_le_add_right (Nat.mul_le_mul_left _
      (smallRows_length_le edge states initial targets ell)) 1)

/-- The result named in the actual fixed program's execution theorem is
exactly the list analyzed here; its unary threshold has `ell + 1` bits. -/
theorem program_rows_eq (edge : Fin m → Finset (Fin N))
    (states : List (Finset (Fin N))) (initial : Word) (ell : ℕ) :
    CanonicalFamilyProgram.rows (CoverSentinelProgram.word m) (masks states)
      (records edge CanonicalWeightBits.word (List.finRange m)) initial
      (CoverFiniteBudgetProgram.word m) (List.replicate (ell + 1) false) =
        smallRows edge states initial states ell := by
  rw [smallRows_eq_filter]
  simp only [CanonicalFamilyProgram.rows, rows, callback, List.length_replicate]

/-- Duplicate freedom for the concrete program's exact output expression. -/
theorem program_rows_nodup (edge : Fin m → Finset (Fin N))
    (states : List (Finset (Fin N))) (initial : Word) (ell : ℕ)
    (hlen : initial.length = m)
    (hclosed : ∀ e, ∀ s ∈ states, s \ edge e ∈ states) (hnodup : states.Nodup) :
    (CanonicalFamilyProgram.rows (CoverSentinelProgram.word m) (masks states)
      (records edge CanonicalWeightBits.word (List.finRange m)) initial
      (CoverFiniteBudgetProgram.word m) (List.replicate (ell + 1) false)).Nodup := by
  rw [program_rows_eq]
  exact smallRows_nodup edge states states initial ell hlen hclosed (fun _ h => h) hnodup

theorem program_rows_width (edge : Fin m → Finset (Fin N))
    (states : List (Finset (Fin N))) (initial : Word) (ell : ℕ)
    (hlen : initial.length = m) (row : Word)
    (hrow : row ∈ CanonicalFamilyProgram.rows (CoverSentinelProgram.word m) (masks states)
      (records edge CanonicalWeightBits.word (List.finRange m)) initial
      (CoverFiniteBudgetProgram.word m) (List.replicate (ell + 1) false)) :
    row.length = m := by
  rw [program_rows_eq] at hrow
  exact smallRows_width edge states initial states ell hlen row hrow

theorem program_rows_membership (edge : Fin m → Finset (Fin N))
    (states : List (Finset (Fin N))) (initial : Word) (ell : ℕ)
    (hlen : initial.length = m)
    (hclosed : ∀ e, ∀ s ∈ states, s \ edge e ∈ states) (row : Word) :
    row ∈ CanonicalFamilyProgram.rows (CoverSentinelProgram.word m) (masks states)
      (records edge CanonicalWeightBits.word (List.finRange m)) initial
      (CoverFiniteBudgetProgram.word m) (List.replicate (ell + 1) false) ↔
      row.length = m ∧
      CanonicalCover.IsCanonical (decode m initial) edge CanonicalWeights.weight
        (decode m row.reverse) ∧
      CanonicalCover.covered edge (decode m row.reverse) ∈ states ∧
      (decode m row.reverse).card ≤ ell := by
  rw [program_rows_eq]
  exact mem_smallRows_iff edge states states initial ell hlen hclosed (fun _ h => h) row

/-- Enumerating every target of size at most `k * ell` includes the union
of every cover of at most `ell` sets of width at most `k`. -/
theorem smallFamily_complete (edge : Fin m → Finset (Fin N))
    (states : List (Finset (Fin N))) (initial : Word) (k ell : ℕ)
    (hwidth : ∀ e, (edge e).card ≤ k)
    (hstates : ∀ target : Finset (Fin N), target.card ≤ k * ell → target ∈ states) :
    smallFamily edge initial states ell =
      (CanonicalCover.family (decode m initial) edge CanonicalWeights.weight).filter
        (fun chosen => chosen.card ≤ ell) := by
  ext chosen
  rw [mem_smallFamily, Finset.mem_filter, CanonicalCover.mem_family]
  constructor
  · rintro ⟨hc, _, hs⟩
    exact ⟨hc, hs⟩
  · rintro ⟨hc, hs⟩
    refine ⟨hc, hstates _ ?_, hs⟩
    exact (CanonicalCover.covered_card_le edge chosen k (fun e _ => hwidth e)).trans
      (Nat.mul_le_mul_left k hs)

/-- With the full bounded-target basis, parsing the concrete program's
output yields all and only the canonical covers of at most `ell` candidates. -/
theorem program_rows_complete (edge : Fin m → Finset (Fin N))
    (states : List (Finset (Fin N))) (initial : Word) (k ell : ℕ)
    (hlen : initial.length = m)
    (hclosed : ∀ e, ∀ s ∈ states, s \ edge e ∈ states)
    (hwidth : ∀ e, (edge e).card ≤ k)
    (hstates : ∀ target : Finset (Fin N), target.card ≤ k * ell → target ∈ states) :
    ((CanonicalFamilyProgram.rows (CoverSentinelProgram.word m) (masks states)
      (records edge CanonicalWeightBits.word (List.finRange m)) initial
      (CoverFiniteBudgetProgram.word m) (List.replicate (ell + 1) false)).map
        (fun row => decode m row.reverse)).toFinset =
      (CanonicalCover.family (decode m initial) edge CanonicalWeights.weight).filter
        (fun chosen => chosen.card ≤ ell) := by
  rw [program_rows_eq,
    decoded_smallRows edge states states initial ell hlen hclosed (fun _ h => h),
    smallFamily_complete edge states initial k ell hwidth hstates]

end Sudoku.CanonicalTargetCorrectness
