import Sudoku.SmallCoverDPQueryCorrectness
import Sudoku.CoverSentinelProgram
import Sudoku.CoverFiniteBudgetProgram

/-!
# Representation bounds for the fixed canonical-family program

The static record list contains every original `Fin m` candidate in its
permanent order. State keys and edges use exactly `N` bits; all candidate
weights and both first-query bounds fit the same `2*m+2` bit width. These
are representation facts used to specialize the existing measured program,
not assumptions about an unimplemented preprocessing operation.
-/

namespace Sudoku.CanonicalFamilyRepresentations

open OAI.Algorithms.SubexponentialSAT
open SmallCoverDPFamilySemantics

variable {m N : ℕ}

@[simp] theorem mask_length (target : Finset (Fin N)) : (mask target).length = N :=
  PreprocessingBits.mask_length id target

theorem masks_length_exact (states : List (Finset (Fin N)))
    (key : List Bool) (hkey : key ∈ masks states) : key.length = N := by
  obtain ⟨target, _, rfl⟩ := List.mem_map.mp hkey
  exact mask_length target

theorem masks_width (states : List (Finset (Fin N))) :
    ∀ key ∈ masks states, key.length ≤ N :=
  fun key hkey => (masks_length_exact states key hkey).le

@[simp] theorem records_length (edge : Fin m → Finset (Fin N)) :
    (records edge CanonicalWeightBits.word (List.finRange m)).length = m := by
  simp only [records, List.length_map, List.length_finRange]

theorem record_edge_length (edge : Fin m → Finset (Fin N))
    (pair : List Bool × List Bool)
    (hpair : pair ∈ records edge CanonicalWeightBits.word (List.finRange m)) :
    pair.1.length = N := by
  obtain ⟨candidate, _, rfl⟩ := List.mem_map.mp hpair
  exact mask_length (edge candidate)

theorem record_weight_length (edge : Fin m → Finset (Fin N))
    (pair : List Bool × List Bool)
    (hpair : pair ∈ records edge CanonicalWeightBits.word (List.finRange m)) :
    pair.2.length = m + 1 := by
  obtain ⟨candidate, _, rfl⟩ := List.mem_map.mp hpair
  exact CanonicalWeightBits.word_length candidate

theorem record_weight_width (edge : Fin m → Finset (Fin N)) :
    ∀ pair ∈ records edge CanonicalWeightBits.word (List.finRange m),
      pair.2.length ≤ 2 * m + 2 := by
  intro pair hpair
  rw [record_weight_length edge pair hpair]
  omega

theorem sentinel_width (m : ℕ) : (CoverSentinelProgram.word m).length ≤ 2 * m + 2 :=
  (CoverSentinelProgram.word_length m).le

theorem initialBudget_width (m : ℕ) :
    (CoverFiniteBudgetProgram.word m).length ≤ 2 * m + 2 := by
  rw [CoverFiniteBudgetProgram.word_length]
  omega

theorem initialBudget_value_succ (m : ℕ) :
    BinaryArithmetic.toNat (CoverFiniteBudgetProgram.word m) + 1 =
      BinaryArithmetic.toNat (CoverSentinelProgram.word m) := by
  rw [CoverSentinelProgram.word_value]
  exact CoverFiniteBudgetProgram.word_value_succ m

/-- Full-width masks retain one selection bit for every permanent record. -/
theorem selection_length (edge : Fin m → Finset (Fin N))
    (selection : List Bool) (hlen : selection.length = m) :
    selection.length = (records edge CanonicalWeightBits.word (List.finRange m)).length := by
  rw [records_length]
  exact hlen

/-- Difference-closure of the finite state basis is precisely the keyed
table compatibility required by the executing family loop. -/
theorem compatible_target (edge : Fin m → Finset (Fin N))
    (states : List (Finset (Fin N))) (target : Finset (Fin N))
    (hclosed : ∀ candidate, ∀ state ∈ states, state \ edge candidate ∈ states) :
    SmallCoverDPFamilyExecution.Compatible (masks states) (mask target)
      (records edge CanonicalWeightBits.word (List.finRange m)) :=
  SmallCoverDPQueryCorrectness.compatible_records edge CanonicalWeightBits.word states
    target (List.finRange m) (fun candidate _ state hstate => hclosed candidate state hstate)

/-- The target iterator can use the same static family at every enumerated
state key. No compatibility condition is demanded for other input words. -/
theorem compatible_targets (edge : Fin m → Finset (Fin N))
    (states : List (Finset (Fin N)))
    (hclosed : ∀ candidate, ∀ state ∈ states, state \ edge candidate ∈ states) :
    ∀ target ∈ masks states,
      SmallCoverDPFamilyExecution.Compatible (masks states) target
        (records edge CanonicalWeightBits.word (List.finRange m)) := by
  intro target htarget
  obtain ⟨state, _, rfl⟩ := List.mem_map.mp htarget
  exact compatible_target edge states state hclosed

end Sudoku.CanonicalFamilyRepresentations
