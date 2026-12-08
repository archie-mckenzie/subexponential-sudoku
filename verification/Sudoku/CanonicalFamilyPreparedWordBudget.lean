import Sudoku.CanonicalFamilyPreparedCorrectness

/-!
# Prepared family execution with the actual unary budget word

The support filter uses the length of its preserved budget stack. Runtime
parameters may therefore store `false :: replicate ell true`; no change to
those bits, or an uncharged conversion to an all-false word, is needed.
-/

namespace Sudoku.CanonicalFamilyPreparedWordBudget

open OAI.Algorithms.SubexponentialSAT BitProgram
open SmallCoverDPFamilySemantics
open CanonicalFamilyPreparedCorrectness

variable {m N : ℕ}

theorem rows_eq (edge : Fin m → Finset (Fin N))
    (states : List (Finset (Fin N))) (initial budget : Word) (ell : ℕ)
    (hbudget : budget.length = ell + 1) :
    CanonicalFamilyProgram.rows (CoverSentinelProgram.word m) (masks states)
      (family edge) initial (CoverFiniteBudgetProgram.word m) budget =
        outputRows edge states initial ell := by
  simp only [CanonicalFamilyProgram.rows, outputRows, limit, hbudget, List.length_replicate]

/-- The actual source trace preserves the supplied budget bits and includes
their full copying/scanning cost. Only its length affects accepted records. -/
theorem source_prepared_budget (edge : Fin m → Finset (Fin N))
    (states : List (Finset (Fin N))) (initial budget : Word) (ell : ℕ)
    (hlen : initial.length = m) (hbudget : budget.length = ell + 1)
    (hclosed : ∀ e, ∀ s ∈ states, s \ edge e ∈ states)
    (base : Data) (hi : invariant edge states initial base)
    (hout : base.stacks 58 = ProgramEncoding.encodeRecords [])
    (hlimit : base.stacks 59 = budget) :
    ∃ final,
      invariant edge states initial final ∧
      final.stacks 43 = [] ∧ final.stacks 44 = [] ∧ final.stacks 59 = budget ∧
      final.stacks 58 = ProgramEncoding.encodeRecords (outputRows edge states initial ell) ∧
      RunsIn CanonicalFamilyProgram.program (sourceBudget m states.length N ell)
        ((CanonicalFamilyProgram.inputState base (masks states)).withPC
          (some CanonicalFamilyProgram.program.entry)) (final.withPC none) := by
  obtain ⟨final, hf, h43, h44, h59, h58, hrun⟩ :=
    CanonicalFamilyRuntime.source_runs_polynomial
      (CoverSentinelProgram.word m) (masks states) (family edge) initial
      (CoverFiniteBudgetProgram.word m) budget N (2 * m + 2)
      (CanonicalFamilyRepresentations.masks_width states)
      (CanonicalFamilyRepresentations.compatible_targets edge states hclosed)
      (CanonicalFamilyRepresentations.selection_length edge initial hlen)
      (CanonicalFamilyRepresentations.sentinel_width m)
      (CanonicalFamilyRepresentations.initialBudget_width m)
      (CanonicalFamilyRepresentations.record_weight_width edge) base hi hout hlimit
  refine ⟨final, hf, h43, h44, h59, ?_, ?_⟩
  · rw [rows_eq edge states initial budget ell hbudget] at h58
    exact h58
  · simpa only [CanonicalFamilyRepresentations.records_length, masks_length, hbudget,
      CanonicalFamilyRuntime.sourceBound, sourceBudget, sizeBound] using hrun

end Sudoku.CanonicalFamilyPreparedWordBudget
