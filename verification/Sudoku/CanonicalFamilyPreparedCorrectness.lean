import Sudoku.CanonicalFamilyRuntime
import Sudoku.CanonicalFamilyRepresentations
import Sudoku.CanonicalTargetCorrectness

/-!
# Executing the canonical-family stage from prepared input stacks

The masks, stable binary weights, sentinel and finite budget below discharge
all representation and width conditions of the fixed program. The final
primitive execution includes every target query, deletion recovery, record
emission, workspace reset and cardinality-filter operation in that program.

The input is an explicitly prepared machine state. Constructing its static
streams and the bounded-target basis is not asserted by this theorem.
-/

namespace Sudoku.CanonicalFamilyPreparedCorrectness

open OAI.Algorithms.SubexponentialSAT
open BitProgram
open SmallCoverDPFamilySemantics
open FinMaskSelection

abbrev Word := List Bool
abbrev Data := StructuredProgram.State 32 64

variable {m N : ℕ}

abbrev family (edge : Fin m → Finset (Fin N)) :=
  records edge CanonicalWeightBits.word (List.finRange m)

abbrev limit (ell : ℕ) : Word := List.replicate (ell + 1) false

abbrev invariant (edge : Fin m → Finset (Fin N))
    (states : List (Finset (Fin N))) (initial : Word) (base : Data) : Prop :=
  CanonicalRecoveryCallback.Invariant (CoverSentinelProgram.word m) (masks states)
    (family edge) initial (CoverFiniteBudgetProgram.word m) base

abbrev outputRows (edge : Fin m → Finset (Fin N))
    (states : List (Finset (Fin N))) (initial : Word) (ell : ℕ) : List Word :=
  CanonicalFamilyProgram.rows (CoverSentinelProgram.word m) (masks states)
    (family edge) initial (CoverFiniteBudgetProgram.word m) (limit ell)

def sizeBound (m B N ell : ℕ) : ℕ := m + B + N + (2 * m + 2) + (ell + 1) + 2

def sourceBudget (m B N ell : ℕ) : ℕ :=
  10000000000000000 * sizeBound m B N ell ^ 7

noncomputable def primitiveBudget (m B N ell : ℕ) : ℕ :=
  CanonicalFamilyRuntime.primitiveCoefficient * sizeBound m B N ell ^ 7

/-- The source exponent is independent of the board, state count and
membership mask; widths are the actual binary widths `2*m+2`. -/
theorem source_budget_eq (m B N ell : ℕ) :
    sourceBudget m B N ell =
      10000000000000000 * (m + B + N + (2 * m + 2) + (ell + 1) + 2) ^ 7 := rfl

theorem primitive_budget_eq (m B N ell : ℕ) :
    primitiveBudget m B N ell =
      CanonicalFamilyRuntime.primitiveCoefficient *
        (m + B + N + (2 * m + 2) + (ell + 1) + 2) ^ 7 := rfl

/-- An actual run of the fixed source program, after specializing every
data-width and compatibility premise to the concrete stable-index encoding. -/
theorem source_prepared (edge : Fin m → Finset (Fin N))
    (states : List (Finset (Fin N))) (initial : Word) (ell : ℕ)
    (hlen : initial.length = m)
    (hclosed : ∀ e, ∀ s ∈ states, s \ edge e ∈ states)
    (base : Data) (hi : invariant edge states initial base)
    (hout : base.stacks 58 = ProgramEncoding.encodeRecords [])
    (hlimit : base.stacks 59 = limit ell) :
    ∃ final,
      invariant edge states initial final ∧
      final.stacks 43 = [] ∧ final.stacks 44 = [] ∧ final.stacks 59 = limit ell ∧
      final.stacks 58 = ProgramEncoding.encodeRecords (outputRows edge states initial ell) ∧
      RunsIn CanonicalFamilyProgram.program (sourceBudget m states.length N ell)
        ((CanonicalFamilyProgram.inputState base (masks states)).withPC
          (some CanonicalFamilyProgram.program.entry)) (final.withPC none) := by
  have hselection : initial.length = (family edge).length := by
    simpa only [CanonicalFamilyRepresentations.records_length] using hlen
  have hr := CanonicalFamilyRuntime.source_runs_polynomial
    (CoverSentinelProgram.word m) (masks states) (family edge) initial
    (CoverFiniteBudgetProgram.word m) (limit ell) N (2 * m + 2)
    (CanonicalFamilyRepresentations.masks_width states)
    (CanonicalFamilyRepresentations.compatible_targets edge states hclosed)
    hselection (CanonicalFamilyRepresentations.sentinel_width m)
    (CanonicalFamilyRepresentations.initialBudget_width m)
    (CanonicalFamilyRepresentations.record_weight_width edge) base hi hout hlimit
  obtain ⟨final, hf, h43, h44, h59, h58, t, ht, htrace⟩ := hr
  refine ⟨final, hf, h43, h44, h59, h58, t, ?_, htrace⟩
  simpa only [CanonicalFamilyRepresentations.records_length, masks_length,
    limit, List.length_replicate, CanonicalFamilyRuntime.sourceBound,
    sourceBudget, sizeBound] using ht

/-- Actual primitive transitions of the single fixed family program.
The prepared input state remains part of the theorem's statement. -/
theorem primitive_prepared (edge : Fin m → Finset (Fin N))
    (states : List (Finset (Fin N))) (initial : Word) (ell : ℕ)
    (hlen : initial.length = m)
    (hclosed : ∀ e, ∀ s ∈ states, s \ edge e ∈ states)
    (base : Data) (hi : invariant edge states initial base)
    (hout : base.stacks 58 = ProgramEncoding.encodeRecords [])
    (hlimit : base.stacks 59 = limit ell) :
    ∃ final,
      invariant edge states initial final ∧
      final.stacks 43 = [] ∧ final.stacks 44 = [] ∧ final.stacks 59 = limit ell ∧
      final.stacks 58 = ProgramEncoding.encodeRecords (outputRows edge states initial ell) ∧
      Computation.RunsIn (BitProgram.primitive CanonicalFamilyProgram.program).step
        (primitiveBudget m states.length N ell)
        (BitProgram.primitiveCfg CanonicalFamilyProgram.program
          ((CanonicalFamilyProgram.inputState base (masks states)).withPC
            (some CanonicalFamilyProgram.program.entry)))
        (BitProgram.primitiveCfg CanonicalFamilyProgram.program (final.withPC none)) := by
  have hselection : initial.length = (family edge).length := by
    simpa only [CanonicalFamilyRepresentations.records_length] using hlen
  have hr := CanonicalFamilyRuntime.primitive_runs_polynomial
    (CoverSentinelProgram.word m) (masks states) (family edge) initial
    (CoverFiniteBudgetProgram.word m) (limit ell) N (2 * m + 2)
    (CanonicalFamilyRepresentations.masks_width states)
    (CanonicalFamilyRepresentations.compatible_targets edge states hclosed)
    hselection (CanonicalFamilyRepresentations.sentinel_width m)
    (CanonicalFamilyRepresentations.initialBudget_width m)
    (CanonicalFamilyRepresentations.record_weight_width edge) base hi hout hlimit
  obtain ⟨final, hf, h43, h44, h59, h58, t, ht, htrace⟩ := hr
  refine ⟨final, hf, h43, h44, h59, h58, t, ?_, htrace⟩
  simpa only [CanonicalFamilyRepresentations.records_length, masks_length,
    limit, List.length_replicate, primitiveBudget, sizeBound] using ht

/-- The primitive run and the complete meaning of its physical output are
proved together. Every canonical cover of size at most `ell` appears once,
with a full-width reversed mask, when the supplied basis contains every
possible target union of `ell` sets of width at most `k`. -/
theorem primitive_prepared_correct (edge : Fin m → Finset (Fin N))
    (states : List (Finset (Fin N))) (initial : Word) (k ell : ℕ)
    (hlen : initial.length = m)
    (hclosed : ∀ e, ∀ s ∈ states, s \ edge e ∈ states)
    (hnodup : states.Nodup) (hwidth : ∀ e, (edge e).card ≤ k)
    (hstates : ∀ target : Finset (Fin N), target.card ≤ k * ell → target ∈ states)
    (base : Data) (hi : invariant edge states initial base)
    (hout : base.stacks 58 = ProgramEncoding.encodeRecords [])
    (hlimit : base.stacks 59 = limit ell) :
    ∃ final,
      invariant edge states initial final ∧
      final.stacks 43 = [] ∧ final.stacks 44 = [] ∧ final.stacks 59 = limit ell ∧
      final.stacks 58 = ProgramEncoding.encodeRecords (outputRows edge states initial ell) ∧
      (outputRows edge states initial ell).Nodup ∧
      (∀ row ∈ outputRows edge states initial ell, row.length = m) ∧
      ((outputRows edge states initial ell).map (fun row => decode m row.reverse)).toFinset =
        (CanonicalCover.family (decode m initial) edge CanonicalWeights.weight).filter
          (fun chosen => chosen.card ≤ ell) ∧
      (final.stacks 58).length ≤ (2 * m + 2) * states.length + 1 ∧
      Computation.RunsIn (BitProgram.primitive CanonicalFamilyProgram.program).step
        (CanonicalFamilyRuntime.primitiveCoefficient *
          (m + states.length + N + (2 * m + 2) + (ell + 1) + 2) ^ 7)
        (BitProgram.primitiveCfg CanonicalFamilyProgram.program
          ((CanonicalFamilyProgram.inputState base (masks states)).withPC
            (some CanonicalFamilyProgram.program.entry)))
        (BitProgram.primitiveCfg CanonicalFamilyProgram.program (final.withPC none)) := by
  obtain ⟨final, hf, h43, h44, h59, h58, hrun⟩ :=
    primitive_prepared edge states initial ell hlen hclosed base hi hout hlimit
  refine ⟨final, hf, h43, h44, h59, h58, ?_, ?_, ?_, ?_, hrun⟩
  · exact CanonicalTargetCorrectness.program_rows_nodup edge states initial ell
      hlen hclosed hnodup
  · intro row hr
    exact CanonicalTargetCorrectness.program_rows_width edge states initial ell hlen row hr
  · exact CanonicalTargetCorrectness.program_rows_complete edge states initial k ell
      hlen hclosed hwidth hstates
  · rw [h58]
    simp only [outputRows, family, limit, CanonicalTargetCorrectness.program_rows_eq]
    exact CanonicalTargetCorrectness.smallRows_bits_le edge states initial states ell hlen

end Sudoku.CanonicalFamilyPreparedCorrectness
