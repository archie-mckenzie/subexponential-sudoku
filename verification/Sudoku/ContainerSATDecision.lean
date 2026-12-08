import Sudoku.ContainerSATBatchHandoff
import Sudoku.SATFormulaBatchExecution
import Sudoku.BitProgramPipeline

/-!
The fixed raw-query preprocessor, the concrete native CNF serializer and the
fixed SAT batch controller are assembled into one source program. The physical
handoff includes copying the full batch and resetting the preprocessing bank.
This compositional theorem retains the preprocessor trace premise so that its
concrete implementation can be instantiated without changing the program.
-/

namespace Sudoku.ContainerSATDecision

open OAI.Algorithms.SubexponentialSAT BitProgram
open SATFormulaBatchExecution

variable {l₀ r s l : ℕ}

abbrev FinalState (r s : ℕ) :=
  StructuredProgram.State (40 + (r + 3) + 2) (160 + (s + 3) + 2)

def program (outer : Program 40 160 l₀) (sat : Program r s l) :=
  BitProgramPipeline.program (ContainerSATBatchHandoff.program outer)
    (SATBatchController.program sat)

noncomputable def sourceBound (C A : ℝ) (d r s : ℕ) (input : List Bool)
    (outerBound U : ℕ) (records containers : List (List Bool))
    (forms : List Formula) : ℕ :=
  10 * (outerBound +
    ContainerCNFBatchProgram.instructionBound U records.length containers.length + 1) +
  9 * input.length + 526 + SATFormulaBatchExecution.sourceBound C A d r s forms

theorem batchWire_eq_input (U : ℕ) (records containers : List (List Bool))
    (forms : List Formula)
    (hwords : ContainerCNFBatchProgram.batchWords U records containers =
      forms.map (fun F => Encoding.encodeCNF F.2)) :
    ContainerCNFBatchProgram.batchWire U records containers =
      SATFormulaBatchExecution.input forms := by
  unfold ContainerCNFBatchProgram.batchWire SATFormulaBatchExecution.input
    SATBatchController.wireWords
  rw [hwords]

/-- The formula list is a mathematical description of the actual serializer
output, never an extra input or an executable oracle. Repeated formulas remain
present in both the source bound and the physical batch. -/
theorem source_trace (outer : Program 40 160 l₀) (sat : Program r s l)
    (C A : ℝ) (d : ℕ) (hsat : SourceContract sat C A d)
    (input : List Bool) (outerTime outerBound U : ℕ)
    (records containers : List (List Bool)) (forms : List Formula)
    (before : StructuredProgram.State 40 160)
    (houter : Trace outer outerTime (initial outer input) (before.withPC none))
    (htime : outerTime ≤ outerBound)
    (hready : ContainerSATBatchHandoff.Ready U records containers before)
    (hrows : ∀ row ∈ records, row.length = U)
    (hcontainers : ∀ bits ∈ containers, bits.length = records.length)
    (hwords : ContainerCNFBatchProgram.batchWords U records containers =
      forms.map (fun F => Encoding.encodeCNF F.2))
    (hwidth : ∀ F ∈ forms, SAT.WidthAtMost 3 F.2) :
    ∃ t, ∃ final : FinalState r s, Trace (program outer sat) t
        (initial (program outer sat) input) (final.withPC none) ∧
      t ≤ sourceBound C A d r s input outerBound U records containers forms ∧
      final.stacks (program outer sat).outputStack = [result forms] := by
  obtain ⟨firstTime, first, hfirst, hfirstTime, hfirstWord⟩ :=
    ContainerSATBatchHandoff.source_trace outer input outerTime U records containers before
      houter hready hrows hcontainers
  rw [batchWire_eq_input U records containers forms hwords] at hfirstWord
  obtain ⟨secondTime, second, hsecond, hsecondTime, hsecondWord⟩ :=
    SATFormulaBatchExecution.source_trace sat C A d hsat forms hwidth
  obtain ⟨t, final, htrace, ht, hword⟩ :=
    BitProgramPipeline.source_trace (ContainerSATBatchHandoff.program outer)
      (SATBatchController.program sat) input (SATFormulaBatchExecution.input forms)
      firstTime secondTime first second hfirst hfirstWord hsecond
  refine ⟨t, final, htrace, ?_, hword.trans hsecondWord⟩
  change t ≤ 10 * firstTime + 9 * input.length + 3 * 160 + 40 + secondTime + 6 at ht
  unfold sourceBound
  omega

noncomputable abbrev machine (outer : Program 40 160 l₀) (sat : Program r s l) :=
  SqrtLogSpace.GuardedCompiler.primitive (program outer sat)

/-- Compilation preserves the complete one-bit result on the physical tape;
the factor seven includes execution of the primitive compiler. -/
theorem primitive_execution (outer : Program 40 160 l₀) (sat : Program r s l)
    (C A : ℝ) (d : ℕ) (hsat : SourceContract sat C A d)
    (input : List Bool) (outerTime outerBound U : ℕ)
    (records containers : List (List Bool)) (forms : List Formula)
    (before : StructuredProgram.State 40 160)
    (houter : Trace outer outerTime (initial outer input) (before.withPC none))
    (htime : outerTime ≤ outerBound)
    (hready : ContainerSATBatchHandoff.Ready U records containers before)
    (hrows : ∀ row ∈ records, row.length = U)
    (hcontainers : ∀ bits ∈ containers, bits.length = records.length)
    (hwords : ContainerCNFBatchProgram.batchWords U records containers =
      forms.map (fun F => Encoding.encodeCNF F.2))
    (hwidth : ∀ F ∈ forms, SAT.WidthAtMost 3 F.2) :
    ∃ cfg : (machine outer sat).Cfg,
      Computation.RunsIn (machine outer sat).step
        (7 * sourceBound C A d r s input outerBound U records containers forms)
        ((machine outer sat).init input) cfg ∧
      cfg.state = .inl (result forms) ∧
      cfg.tapes (program outer sat).outputStack =
        Turing.Tape.mk₁ [some (result forms)] := by
  obtain ⟨t, final, ht, hn, hw⟩ := source_trace outer sat C A d hsat input
    outerTime outerBound U records containers forms before houter htime hready
    hrows hcontainers hwords hwidth
  exact SqrtLogSpace.GuardedCompiler.primitive_word_execution (program outer sat)
    ⟨t, hn, ht⟩ rfl hw

end Sudoku.ContainerSATDecision
