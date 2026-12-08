import Sudoku.OuterCanonicalBounds
import Sudoku.OuterCanonicalSetup
import Sudoku.OuterPreparedCoreCall
import Sudoku.OuterCanonicalBudget
import Sudoku.CanonicalFamilyPreparedWordBudget

/-!
# Physical construction and execution of the outer canonical-family stage

The fixed command constructs both binary bounds from the retained-mask
length, copies every input stream into the canonical core, runs that finite
program, captures its entire output and clears the core. Its execution
theorems start at the caller's actual master stacks; no prepared-core trace
or oracle is supplied as an assumption.
-/

namespace Sudoku.OuterCanonicalStage

set_option maxRecDepth 10000

open OAI.Algorithms.SubexponentialSAT
open BitProgram StructuredCalls
open OuterPreprocessingPorts
open SmallCoverDPFamilySemantics

variable {m N : ℕ}

def parameterWord (ell : ℕ) : Word := false :: List.replicate ell true

@[simp] theorem parameterWord_length (ell : ℕ) : (parameterWord ell).length = ell + 1 := by
  simp [parameterWord]

structure Ready (a : Data) : Prop where
  core : CoreEmpty a
  temporary : a.stacks Port.temporary = []
  canonical : a.stacks Port.canonical = []
  sentinel : a.stacks Port.sentinel = []
  finiteBudget : a.stacks Port.finiteBudget = []

/-- The masters already produced by the preceding input and target stages.
Only these high-port data fields enter this stage's semantic interface. -/
structure Fields (edge : Fin m → Finset (Fin N))
    (states : List (Finset (Fin N))) (initial : Word) (ell : ℕ) (a : Data) : Prop where
  targets : a.stacks Port.targets = ProgramEncoding.encodeRecords (masks states)
  family : a.stacks Port.globalWeighted =
    Subexp.SelectorProgram.rawRecords (records edge CanonicalWeightBits.word (List.finRange m))
  selection : a.stacks Port.retained = initial
  limit : a.stacks Port.ellBudget = parameterWord ell

def command : Code := .seq OuterCanonicalBounds.command
  (.seq OuterCanonicalSetup.command (OuterPreparedCoreCall.command CanonicalFamilyProgram.program))

abbrev program := compiled command Port.input Port.canonical

def sourceBudget (m B N ell : ℕ) : ℕ :=
  1000000000000000000 * CanonicalFamilyPreparedCorrectness.sizeBound m B N ell ^ 7

noncomputable def primitiveCoefficient : ℕ := primitiveOverhead program * 1000000000000000001

/-- The canonical stream and newly constructed bounds are retained in high
master ports. All other high-port data survive and the entire core is empty. -/
structure Result (edge : Fin m → Finset (Fin N))
    (states : List (Finset (Fin N))) (initial : Word) (ell : ℕ) (a b : Data) : Prop where
  core : CoreEmpty b
  temporary : b.stacks Port.temporary = []
  canonical : b.stacks Port.canonical = ProgramEncoding.encodeRecords
    (CanonicalFamilyPreparedCorrectness.outputRows edge states initial ell)
  sentinel : b.stacks Port.sentinel = CoverSentinelProgram.word m
  finiteBudget : b.stacks Port.finiteBudget = CoverFiniteBudgetProgram.word m
  «stacks» : ∀ j : Fin 160, 64 ≤ j.val → j ≠ Port.canonical →
    j ≠ Port.sentinel → j ≠ Port.finiteBudget → b.stacks j = a.stacks j
  registers : ∀ j : Fin 40, 32 ≤ j.val → j ≠ Reg.value → j ≠ Reg.present →
    b.regs j = a.regs j

theorem result_fields (edge : Fin m → Finset (Fin N))
    (states : List (Finset (Fin N))) (initial : Word) (ell : ℕ) (a b : Data)
    (ha : Fields edge states initial ell a) (hr : Result edge states initial ell a b) :
    Fields edge states initial ell b := by
  constructor
  · exact (hr.stacks Port.targets (by decide) (by decide) (by decide) (by decide)).trans ha.targets
  · exact (hr.stacks Port.globalWeighted (by decide) (by decide) (by decide) (by decide)).trans
      ha.family
  · exact (hr.stacks Port.retained (by decide) (by decide) (by decide) (by decide)).trans ha.selection
  · exact (hr.stacks Port.ellBudget (by decide) (by decide) (by decide) (by decide)).trans ha.limit

/-- The complete stage has no supplied execution or cost contract. Every
component is linked to its concrete finite-program proof, and the three
actual transition counts are then bounded by one fixed polynomial. -/
theorem command_eval (edge : Fin m → Finset (Fin N))
    (states : List (Finset (Fin N))) (initial : Word) (ell : ℕ)
    (hlen : initial.length = m)
    (hclosed : ∀ e, ∀ s ∈ states, s \ edge e ∈ states)
    (a : Data) (ha : Ready a) (hfields : Fields edge states initial ell a) :
    ∃ n b, Eval command n a b ∧ n ≤ sourceBudget m states.length N ell ∧
      Result edge states initial ell a b := by
  obtain ⟨nc, mid, hconstruct, hnc, hmid⟩ :=
    OuterCanonicalBounds.command_eval a
      ⟨ha.core, ha.temporary, ha.sentinel, ha.finiteBudget⟩
  have hmidFields : Fields edge states initial ell mid := by
    constructor
    · exact (hmid.stacks Port.targets (by decide) (by decide) (by decide)).trans hfields.targets
    · exact (hmid.stacks Port.globalWeighted (by decide) (by decide) (by decide)).trans hfields.family
    · exact (hmid.stacks Port.retained (by decide) (by decide) (by decide)).trans hfields.selection
    · exact (hmid.stacks Port.ellBudget (by decide) (by decide) (by decide)).trans hfields.limit
  have hs : mid.stacks Port.sentinel = CoverSentinelProgram.word m := by
    simpa only [hfields.selection, hlen] using hmid.sentinel
  have hf : mid.stacks Port.finiteBudget = CoverFiniteBudgetProgram.word m := by
    simpa only [hfields.selection, hlen] using hmid.finiteBudget
  have hmc : mid.stacks Port.canonical = [] :=
    (hmid.stacks Port.canonical (by decide) (by decide) (by decide)).trans ha.canonical
  have hmReady : OuterCanonicalSetup.Ready mid := ⟨hmid.core, hmid.temporary⟩
  have hsetup := OuterCanonicalSetup.command_eval mid hmReady
  have hbase : CanonicalFamilyPreparedCorrectness.invariant edge states initial
      (OuterCanonicalSetup.base mid) := by
    have hi := OuterCanonicalSetup.base_invariant (masks states)
      (records edge CanonicalWeightBits.word (List.finRange m)) mid
      hmidFields.targets hmidFields.family
    simpa only [hs, hf, hmidFields.selection] using hi
  have hbaseLimit : (OuterCanonicalSetup.base mid).stacks 59 = parameterWord ell :=
    (OuterCanonicalSetup.base_limit mid).trans hmidFields.limit
  obtain ⟨localFinal, _, _, _, _, houtput, hsource⟩ :=
    CanonicalFamilyPreparedWordBudget.source_prepared_budget edge states initial
      (parameterWord ell) ell hlen (parameterWord_length ell) hclosed
      (OuterCanonicalSetup.base mid) hbase (OuterCanonicalSetup.base_output mid) hbaseLimit
  have hcore : OuterPreparedCoreCall.project (OuterCanonicalSetup.prepared mid) =
      CanonicalFamilyProgram.inputState (OuterCanonicalSetup.base mid) (masks states) :=
    OuterCanonicalSetup.core_prepared mid hmid.core (masks states) hmidFields.targets
  rw [← hcore] at hsource
  have hpreparedCanonical : (OuterCanonicalSetup.prepared mid).stacks Port.canonical = [] :=
    (OuterCanonicalSetup.prepared_outside mid Port.canonical (by decide)).trans hmc
  obtain ⟨nr, b, hrun, hnr, hbCore, hbOutput, hbTemporary, hbStacks, hbRegs⟩ :=
    OuterPreparedCoreCall.execute_runsIn CanonicalFamilyProgram.program
      (OuterCanonicalSetup.prepared mid)
      (OuterCanonicalSetup.prepared_temporary mid hmReady) hpreparedCanonical hsource
  have hbits : OuterCanonicalSetup.fieldBits mid = OuterCanonicalBudget.fields edge states ell := by
    rw [OuterCanonicalSetup.fieldBits, hmidFields.targets, hmidFields.family,
      hmidFields.selection, hs, hf, hmidFields.limit]
    exact OuterCanonicalBudget.fields_eq_lengths edge states ell initial (parameterWord ell)
      hlen (parameterWord_length ell)
  have hspace : stackBits (OuterPreparedCoreCall.project
      (OuterCanonicalSetup.prepared mid)).stacks ≤
        64 * (OuterCanonicalBudget.fields edge states ell + 1) := by
    change stackBits (OuterCanonicalSetup.core (OuterCanonicalSetup.prepared mid)).stacks ≤ _
    simpa only [hbits] using OuterCanonicalSetup.core_stackBits_le mid hmid.core
  have hconstructorBound : nc ≤ 1000 * (m + 1) := by
    have hc : nc ≤ 300 * (m + 1) := by
      simpa only [OuterCanonicalBounds.sourceBound, hfields.selection, hlen] using hnc
    omega
  have hsetupBound : OuterCanonicalSetup.cost mid ≤
      7 * OuterCanonicalBudget.fields edge states ell + 37 := by
    simp only [OuterCanonicalSetup.cost, hbits, le_refl]
  have hcaptureBound : nr ≤
      10 * CanonicalFamilyPreparedCorrectness.sourceBudget m states.length N ell +
        9 * (64 * (OuterCanonicalBudget.fields edge states ell + 1)) + 229 := by
    omega
  refine ⟨nc + (OuterCanonicalSetup.cost mid + nr), b,
    hconstruct.seq (hsetup.seq hrun),
    OuterCanonicalBudget.sum_le edge states ell nc (OuterCanonicalSetup.cost mid) nr
      hconstructorBound hsetupBound hcaptureBound, ?_⟩
  constructor
  · exact hbCore
  · exact hbTemporary
  · exact hbOutput.trans houtput
  · exact (hbStacks Port.sentinel (by decide) (by decide)).trans
      ((OuterCanonicalSetup.prepared_outside mid Port.sentinel (by decide)).trans hs)
  · exact (hbStacks Port.finiteBudget (by decide) (by decide)).trans
      ((OuterCanonicalSetup.prepared_outside mid Port.finiteBudget (by decide)).trans hf)
  · intro j hj hcanon hsent hfinite
    exact (hbStacks j hj hcanon).trans
      ((OuterCanonicalSetup.prepared_outside mid j hj).trans (hmid.stacks j hj hsent hfinite))
  · intro j hj hv hp
    exact (hbRegs j hj hv hp).trans
      ((OuterCanonicalSetup.prepared_register_frame mid j hv hp).trans
        (hmid.registers j hj hv hp))

/-- Compiling the outer stage adds its final halt instruction, which is
charged explicitly in this source-program execution bound. -/
theorem program_runs (edge : Fin m → Finset (Fin N))
    (states : List (Finset (Fin N))) (initial : Word) (ell : ℕ)
    (hlen : initial.length = m)
    (hclosed : ∀ e, ∀ s ∈ states, s \ edge e ∈ states)
    (a : Data) (ha : Ready a) (hfields : Fields edge states initial ell a) :
    ∃ b, Result edge states initial ell a b ∧
      RunsIn program (sourceBudget m states.length N ell + 1)
        (a.withPC (some program.entry)) (b.withPC none) := by
  obtain ⟨n, b, he, hn, hr⟩ := command_eval edge states initial ell hlen hclosed a ha hfields
  exact ⟨b, hr, n + 1, by omega, compiled_halt_trace he Port.input Port.canonical⟩

/-- The actual primitive run includes preparation of both bounds, all core
inputs, complete family execution, capture and erasure of the entire core. -/
theorem primitive_runs (edge : Fin m → Finset (Fin N))
    (states : List (Finset (Fin N))) (initial : Word) (ell : ℕ)
    (hlen : initial.length = m)
    (hclosed : ∀ e, ∀ s ∈ states, s \ edge e ∈ states)
    (a : Data) (ha : Ready a) (hfields : Fields edge states initial ell a) :
    ∃ b, Result edge states initial ell a b ∧
      Computation.RunsIn (primitive program).step
        (primitiveOverhead program * (sourceBudget m states.length N ell + 1))
        (primitiveCfg program (a.withPC (some program.entry)))
        (primitiveCfg program (b.withPC none)) := by
  obtain ⟨b, hb, hr⟩ := program_runs edge states initial ell hlen hclosed a ha hfields
  exact ⟨b, hb, primitive_execution program hr⟩

/-- The final halt is absorbed into a fixed primitive coefficient, leaving
one uniform seventh-degree bound for the complete physical stage. -/
theorem primitive_runs_polynomial (edge : Fin m → Finset (Fin N))
    (states : List (Finset (Fin N))) (initial : Word) (ell : ℕ)
    (hlen : initial.length = m)
    (hclosed : ∀ e, ∀ s ∈ states, s \ edge e ∈ states)
    (a : Data) (ha : Ready a) (hfields : Fields edge states initial ell a) :
    ∃ b, Result edge states initial ell a b ∧
      Computation.RunsIn (primitive program).step
        (primitiveCoefficient *
          (m + states.length + N + (2 * m + 2) + (ell + 1) + 2) ^ 7)
        (primitiveCfg program (a.withPC (some program.entry)))
        (primitiveCfg program (b.withPC none)) := by
  obtain ⟨b, hb, hr⟩ := primitive_runs edge states initial ell hlen hclosed a ha hfields
  refine ⟨b, hb, hr.mono ?_⟩
  let Z := CanonicalFamilyPreparedCorrectness.sizeBound m states.length N ell
  have hZ : 0 < Z := by dsimp [Z, CanonicalFamilyPreparedCorrectness.sizeBound]; omega
  have hpow : 0 < Z ^ 7 := by positivity
  have hbound : sourceBudget m states.length N ell + 1 ≤
      1000000000000000001 * Z ^ 7 := by
    change 1000000000000000000 * Z ^ 7 + 1 ≤ _
    omega
  have hscaled := Nat.mul_le_mul_left (primitiveOverhead program) hbound
  exact hscaled.trans_eq (Nat.mul_assoc (primitiveOverhead program)
    1000000000000000001 (Z ^ 7)).symm

/-- The same executed output is precisely the complete canonical small
family. Its records are duplicate-free, have width `m`, and decode in the
same permanent candidate indices as the input membership mask. -/
theorem primitive_correct (edge : Fin m → Finset (Fin N))
    (states : List (Finset (Fin N))) (initial : Word) (k ell : ℕ)
    (hlen : initial.length = m)
    (hclosed : ∀ e, ∀ s ∈ states, s \ edge e ∈ states)
    (hnodup : states.Nodup) (hwidth : ∀ e, (edge e).card ≤ k)
    (hstates : ∀ target : Finset (Fin N), target.card ≤ k * ell → target ∈ states)
    (a : Data) (ha : Ready a) (hfields : Fields edge states initial ell a) :
    ∃ b, Result edge states initial ell a b ∧
      (CanonicalFamilyPreparedCorrectness.outputRows edge states initial ell).Nodup ∧
      (∀ row ∈ CanonicalFamilyPreparedCorrectness.outputRows edge states initial ell,
        row.length = m) ∧
      ((CanonicalFamilyPreparedCorrectness.outputRows edge states initial ell).map
        (fun row => FinMaskSelection.decode m row.reverse)).toFinset =
          (CanonicalCover.family (FinMaskSelection.decode m initial) edge CanonicalWeights.weight).filter
            (fun chosen => chosen.card ≤ ell) ∧
      Computation.RunsIn (primitive program).step
        (primitiveOverhead program * (sourceBudget m states.length N ell + 1))
        (primitiveCfg program (a.withPC (some program.entry)))
        (primitiveCfg program (b.withPC none)) := by
  obtain ⟨b, hb, hrun⟩ := primitive_runs edge states initial ell hlen hclosed a ha hfields
  refine ⟨b, hb, ?_, ?_, ?_, hrun⟩
  · exact CanonicalTargetCorrectness.program_rows_nodup edge states initial ell hlen hclosed hnodup
  · exact fun row hr => CanonicalTargetCorrectness.program_rows_width
      edge states initial ell hlen row hr
  · exact CanonicalTargetCorrectness.program_rows_complete edge states initial k ell
      hlen hclosed hwidth hstates

end Sudoku.OuterCanonicalStage
