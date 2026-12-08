import Sudoku.OuterPreprocessingPrelude
import Sudoku.OuterTargetGeneration
import Sudoku.OuterCanonicalStage
import Sudoku.OuterGreedyStage
import Sudoku.OuterFallbackProgram
import Sudoku.OuterLargeBranch

/-!
# The fixed raw-input container preprocessing program

The ordinary input contains three framed immutable fields and one raw
retained-candidate mask. The program computes its own schedule and size
guard. Its large-size branch generates the target basis, constructs the
canonical family, and executes the all-fingerprint greedy pass. The other
branch emits the original retained mask as a single container.
-/
namespace Sudoku.OuterPreprocessingProgram

open OAI.Algorithms.SubexponentialSAT BitProgram StructuredCalls
open OuterPreprocessingPorts

attribute [local simp] Port.input Port.parseScratch Port.size Port.globalMasks
  Port.globalWeighted Port.retained Port.output Port.temporary Port.targets
  Port.canonical Port.sentinel Port.finiteBudget Port.universeUnary

abbrev input := OuterPreprocessingParser.input

abbrev large : Code := .seq OuterTargetGeneration.command
  (.seq OuterCanonicalStage.command OuterGreedyStage.command)

/-- One finite control graph, independent of the universe and candidate counts. -/
abbrev command : Code := .seq OuterPreprocessingPrelude.command
  (.ite Reg.large large OuterFallbackProgram.command)

abbrev program := compiled command Port.input Port.output

variable {m N : ℕ}

def weighted (edge : Fin m → Finset (Fin N)) : Word :=
  Subexp.SelectorProgram.rawRecords
    (SmallCoverDPFamilySemantics.records edge CanonicalWeightBits.word (List.finRange m))

def containers (edge : Fin m → Finset (Fin N)) (retained : Word) :
    Finset (Finset (Fin m)) :=
  if 4 * ComputableContainerSchedule.fingerprintLimit N ≤ N then
    OuterLargeBranch.containerFamily edge retained
  else {FinMaskSelection.decode m retained}

/-- A numerical bound uniform over every membership word of the same length. -/
def sourceBudget (m N L LM LW : ℕ) : ℕ :=
  9 * (L + LM + LW) + 6 * m + 30 + OuterParameterStage.bound N L +
    OuterLargeBranch.sourceBudget m N (L + ParameterPreparationProgram.timeBound N L) +
    12 * m + 16

structure Result (edge : Fin m → Finset (Fin N)) (masks retainedWord : Word) (final : Data) : Prop where
  core : CoreEmpty final
  globalMasks : final.stacks Port.globalMasks = masks
  retained : final.stacks Port.retained = retainedWord
  universeUnary : final.stacks Port.universeUnary = List.replicate N true
  batchOutput : final.stacks (140 : Fin 160) = []
  records : ∃ words : List Word,
    final.stacks Port.output = ProgramEncoding.encodeRecords words ∧
    words.length ≤ (if 4 * ComputableContainerSchedule.fingerprintLimit N ≤ N then
      SubsetTargetProgram.targetCount N (4 * ComputableContainerSchedule.fingerprintLimit N)
      else 1) ∧
    (∀ word ∈ words, word.length = m) ∧
    (words.map (fun word => FinMaskSelection.decode m word.reverse)).toFinset =
      containers edge retainedWord

def fallbackBound (size masks weighted retained : Word) : ℕ :=
  OuterPreprocessingPrelude.bound size masks weighted retained + 12 * retained.length + 16

theorem initialData_eq (bits : Word) :
    (OuterPreprocessingParser.initialData bits).withPC (some program.entry) =
      BitProgram.initial program bits := by
  apply congrArg (fun store => BitProgram.Cfg.mk (some program.entry) (fun _ => false) store)
  funext j
  simp only [OuterPreprocessingParser.initialData, BitProgram.initial, Function.update_apply,
    show program.inputStack = Port.input from rfl]

/-- The finite-size branch starts from the ordinary raw input and performs
all parsing, parameter computation, branching and serialization itself. -/
theorem fallback_source (size masks weighted retained : Word)
    (hsmall : ¬ 4 * ComputableContainerSchedule.fingerprintLimit
      (BinaryArithmetic.toNat size) ≤ BinaryArithmetic.toNat size) :
    ∃ final : Data,
      CoreEmpty final ∧
      final.stacks Port.globalMasks = masks ∧
      final.stacks Port.retained = retained ∧
      final.stacks Port.universeUnary = List.replicate (BinaryArithmetic.toNat size) true ∧
      final.stacks Port.output = ProgramEncoding.encodeRecords [retained.reverse] ∧
      RunsIn program (fallbackBound size masks weighted retained)
        (BitProgram.initial program (input size masks weighted retained)) (final.withPC none) := by
  obtain ⟨n, a, d, hp, hn, hr⟩ :=
    OuterPreprocessingPrelude.command_initial size masks weighted retained
  have htmp : a.stacks Port.temporary = [] := by
    rw [hr.highStacks Port.temporary (by decide)]
    simp [OuterPreprocessingParser.prepared]
  have hscratch : a.stacks Port.parseScratch = [] := by
    rw [hr.highStacks Port.parseScratch (by decide)]
    simp [OuterPreprocessingParser.prepared]
  have hout : a.stacks Port.output = [] := by
    rw [hr.highStacks Port.output (by decide)]
    simp [OuterPreprocessingParser.prepared]
  have hmask : a.stacks Port.retained = retained := by
    rw [hr.highStacks Port.retained (by decide)]
    simp [OuterPreprocessingParser.prepared]
  have hglobal : a.stacks Port.globalMasks = masks := by
    rw [hr.highStacks Port.globalMasks (by decide)]
    simp [OuterPreprocessingParser.prepared]
  have hU : a.stacks Port.universeUnary = List.replicate (BinaryArithmetic.toNat size) true := by
    exact (hr.bank 22).trans hr.parameters.2.2.2.2.2.1
  have hflag : a.regs Reg.large = false := by
    rw [hr.large]
    exact decide_eq_false hsmall
  have hf := OuterFallbackProgram.command_eval a htmp hscratch hout
  have hs := OuterFallbackProgram.final_stacks a hscratch hout
  have he := hp.seq (Eval.ite_false (yes := large) hflag hf)
  have ht := compiled_halt_trace he Port.input Port.output
  change Trace program _
    ((OuterPreprocessingParser.initialData (input size masks weighted retained)).withPC
      (some program.entry)) _ at ht
  rw [initialData_eq] at ht
  refine ⟨OuterFallbackProgram.final a,
    OuterFallbackProgram.final_core_empty a hr.core hscratch hout,
    ?_, ?_, ?_, ?_, _, ?_, ht⟩
  · simpa [hs] using hglobal
  · simpa [hs] using hmask
  · simpa [hs] using hU
  · simp [hs, hmask]
  · unfold fallbackBound
    rw [hmask]
    omega

theorem fallback_primitive (size masks weighted retained : Word)
    (hsmall : ¬ 4 * ComputableContainerSchedule.fingerprintLimit
      (BinaryArithmetic.toNat size) ≤ BinaryArithmetic.toNat size) :
    ∃ final : Data,
      CoreEmpty final ∧
      final.stacks Port.globalMasks = masks ∧
      final.stacks Port.retained = retained ∧
      final.stacks Port.universeUnary = List.replicate (BinaryArithmetic.toNat size) true ∧
      final.stacks Port.output = ProgramEncoding.encodeRecords [retained.reverse] ∧
      Computation.RunsIn (primitive program).step
        (primitiveOverhead program * fallbackBound size masks weighted retained)
        ((primitive program).init (input size masks weighted retained))
        (primitiveCfg program (final.withPC none)) := by
  obtain ⟨final, hc, hm, hr, hU, hout, hrun⟩ :=
    fallback_source size masks weighted retained hsmall
  refine ⟨final, hc, hm, hr, hU, hout, ?_⟩
  simpa only [primitive_initial] using primitive_execution program hrun

/-- Complete execution from a single raw query word. The immutable candidate
table keeps every original index, and the bound is uniform over all retained
masks of length `m`. No preprocessing execution is supplied as a hypothesis. -/
theorem source_correct (edge : Fin m → Finset (Fin N))
    (size masks retained : Word)
    (hsize : BinaryArithmetic.toNat size = N) (hlen : retained.length = m)
    (hwidth : ∀ e, (edge e).card ≤ 4) :
    ∃ final : Data, Result edge masks retained final ∧
      RunsIn program (sourceBudget m N size.length masks.length (weighted edge).length)
        (BitProgram.initial program (input size masks (weighted edge) retained))
        (final.withPC none) := by
  obtain ⟨n, a, d, hp, hn, hr⟩ :=
    OuterPreprocessingPrelude.command_initial size masks (weighted edge) retained
  have hpre : n ≤ 9 * (size.length + masks.length + (weighted edge).length) +
      6 * m + 30 + OuterParameterStage.bound N size.length := by
    simpa only [OuterPreprocessingPrelude.bound, OuterPreprocessingParser.cost,
      OuterPreprocessingParser.fieldLength, hsize, hlen] using hn
  have hglobal : a.stacks Port.globalMasks = masks := by
    rw [hr.highStacks Port.globalMasks (by decide)]
    simp [OuterPreprocessingParser.prepared]
  have hretained : a.stacks Port.retained = retained := by
    rw [hr.highStacks Port.retained (by decide)]
    simp [OuterPreprocessingParser.prepared]
  have hU : a.stacks Port.universeUnary = List.replicate N true := by
    change a.stacks (parameterStacks 22) = List.replicate N true
    simpa only [hsize] using (hr.bank 22).trans hr.parameters.2.2.2.2.2.1
  have h140 : a.stacks (140 : Fin 160) = [] := by
    rw [hr.highStacks 140 (by decide)]
    simp [OuterPreprocessingParser.prepared]
  have htmp : a.stacks Port.temporary = [] := by
    rw [hr.highStacks Port.temporary (by decide)]
    simp [OuterPreprocessingParser.prepared]
  have hout : a.stacks Port.output = [] := by
    rw [hr.highStacks Port.output (by decide)]
    simp [OuterPreprocessingParser.prepared]
  by_cases hlarge : 4 * ComputableContainerSchedule.fingerprintLimit N ≤ N
  · let W := size.length + ParameterPreparationProgram.timeBound N size.length
    have ha : OuterLargeBranch.Ready edge retained d W a := by
      constructor
      · exact hr.core
      · exact htmp
      · exact hout
      · rw [hr.highStacks Port.targets (by decide)]
        simp [OuterPreprocessingParser.prepared]
      · rw [hr.highStacks Port.canonical (by decide)]
        simp [OuterPreprocessingParser.prepared]
      · rw [hr.highStacks Port.sentinel (by decide)]
        simp [OuterPreprocessingParser.prepared]
      · rw [hr.highStacks Port.finiteBudget (by decide)]
        simp [OuterPreprocessingParser.prepared]
      · rw [hr.highStacks Port.globalWeighted (by decide)]
        simp [OuterPreprocessingParser.prepared, weighted]
      · exact hretained
      · exact hlen
      · exact hwidth
      · simpa only [hsize] using hr.parameters
      · exact hr.bank
      · simpa only [hsize] using hr.storage
    obtain ⟨t, final, hq, ht, hf⟩ := OuterLargeBranch.command_eval edge retained d W a ha
    have hflag : a.regs Reg.large = true := by
      rw [hr.large, hsize]
      exact decide_eq_true hlarge
    have he : Eval command (n + (t + 1))
        (OuterPreprocessingParser.initialData (input size masks (weighted edge) retained)) final :=
      hp.seq (Eval.ite_true hflag hq)
    have htrace := compiled_halt_trace he Port.input Port.output
    change Trace program _
      ((OuterPreprocessingParser.initialData (input size masks (weighted edge) retained)).withPC
        (some program.entry)) _ at htrace
    rw [initialData_eq] at htrace
    refine ⟨final, ?_, n + (t + 1) + 1, ?_, htrace⟩
    · constructor
      · exact hf.core
      · exact (hf.stacks _ (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide)).trans hglobal
      · exact (hf.stacks _ (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide)).trans hretained
      · exact (hf.stacks _ (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide)).trans hU
      · exact (hf.stacks _ (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide)).trans h140
      · obtain ⟨words, hw, hl, hword, hdecode⟩ := hf.records
        exact ⟨words, hw, by simpa only [if_pos hlarge] using hl, hword,
          by simpa only [containers, if_pos hlarge] using hdecode⟩
    · unfold sourceBudget
      dsimp only [W] at ht
      omega
  · have hscratch : a.stacks Port.parseScratch = [] := by
      rw [hr.highStacks Port.parseScratch (by decide)]
      simp [OuterPreprocessingParser.prepared]
    have hflag : a.regs Reg.large = false := by
      rw [hr.large, hsize]
      exact decide_eq_false hlarge
    have heq := OuterFallbackProgram.command_eval a htmp hscratch hout
    have hs := OuterFallbackProgram.final_stacks a hscratch hout
    have he : Eval command (n + (12 * (a.stacks Port.retained).length + 14 + 1))
        (OuterPreprocessingParser.initialData (input size masks (weighted edge) retained))
        (OuterFallbackProgram.final a) := hp.seq (Eval.ite_false hflag heq)
    have htrace := compiled_halt_trace he Port.input Port.output
    change Trace program _
      ((OuterPreprocessingParser.initialData (input size masks (weighted edge) retained)).withPC
        (some program.entry)) _ at htrace
    rw [initialData_eq] at htrace
    refine ⟨OuterFallbackProgram.final a, ?_,
      n + (12 * (a.stacks Port.retained).length + 14 + 1) + 1, ?_, htrace⟩
    · constructor
      · exact OuterFallbackProgram.final_core_empty a hr.core hscratch hout
      · simpa [hs] using hglobal
      · simpa [hs] using hretained
      · simpa [hs] using hU
      · simpa [hs] using h140
      · refine ⟨[retained.reverse], ?_, ?_, ?_, ?_⟩
        · simp [hs, hretained]
        · simp [hlarge]
        · intro word hword
          simp only [List.mem_singleton] at hword
          subst word
          simpa only [List.length_reverse] using hlen
        · simp [containers, hlarge]
    · rw [hretained, hlen]
      unfold sourceBudget
      omega

/-- The same one fixed preprocessing machine executes on primitive Boolean
tapes, with a compiler multiplier independent of every query dimension. -/
theorem primitive_correct (edge : Fin m → Finset (Fin N))
    (size masks retained : Word)
    (hsize : BinaryArithmetic.toNat size = N) (hlen : retained.length = m)
    (hwidth : ∀ e, (edge e).card ≤ 4) :
    ∃ final : Data, Result edge masks retained final ∧
      Computation.RunsIn (primitive program).step
        (primitiveOverhead program *
          sourceBudget m N size.length masks.length (weighted edge).length)
        ((primitive program).init (input size masks (weighted edge) retained))
        (primitiveCfg program (final.withPC none)) := by
  obtain ⟨final, hf, hr⟩ := source_correct edge size masks retained hsize hlen hwidth
  refine ⟨final, hf, ?_⟩
  simpa only [primitive_initial] using primitive_execution program hr

end Sudoku.OuterPreprocessingProgram
