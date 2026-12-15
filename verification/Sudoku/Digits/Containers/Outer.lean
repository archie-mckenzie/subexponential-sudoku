import Sudoku.Digits.Containers.OuterSpec
import Sudoku.Digits.Bounds.LeafRateDigitCore
import Sudoku.OuterPreprocessingProgram

/-! The raw framed query is parsed, parameterized, sparsified and written onto
the output stack in one source trace. The contract on the prelude allows
different fixed parameter programs to use the same two physical branches. -/
namespace Sudoku.Frontier.RawOuter

open OAI.Algorithms.SubexponentialSAT BitProgram StructuredCalls
open OuterPreprocessingPorts
open OuterPreprocessingProgram (input weighted)

attribute [local simp] Port.input Port.parseScratch Port.size Port.globalMasks
  Port.globalWeighted Port.retained Port.output Port.temporary Port.targets
  Port.canonical Port.sentinel Port.finiteBudget Port.universeUnary

abbrev command (pre : Code) : Code := .seq pre
  (.ite Reg.large OuterLargeBranch.command OuterFallbackProgram.command)

abbrev program (pre : Code) := compiled (command pre) Port.input Port.output

variable {m N : ℕ}

def containers (ell d : ℕ) (edge : Fin m → Finset (Fin N)) (retained : Word) :=
  if 4 * ell ≤ N then LeafRateDigitCore.containerFamily ell d edge retained
  else {FinMaskSelection.decode m retained}

structure Result (ell d : ℕ) (edge : Fin m → Finset (Fin N)) (masks retained : Word)
    (final : Data) : Prop where
  core : CoreEmpty final
  globalMasks : final.stacks Port.globalMasks = masks
  retainedStack : final.stacks Port.retained = retained
  universeUnary : final.stacks Port.universeUnary = List.replicate N true
  batchOutput : final.stacks (140 : Fin 160) = []
  records : ∃ words : List Word,
    final.stacks Port.output = ProgramEncoding.encodeRecords words ∧
    words.length ≤ (if 4 * ell ≤ N then SubsetTargetProgram.targetCount N (4 * ell) else 1) ∧
    (∀ word ∈ words, word.length = m) ∧
    (words.map (fun word => FinMaskSelection.decode m word.reverse)).toFinset =
      containers ell d edge retained

def sourceBudget (ell d prepTime storage m N L LM LW : ℕ) : ℕ :=
  9 * (L + LM + LW) + 6 * m + 30 + prepTime +
    LeafRateDigitCore.budget m N ell d storage + 12 * m + 16

theorem initialData_eq (pre : Code) (bits : Word) :
    (OuterPreprocessingParser.initialData bits).withPC (some (program pre).entry) =
      BitProgram.initial (program pre) bits := by
  apply congrArg (fun store => BitProgram.Cfg.mk (some (program pre).entry) (fun _ => false) store)
  funext j
  simp only [OuterPreprocessingParser.initialData, Function.update_apply,
    show (program pre).inputStack = Port.input from rfl]

theorem command_correct {ell degree : ℕ → ℕ} {prepTime storage : ℕ → ℕ → ℕ} {pre : Code}
    (spec : PreludeSpec ell degree prepTime storage pre) (edge : Fin m → Finset (Fin N))
    (size masks retained : Word) (hsize : BinaryArithmetic.toNat size = N)
    (hlen : retained.length = m) (hwidth : ∀ i, (edge i).card ≤ 4) :
    ∃ t final,
      Eval (command pre) t
        (OuterPreprocessingParser.initialData (input size masks (weighted edge) retained)) final ∧
      t + 1 ≤ sourceBudget (ell N) (degree N) (prepTime N size.length)
        (storage N size.length) m N size.length masks.length (weighted edge).length ∧
      Result (ell N) (degree N) edge masks retained final := by
  obtain ⟨n, a, hp, hn, hr⟩ := spec size masks (weighted edge) retained
  have hpre : n ≤ 9 * (size.length + masks.length + (weighted edge).length) +
      6 * m + 30 + prepTime N size.length := by
    simpa only [OuterPreprocessingParser.cost, OuterPreprocessingParser.fieldLength, hsize, hlen]
      using hn
  have hglobal : a.stacks Port.globalMasks = masks := by
    rw [hr.highStacks Port.globalMasks (by decide)]
    simp [OuterPreprocessingParser.prepared]
  have hretained : a.stacks Port.retained = retained := by
    rw [hr.highStacks Port.retained (by decide)]
    simp [OuterPreprocessingParser.prepared]
  have hU : a.stacks Port.universeUnary = List.replicate N true := by
    simpa only [hsize] using hr.depth
  have h140 : a.stacks (140 : Fin 160) = [] := by
    rw [hr.highStacks 140 (by decide)]
    simp [OuterPreprocessingParser.prepared]
  have htmp : a.stacks Port.temporary = [] := by
    rw [hr.highStacks Port.temporary (by decide)]
    simp [OuterPreprocessingParser.prepared]
  have hout : a.stacks Port.output = [] := by
    rw [hr.highStacks Port.output (by decide)]
    simp [OuterPreprocessingParser.prepared]
  by_cases hlarge : 4 * ell N ≤ N
  · have ha : LeafRateDigitCore.Ready edge retained (ell N) (degree N)
        (storage N size.length) a := by
      refine ⟨hr.core, htmp, hout, ?_, ?_, ?_, ?_, ?_, hretained, hlen, hwidth,
        hU, ?_, ?_, ?_, ?_, ?_⟩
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
      · simpa only [hsize] using hr.quota
      · simpa only [hsize] using hr.unaryEll
      · simpa only [hsize] using hr.binaryEll
      · simpa only [hsize] using hr.binaryDegree
      · simpa only [hsize] using hr.storage
    obtain ⟨t, final, he, ht, hf⟩ := LeafRateDigitCore.command_eval _ _ _ _ _ _ ha
    have hflag : a.regs Reg.large = true := by rw [hr.large, hsize, decide_eq_true hlarge]
    refine ⟨n + (t + 1), final, hp.seq (Eval.ite_true hflag he), ?_, ?_⟩
    · unfold sourceBudget
      omega
    · refine ⟨hf.core, ?_, ?_, ?_, ?_, ?_⟩
      · exact (hf.stacks _ (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide)).trans hglobal
      · exact (hf.stacks _ (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide)).trans hretained
      · exact (hf.stacks _ (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide)).trans hU
      · exact (hf.stacks _ (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide)).trans h140
      · simpa only [containers, ite_eq_left hlarge] using hf.records
  · have hscratch : a.stacks Port.parseScratch = [] := by
      rw [hr.highStacks Port.parseScratch (by decide)]
      simp [OuterPreprocessingParser.prepared]
    have hflag : a.regs Reg.large = false := by rw [hr.large, hsize, decide_eq_false hlarge]
    have he := OuterFallbackProgram.command_eval a htmp hscratch hout
    have hs := OuterFallbackProgram.final_stacks a hscratch hout
    refine ⟨_, OuterFallbackProgram.final a, hp.seq (Eval.ite_false hflag he), ?_, ?_⟩
    · rw [hretained, hlen]
      unfold sourceBudget
      omega
    · refine ⟨OuterFallbackProgram.final_core_empty a hr.core hscratch hout, ?_, ?_, ?_, ?_, ?_⟩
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

theorem source_correct {ell degree : ℕ → ℕ} {prepTime storage : ℕ → ℕ → ℕ} {pre : Code}
    (spec : PreludeSpec ell degree prepTime storage pre) (edge : Fin m → Finset (Fin N))
    (size masks retained : Word) (hsize : BinaryArithmetic.toNat size = N)
    (hlen : retained.length = m) (hwidth : ∀ i, (edge i).card ≤ 4) :
    ∃ final : Data, Result (ell N) (degree N) edge masks retained final ∧
      RunsIn (program pre) (sourceBudget (ell N) (degree N) (prepTime N size.length)
        (storage N size.length) m N size.length masks.length (weighted edge).length)
        (BitProgram.initial (program pre) (input size masks (weighted edge) retained))
        (final.withPC none) := by
  obtain ⟨t, final, he, ht, hf⟩ := command_correct spec edge size masks retained hsize hlen hwidth
  refine ⟨final, hf, t + 1, ht, ?_⟩
  simpa only [initialData_eq] using compiled_halt_trace he Port.input Port.output

end Sudoku.Frontier.RawOuter
