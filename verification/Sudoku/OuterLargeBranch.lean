import Sudoku.OuterTargetGeneration
import Sudoku.OuterTargetMask
import Sudoku.OuterCanonicalStage
import Sudoku.OuterCanonicalRows
import Sudoku.OuterGreedyStage
import Sudoku.OuterLargeBranchBudget
import Sudoku.ParameterPreparationProgram
import Sudoku.GreedyAllFingerprintsExecution

/-!
# The fixed large-instance preprocessing branch

The target generator, canonical-family machine and greedy container machine
are executed in sequence in the same reusable core. Their actual output
streams supply the next stage. The preserved parameter bank is the output
of the executing parameter machine, and its measured bit storage enters the
uniform runtime bound.
-/

namespace Sudoku.OuterLargeBranch

open OAI.Algorithms.SubexponentialSAT
open BitProgram StructuredCalls OuterPreprocessingPorts
open ComputableContainerSchedule

variable {m N : ℕ}

abbrev command : Code := .seq OuterTargetGeneration.command
  (.seq OuterCanonicalStage.command OuterGreedyStage.command)
abbrev program := compiled command Port.input Port.output
abbrev sourceBudget := OuterLargeBranchBudget.sourceBudget

def ground (initial : Word) : Finset (Fin m) := FinMaskSelection.decode m initial

def canonicalFamily (edge : Fin m → Finset (Fin N)) (initial : Word) :
    Finset (Finset (Fin m)) :=
  CanonicalCover.family (ground initial) edge CanonicalWeights.weight

def smallFamily (edge : Fin m → Finset (Fin N)) (initial : Word) :
    Finset (Finset (Fin m)) :=
  GreedyContainers.small (canonicalFamily edge initial) (fingerprintLimit N)

def containerFamily (edge : Fin m → Finset (Fin N)) (initial : Word) :
    Finset (Finset (Fin m)) :=
  GreedyContainers.containers (ground initial) (smallFamily edge initial)
    (fingerprintLimit N) (degree N)

structure Ready (edge : Fin m → Finset (Fin N)) (initial : Word)
    (params : ParameterPreparationProgram.Data) (W : ℕ) (a : Data) : Prop where
  core : CoreEmpty a
  temporary : a.stacks Port.temporary = []
  output : a.stacks Port.output = []
  targets : a.stacks Port.targets = []
  canonical : a.stacks Port.canonical = []
  sentinel : a.stacks Port.sentinel = []
  finiteBudget : a.stacks Port.finiteBudget = []
  family : a.stacks Port.globalWeighted = Subexp.SelectorProgram.rawRecords
    (SmallCoverDPFamilySemantics.records edge CanonicalWeightBits.word (List.finRange m))
  retained : a.stacks Port.retained = initial
  length : initial.length = m
  width : ∀ e, (edge e).card ≤ 4
  parameters : ParameterPreparationProgram.Result N params
  bank : ∀ i, a.stacks (parameterStacks i) = params.stacks i
  storage : stackBits params.stacks ≤ W

/-- Only the produced container stream and the four retained stage outputs
may change above the reusable core. In particular the raw masks, membership
word, and every schedule parameter remain available to later stages. -/
structure Result (edge : Fin m → Finset (Fin N)) (initial : Word) (a b : Data) : Prop where
  core : CoreEmpty b
  temporary : b.stacks Port.temporary = []
  «stacks» : ∀ j : Fin 160, 64 ≤ j.val → j ≠ Port.output → j ≠ Port.targets →
    j ≠ Port.canonical → j ≠ Port.sentinel → j ≠ Port.finiteBudget → b.stacks j = a.stacks j
  records : ∃ words : List Word,
    b.stacks Port.output = ProgramEncoding.encodeRecords words ∧
    words.length ≤ SubsetTargetProgram.targetCount N (4 * fingerprintLimit N) ∧
    (∀ word ∈ words, word.length = m) ∧
    (words.map (fun word => FinMaskSelection.decode m word.reverse)).toFinset =
      containerFamily edge initial

theorem parameter_word_bound (edge : Fin m → Finset (Fin N)) (initial : Word)
    (params : ParameterPreparationProgram.Data) (W : ℕ) (a : Data)
    (ha : Ready edge initial params W a) (i : Fin 25) :
    (params.stacks i).length ≤ W := by
  exact (Finset.single_le_sum (fun j _ => Nat.zero_le ((params.stacks j).length))
    (Finset.mem_univ i)).trans ha.storage

theorem command_eval (edge : Fin m → Finset (Fin N)) (initial : Word)
    (params : ParameterPreparationProgram.Data) (W : ℕ) (a : Data)
    (ha : Ready edge initial params W a) :
    ∃ time b, Eval command time a b ∧ time + 1 ≤ sourceBudget m N W ∧
      Result edge initial a b := by
  obtain ⟨hN, hscale, hEll, hDegree, hFour, h22, h23, h24, hwork⟩ := ha.parameters
  have hdepth : a.stacks Port.universeUnary = List.replicate N true := by
    exact (ha.bank 22).trans h22
  have hquota : a.stacks Port.targetBudget = false :: List.replicate (4 * fingerprintLimit N) true := by
    exact (ha.bank 24).trans h24
  have hellWord : a.stacks Port.ellBudget = false :: List.replicate (fingerprintLimit N) true := by
    exact (ha.bank 23).trans h23
  have hellW : fingerprintLimit N ≤ W := by
    have hw := parameter_word_bound edge initial params W a ha 23
    rw [h23] at hw
    simp only [List.length_cons, List.length_replicate] at hw
    omega
  obtain ⟨states, nt, afterTargets, hnodup, hstates, hcount, heTarget, htTarget, hcoreTarget,
    hsTarget, _⟩ := OuterTargetGeneration.command_eval N (fingerprintLimit N) a ha.core
      ha.temporary ha.targets hdepth hquota
  have htargetFrame (j : Fin 160) (hj : j ≠ Port.targets) :
      afterTargets.stacks j = a.stacks j := by
    simp only [hsTarget, Function.update_of_ne hj]
  have hclosed : ∀ e, ∀ s ∈ states, s \ edge e ∈ states := by
    intro e s hs
    apply (OuterTargetGeneration.mem_generated_iff N (fingerprintLimit N) states hstates _).mpr
    exact (Finset.card_le_card Finset.sdiff_subset).trans
      ((OuterTargetGeneration.mem_generated_iff N (fingerprintLimit N) states hstates s).mp hs)
  have hcomplete : ∀ s : Finset (Fin N), s.card ≤ 4 * fingerprintLimit N → s ∈ states := by
    intro s hs
    exact (OuterTargetGeneration.mem_generated_iff N (fingerprintLimit N) states hstates s).mpr hs
  have hcanonicalReady : OuterCanonicalStage.Ready afterTargets :=
    ⟨hcoreTarget, (htargetFrame _ (by decide)).trans ha.temporary,
      (htargetFrame _ (by decide)).trans ha.canonical,
      (htargetFrame _ (by decide)).trans ha.sentinel,
      (htargetFrame _ (by decide)).trans ha.finiteBudget⟩
  have hcanonicalFields : OuterCanonicalStage.Fields edge states initial (fingerprintLimit N)
      afterTargets := by
    constructor
    · rw [hsTarget, Function.update_self, OuterTargetMask.encoded_eq_masks]
    · exact (htargetFrame _ (by decide)).trans ha.family
    · exact (htargetFrame _ (by decide)).trans ha.retained
    · exact (htargetFrame _ (by decide)).trans hellWord
  obtain ⟨nc, afterCanonical, heCanonical, htCanonical, hc⟩ :=
    OuterCanonicalStage.command_eval edge states initial (fingerprintLimit N) ha.length hclosed
      afterTargets hcanonicalReady hcanonicalFields
  have hcanonicalFrame (j : Fin 160) (hj : 64 ≤ j.val) (ht : j ≠ Port.targets)
      (hcan : j ≠ Port.canonical) (hs : j ≠ Port.sentinel) (hf : j ≠ Port.finiteBudget) :
      afterCanonical.stacks j = a.stacks j :=
    (hc.stacks j hj hcan hs hf).trans (htargetFrame j ht)
  have hbank (i : Fin 25) : afterCanonical.stacks (parameterStacks i) = params.stacks i := by
    have hlow : 64 ≤ (parameterStacks i).val := by change 64 ≤ 64 + i.val; omega
    have hhigh : (parameterStacks i).val < 89 := by change 64 + i.val < 89; omega
    have ht : parameterStacks i ≠ Port.targets := by intro he; rw [he] at hhigh; norm_num at hhigh
    have hcan : parameterStacks i ≠ Port.canonical := by intro he; rw [he] at hhigh; norm_num at hhigh
    have hs : parameterStacks i ≠ Port.sentinel := by intro he; rw [he] at hhigh; norm_num at hhigh
    have hf : parameterStacks i ≠ Port.finiteBudget := by intro he; rw [he] at hhigh; norm_num at hhigh
    exact (hcanonicalFrame _ hlow ht hcan hs hf).trans (ha.bank i)
  let quota := CanonicalFamilyPreparedCorrectness.limit (fingerprintLimit N)
  have hquotaLen : quota.length = fingerprintLimit N + 1 := by
    simp [quota, CanonicalFamilyPreparedCorrectness.limit]
  let rows := OuterCanonicalRows.rows edge states initial quota
  have hrowsNodup : rows.Nodup :=
    OuterCanonicalRows.rows_nodup edge states initial quota (fingerprintLimit N)
      ha.length hquotaLen hclosed hnodup
  have hrowsSmall : ∀ row ∈ rows, row.card ≤ fingerprintLimit N :=
    OuterCanonicalRows.rows_card_le edge states initial quota (fingerprintLimit N)
      ha.length hquotaLen hclosed
  have hrowsLength : rows.length ≤ SubsetTargetProgram.targetCount N (4 * fingerprintLimit N) :=
    (OuterCanonicalRows.rows_length_le edge states initial quota).trans_eq hcount
  have hrowsSet : rows.toFinset = smallFamily edge initial :=
    OuterCanonicalRows.rows_toFinset_four edge states initial quota (fingerprintLimit N)
      ha.length hquotaLen hclosed ha.width hcomplete
  have hfamilyWire : afterCanonical.stacks Port.canonical = GreedyRoundProgram.familyWire rows := by
    exact hc.canonical.trans (OuterCanonicalRows.familyWire_rows edge states initial quota
      (fingerprintLimit N) ha.length hquotaLen).symm
  have hretained : afterCanonical.stacks Port.retained = initial :=
    (hcanonicalFrame _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans ha.retained
  have hgreedyReady : OuterGreedyStage.Ready (ground initial) rows (fingerprintLimit N) (degree N)
      afterCanonical := by
    constructor
    · exact hc.core
    · exact hc.temporary
    · exact (hcanonicalFrame _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans
        ha.output
    · exact hfamilyWire
    · exact hretained.trans (OuterCanonicalRows.mask_decode initial ha.length).symm
    · change BinaryArithmetic.toNat (afterCanonical.stacks (parameterStacks 6)) = _
      rw [hbank 6]
      exact hEll
    · change BinaryArithmetic.toNat (afterCanonical.stacks (parameterStacks 10)) = _
      rw [hbank 10]
      exact hDegree
    · exact (hbank 23).trans h23
  have hfamilyLength : (afterCanonical.stacks Port.canonical).length ≤
      (2 * m + 2) * SubsetTargetProgram.targetCount N (4 * fingerprintLimit N) + 1 := by
    rw [hfamilyWire]
    exact (OuterCanonicalRows.familyWire_length_le edge states initial quota (fingerprintLimit N)
      ha.length hquotaLen).trans_eq (by rw [hcount])
  have hparamLength (i : Fin 25) : (afterCanonical.stacks (parameterStacks i)).length ≤ W := by
    rw [hbank]
    exact parameter_word_bound edge initial params W a ha i
  have hsourceSum : OuterGreedySetup.sourceSum afterCanonical ≤
      5 * W + (1 + (2 * m + 2) * SubsetTargetProgram.targetCount N (4 * fingerprintLimit N)) + m := by
    have h0 := hparamLength 0
    have h6 := hparamLength 6
    have h10 := hparamLength 10
    have h12 := hparamLength 12
    have h23 := hparamLength 23
    change (afterCanonical.stacks 64).length ≤ W at h0
    change (afterCanonical.stacks 70).length ≤ W at h6
    change (afterCanonical.stacks 74).length ≤ W at h10
    change (afterCanonical.stacks 76).length ≤ W at h12
    change (afterCanonical.stacks 87).length ≤ W at h23
    change (afterCanonical.stacks 137).length ≤
      (2 * m + 2) * SubsetTargetProgram.targetCount N (4 * fingerprintLimit N) + 1
      at hfamilyLength
    unfold OuterGreedySetup.sourceSum
    rw [hretained, ha.length]
    omega
  obtain ⟨ng, final, heGreedy, htGreedy, hcoreFinal, hfinalStacks⟩ :=
    OuterGreedyStage.command_eval (ground initial) rows hrowsNodup (fingerprintLimit N) (degree N)
      hrowsSmall afterCanonical hgreedyReady
  have hgreedyBound := htGreedy.trans
    (OuterGreedyStage.bound_le (ground initial) rows (fingerprintLimit N) (degree N)
      afterCanonical hgreedyReady)
  have hcanonicalBound : nc ≤ OuterCanonicalStage.sourceBudget m
      (SubsetTargetProgram.targetCount N (4 * fingerprintLimit N)) N (fingerprintLimit N) := by
    simpa only [hcount] using htCanonical
  have htime : nt + (nc + ng) + 1 ≤ sourceBudget m N W :=
    OuterLargeBranchBudget.sum_le m N W rows.length (OuterGreedySetup.sourceSum afterCanonical)
      nt nc ng hellW hrowsLength hsourceSum
      (by change nt ≤ OuterTargetGeneration.bound N (fingerprintLimit N); omega)
      hcanonicalBound hgreedyBound
  refine ⟨nt + (nc + ng), final, heTarget.seq (heCanonical.seq heGreedy), htime, ?_⟩
  constructor
  · exact hcoreFinal
  · simpa only [hfinalStacks, Function.update_of_ne (by decide : Port.temporary ≠ Port.output)]
      using hc.temporary
  · intro j hj ho ht hcan hs hf
    rw [hfinalStacks, Function.update_of_ne ho]
    exact hcanonicalFrame j hj ht hcan hs hf
  · let output := GreedyAllFingerprintsExecution.outputRecords (ground initial) rows
      (fingerprintLimit N) (degree N)
    refine ⟨output, ?_, ?_, ?_, ?_⟩
    · simp only [hfinalStacks, Function.update_self]
      rfl
    · exact (GreedyAllFingerprintsExecution.outputRecords_length_le (ground initial) rows
        (fingerprintLimit N) (degree N)).trans hrowsLength
    · intro word hword
      obtain ⟨s, _, rfl⟩ := List.mem_map.mp hword
      exact GreedyColumnSemantics.incidenceRow_length s
    · have h := GreedyAllFingerprintsExecution.outputRecords_toFinset (ground initial) rows
        (fingerprintLimit N) (degree N)
      rw [hrowsSet] at h
      have hdecode : (GreedyAllFingerprintsCorrectness.decode (m := m)) =
          (fun word => FinMaskSelection.decode m word.reverse) := by
        funext word
        exact OuterCanonicalRows.decode_greedy_eq word
      rw [hdecode] at h
      simpa only [output, containerFamily] using h

theorem program_runs (edge : Fin m → Finset (Fin N)) (initial : Word)
    (params : ParameterPreparationProgram.Data) (W : ℕ) (a : Data)
    (ha : Ready edge initial params W a) :
    ∃ b, Result edge initial a b ∧
      RunsIn program (sourceBudget m N W) (a.withPC (some program.entry)) (b.withPC none) := by
  obtain ⟨t, b, he, ht, hr⟩ := command_eval edge initial params W a ha
  exact ⟨b, hr, t + 1, ht, compiled_halt_trace he Port.input Port.output⟩

/-- Identifying the materialized-family result with the full mathematical
family uses only the finite entropy inequality, never a machine oracle. -/
theorem containerFamily_eq_full (edge : Fin m → Finset (Fin N)) (initial : Word)
    (hell : 0 < fingerprintLimit N) (hd : 0 < degree N)
    (hsmall : (smallFamily edge initial).card < degree N ^ fingerprintLimit N) :
    containerFamily edge initial = GreedyContainers.containers (ground initial)
      (canonicalFamily edge initial) (fingerprintLimit N) (degree N) := by
  apply GreedyContainers.containers_small_family
  · exact hell
  · exact hd
  · intro chosen hchosen small hsubset
    exact CanonicalCover.family_downwardClosed _ _ _ hchosen hsubset
  · exact hsmall

end Sudoku.OuterLargeBranch
