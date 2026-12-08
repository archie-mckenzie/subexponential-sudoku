import Sudoku.OuterLargeBranch

/-!
# Running the fixed container generator with arbitrary parameters

The target enumerator, canonical cover table and greedy scan already read
`ell` and `d` from tapes. This version of their composition theorem exposes
these tape values and their lengths at entry. It therefore applies to
alternative parameter schedules for `OuterLargeBranch.program`.
-/
namespace Sudoku.Frontier.LeafRateDigitCore

open OAI.Algorithms.SubexponentialSAT
open BitProgram StructuredCalls OuterPreprocessingPorts
open OuterLargeBranch (ground canonicalFamily command program)

private def B (N ell : ℕ) := SubsetTargetProgram.targetCount N (4 * ell)

private def base (m N ell d W : ℕ) :=
  m + N + W + B N ell + ell * d + 2

def budget (m N ell d W : ℕ) : ℕ := 10 ^ 160 *
  (m + N + W + SubsetTargetProgram.targetCount N (4 * ell) + ell * d + 2) ^ 48

private theorem sum_le (m N ell d W r L tTarget tCanonical tGreedy : ℕ)
    (hEll : ell ≤ W) (hr : r ≤ B N ell)
    (hL : L ≤ 5 * W + (1 + (2 * m + 2) * B N ell) + m)
    (hTarget : tTarget ≤ OuterTargetGeneration.bound N ell)
    (hCanonical : tCanonical ≤ OuterCanonicalStage.sourceBudget m (B N ell) N ell)
    (hGreedy : tGreedy ≤ 10 ^ 114 *
      (L + m + r + ell + ell * d + 2) ^ 24) :
    tTarget + (tCanonical + tGreedy) + 1 ≤ budget m N ell d W := by
  let Z := base m N ell d W
  have hZ : 0 < Z := by dsimp [Z, base]; omega
  have hZ1 : 1 ≤ Z := by omega
  have hM : m ≤ Z := by dsimp [Z, base]; omega
  have hM1 : m + 1 ≤ Z := by dsimp [Z, base]; omega
  have hB : B N ell ≤ Z := by dsimp [Z, base]; omega
  have h12 : Z ≤ Z ^ 2 := by
    simpa only [pow_one] using Nat.pow_le_pow_right hZ (by decide : 1 ≤ 2)
  have h248 : Z ^ 2 ≤ Z ^ 48 := Nat.pow_le_pow_right hZ (by decide : 2 ≤ 48)
  have h348 : Z ^ 3 ≤ Z ^ 48 := Nat.pow_le_pow_right hZ (by decide : 3 ≤ 48)
  have h748 : Z ^ 7 ≤ Z ^ 48 := Nat.pow_le_pow_right hZ (by decide : 7 ≤ 48)
  have hOne48 : 1 ≤ Z ^ 48 := (hZ1.trans h12).trans h248
  have hRecords : (2 * m + 2) * B N ell ≤ 2 * Z ^ 2 := by
    calc
      _ ≤ (2 * Z) * Z := Nat.mul_le_mul (by omega) hB
      _ = 2 * Z ^ 2 := by ring
  have hTail : 5 * W + m + 1 ≤ 6 * Z := by
    dsimp [Z, base]
    omega
  have hLength : L ≤ 8 * Z ^ 2 := by
    have ht := hTail.trans (Nat.mul_le_mul_left 6 h12)
    omega
  have hRest : m + r + ell + ell * d + 2 ≤ Z := by
    dsimp [Z, base]
    omega
  have hArgument : L + m + r + ell + ell * d + 2 ≤
      10 * Z ^ 2 := by
    have hh := hRest.trans h12
    omega
  have hGreedyBound : tGreedy ≤ 10 ^ 138 * Z ^ 48 := by
    calc
      _ ≤ 10 ^ 114 *
          (L + m + r + ell + ell * d + 2) ^ 24 := hGreedy
      _ ≤ 10 ^ 114 * (10 * Z ^ 2) ^ 24 :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hArgument 24)
      _ = 10 ^ 138 * Z ^ 48 := by ring
  have hTargetArgument : N + 4 * ell + B N ell + 2 ≤ 10 * Z := by
    dsimp [Z, base]
    omega
  have hTargetSmall : tTarget ≤ 10 ^ 10 * Z ^ 3 := by
    calc
      _ ≤ OuterTargetGeneration.bound N ell := hTarget
      _ ≤ 10000000 * (N + 4 * ell + B N ell + 2) ^ 3 :=
        OuterTargetGeneration.bound_le_polynomial N ell
      _ ≤ 10000000 * (10 * Z) ^ 3 :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hTargetArgument 3)
      _ = 10 ^ 10 * Z ^ 3 := by ring
  have hCanonicalArgument : CanonicalFamilyPreparedCorrectness.sizeBound m (B N ell) N ell ≤
      10 * Z := by
    dsimp [CanonicalFamilyPreparedCorrectness.sizeBound, Z, base]
    omega
  have hCanonicalSmall : tCanonical ≤ 10 ^ 25 * Z ^ 7 := by
    calc
      _ ≤ OuterCanonicalStage.sourceBudget m (B N ell) N ell := hCanonical
      _ ≤ 1000000000000000000 * (10 * Z) ^ 7 := by
        unfold OuterCanonicalStage.sourceBudget
        exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hCanonicalArgument 7)
      _ = 10 ^ 25 * Z ^ 7 := by ring
  have hTargetBound : tTarget ≤ 10 ^ 138 * Z ^ 48 := by
    exact hTargetSmall.trans (Nat.mul_le_mul
      (Nat.pow_le_pow_right (by decide : 0 < (10 : ℕ)) (by decide : 10 ≤ 138)) h348)
  have hCanonicalBound : tCanonical ≤ 10 ^ 138 * Z ^ 48 := by
    exact hCanonicalSmall.trans (Nat.mul_le_mul
      (Nat.pow_le_pow_right (by decide : 0 < (10 : ℕ)) (by decide : 25 ≤ 138)) h748)
  have hSum : tTarget + (tCanonical + tGreedy) + 1 ≤ (3 * 10 ^ 138 + 1) * Z ^ 48 := by
    omega
  have hCoefficient : 3 * (10 : ℕ) ^ 138 + 1 ≤ 10 ^ 160 := by norm_num
  change tTarget + (tCanonical + tGreedy) + 1 ≤ 10 ^ 160 * Z ^ 48
  exact hSum.trans (Nat.mul_le_mul_right _ hCoefficient)

variable {m N : ℕ}

def smallFamily (ell : ℕ) (edge : Fin m → Finset (Fin N)) (initial : Word) :
    Finset (Finset (Fin m)) :=
  GreedyContainers.small (canonicalFamily edge initial) ell

def containerFamily (ell d : ℕ) (edge : Fin m → Finset (Fin N)) (initial : Word) :
    Finset (Finset (Fin m)) :=
  GreedyContainers.containers (ground initial) (smallFamily ell edge initial)
    ell d

structure Ready (edge : Fin m → Finset (Fin N)) (initial : Word)
    (ell d W : ℕ) (a : Data) : Prop where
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
  depth : a.stacks Port.universeUnary = List.replicate N true
  quota : a.stacks Port.targetBudget = false :: List.replicate (4 * ell) true
  unaryEll : a.stacks Port.ellBudget = false :: List.replicate ell true
  binaryEll : BinaryArithmetic.toNat (a.stacks (parameterStacks 6)) = ell
  binaryDegree : BinaryArithmetic.toNat (a.stacks (parameterStacks 10)) = d
  storage : ∀ i : Fin 25, (a.stacks (parameterStacks i)).length ≤ W

/-- Only the produced container stream and the four retained stage outputs
may change above the reusable core. In particular the raw masks, membership
word, and every schedule parameter remain available to later stages. -/
structure Result (edge : Fin m → Finset (Fin N)) (initial : Word) (ell d : ℕ) (a b : Data) : Prop where
  core : CoreEmpty b
  temporary : b.stacks Port.temporary = []
  «stacks» : ∀ j : Fin 160, 64 ≤ j.val → j ≠ Port.output → j ≠ Port.targets →
    j ≠ Port.canonical → j ≠ Port.sentinel → j ≠ Port.finiteBudget → b.stacks j = a.stacks j
  records : ∃ words : List Word,
    b.stacks Port.output = ProgramEncoding.encodeRecords words ∧
    words.length ≤ SubsetTargetProgram.targetCount N (4 * ell) ∧
    (∀ word ∈ words, word.length = m) ∧
    (words.map (fun word => FinMaskSelection.decode m word.reverse)).toFinset =
      containerFamily ell d edge initial

theorem command_eval (edge : Fin m → Finset (Fin N)) (initial : Word)
    (ell d W : ℕ) (a : Data)
    (ha : Ready edge initial ell d W a) :
    ∃ time b, Eval command time a b ∧ time + 1 ≤ budget m N ell d W ∧
      Result edge initial ell d a b := by
  have hellW : ell ≤ W := by
    have hw := ha.storage 23
    change (a.stacks Port.ellBudget).length ≤ W at hw
    rw [ha.unaryEll] at hw
    simp only [List.length_cons, List.length_replicate] at hw
    omega
  obtain ⟨states, nt, afterTargets, hnodup, hstates, hcount, heTarget, htTarget, hcoreTarget,
    hsTarget, _⟩ := OuterTargetGeneration.command_eval N ell a ha.core
      ha.temporary ha.targets ha.depth ha.quota
  have htargetFrame (j : Fin 160) (hj : j ≠ Port.targets) :
      afterTargets.stacks j = a.stacks j := by
    simp only [hsTarget, Function.update_of_ne hj]
  have hclosed : ∀ e, ∀ s ∈ states, s \ edge e ∈ states := by
    intro e s hs
    apply (OuterTargetGeneration.mem_generated_iff N ell states hstates _).mpr
    exact (Finset.card_le_card Finset.sdiff_subset).trans
      ((OuterTargetGeneration.mem_generated_iff N ell states hstates s).mp hs)
  have hcomplete : ∀ s : Finset (Fin N), s.card ≤ 4 * ell → s ∈ states := by
    intro s hs
    exact (OuterTargetGeneration.mem_generated_iff N ell states hstates s).mpr hs
  have hcanonicalReady : OuterCanonicalStage.Ready afterTargets :=
    ⟨hcoreTarget, (htargetFrame _ (by decide)).trans ha.temporary,
      (htargetFrame _ (by decide)).trans ha.canonical,
      (htargetFrame _ (by decide)).trans ha.sentinel,
      (htargetFrame _ (by decide)).trans ha.finiteBudget⟩
  have hcanonicalFields : OuterCanonicalStage.Fields edge states initial ell
      afterTargets := by
    constructor
    · rw [hsTarget, Function.update_self, OuterTargetMask.encoded_eq_masks]
    · exact (htargetFrame _ (by decide)).trans ha.family
    · exact (htargetFrame _ (by decide)).trans ha.retained
    · exact (htargetFrame _ (by decide)).trans ha.unaryEll
  obtain ⟨nc, afterCanonical, heCanonical, htCanonical, hc⟩ :=
    OuterCanonicalStage.command_eval edge states initial ell ha.length hclosed
      afterTargets hcanonicalReady hcanonicalFields
  have hcanonicalFrame (j : Fin 160) (hj : 64 ≤ j.val) (ht : j ≠ Port.targets)
      (hcan : j ≠ Port.canonical) (hs : j ≠ Port.sentinel) (hf : j ≠ Port.finiteBudget) :
      afterCanonical.stacks j = a.stacks j :=
    (hc.stacks j hj hcan hs hf).trans (htargetFrame j ht)
  have hbank (i : Fin 25) : afterCanonical.stacks (parameterStacks i) = a.stacks (parameterStacks i) := by
    have hlow : 64 ≤ (parameterStacks i).val := by change 64 ≤ 64 + i.val; omega
    have hhigh : (parameterStacks i).val < 89 := by change 64 + i.val < 89; omega
    have ht : parameterStacks i ≠ Port.targets := by intro he; rw [he] at hhigh; norm_num at hhigh
    have hcan : parameterStacks i ≠ Port.canonical := by intro he; rw [he] at hhigh; norm_num at hhigh
    have hs : parameterStacks i ≠ Port.sentinel := by intro he; rw [he] at hhigh; norm_num at hhigh
    have hf : parameterStacks i ≠ Port.finiteBudget := by intro he; rw [he] at hhigh; norm_num at hhigh
    exact hcanonicalFrame _ hlow ht hcan hs hf
  let quota := CanonicalFamilyPreparedCorrectness.limit ell
  have hquotaLen : quota.length = ell + 1 := by
    simp [quota, CanonicalFamilyPreparedCorrectness.limit]
  let rows := OuterCanonicalRows.rows edge states initial quota
  have hrowsNodup : rows.Nodup :=
    OuterCanonicalRows.rows_nodup edge states initial quota ell
      ha.length hquotaLen hclosed hnodup
  have hrowsSmall : ∀ row ∈ rows, row.card ≤ ell :=
    OuterCanonicalRows.rows_card_le edge states initial quota ell
      ha.length hquotaLen hclosed
  have hrowsLength : rows.length ≤ SubsetTargetProgram.targetCount N (4 * ell) :=
    (OuterCanonicalRows.rows_length_le edge states initial quota).trans_eq hcount
  have hrowsSet : rows.toFinset = smallFamily ell edge initial :=
    OuterCanonicalRows.rows_toFinset_four edge states initial quota ell
      ha.length hquotaLen hclosed ha.width hcomplete
  have hfamilyWire : afterCanonical.stacks Port.canonical = GreedyRoundProgram.familyWire rows := by
    exact hc.canonical.trans (OuterCanonicalRows.familyWire_rows edge states initial quota
      ell ha.length hquotaLen).symm
  have hretained : afterCanonical.stacks Port.retained = initial :=
    (hcanonicalFrame _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans ha.retained
  have hgreedyReady : OuterGreedyStage.Ready (ground initial) rows ell d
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
      exact ha.binaryEll
    · change BinaryArithmetic.toNat (afterCanonical.stacks (parameterStacks 10)) = _
      rw [hbank 10]
      exact ha.binaryDegree
    · exact (hbank 23).trans ha.unaryEll
  have hfamilyLength : (afterCanonical.stacks Port.canonical).length ≤
      (2 * m + 2) * SubsetTargetProgram.targetCount N (4 * ell) + 1 := by
    rw [hfamilyWire]
    exact (OuterCanonicalRows.familyWire_length_le edge states initial quota ell
      ha.length hquotaLen).trans_eq (by rw [hcount])
  have hparamLength (i : Fin 25) : (afterCanonical.stacks (parameterStacks i)).length ≤ W := by
    rw [hbank]
    exact ha.storage i
  have hsourceSum : OuterGreedySetup.sourceSum afterCanonical ≤
      5 * W + (1 + (2 * m + 2) * SubsetTargetProgram.targetCount N (4 * ell)) + m := by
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
      (2 * m + 2) * SubsetTargetProgram.targetCount N (4 * ell) + 1
      at hfamilyLength
    unfold OuterGreedySetup.sourceSum
    rw [hretained, ha.length]
    omega
  obtain ⟨ng, final, heGreedy, htGreedy, hcoreFinal, hfinalStacks⟩ :=
    OuterGreedyStage.command_eval (ground initial) rows hrowsNodup ell d
      hrowsSmall afterCanonical hgreedyReady
  have hgreedyBound := htGreedy.trans
    (OuterGreedyStage.bound_le (ground initial) rows ell d
      afterCanonical hgreedyReady)
  have hcanonicalBound : nc ≤ OuterCanonicalStage.sourceBudget m
      (SubsetTargetProgram.targetCount N (4 * ell)) N ell := by
    simpa only [hcount] using htCanonical
  have htime : nt + (nc + ng) + 1 ≤ budget m N ell d W :=
    sum_le m N ell d W rows.length (OuterGreedySetup.sourceSum afterCanonical)
      nt nc ng hellW hrowsLength hsourceSum
      (by omega)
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
      ell d
    refine ⟨output, ?_, ?_, ?_, ?_⟩
    · simp only [hfinalStacks, Function.update_self]
      rfl
    · exact (GreedyAllFingerprintsExecution.outputRecords_length_le (ground initial) rows
        ell d).trans hrowsLength
    · intro word hword
      obtain ⟨s, _, rfl⟩ := List.mem_map.mp hword
      exact GreedyColumnSemantics.incidenceRow_length s
    · have h := GreedyAllFingerprintsExecution.outputRecords_toFinset (ground initial) rows
        ell d
      rw [hrowsSet] at h
      have hdecode : (GreedyAllFingerprintsCorrectness.decode (m := m)) =
          (fun word => FinMaskSelection.decode m word.reverse) := by
        funext word
        exact OuterCanonicalRows.decode_greedy_eq word
      rw [hdecode] at h
      simpa only [output, containerFamily] using h

theorem program_runs (edge : Fin m → Finset (Fin N)) (initial : Word)
    (ell d W : ℕ) (a : Data)
    (ha : Ready edge initial ell d W a) :
    ∃ b, Result edge initial ell d a b ∧
      RunsIn program (budget m N ell d W) (a.withPC (some program.entry)) (b.withPC none) := by
  obtain ⟨t, b, he, ht, hr⟩ := command_eval edge initial ell d W a ha
  exact ⟨b, hr, t + 1, ht, compiled_halt_trace he Port.input Port.output⟩

/-- Actual primitive transitions starting at the specified prepared registers and stacks. -/
theorem primitive_runs (edge : Fin m → Finset (Fin N)) (initial : Word)
    (ell d W : ℕ) (a : Data) (ha : Ready edge initial ell d W a) :
    ∃ b, Result edge initial ell d a b ∧
      Computation.RunsIn (BitProgram.primitive program).step
        (BitProgram.primitiveOverhead program * budget m N ell d W)
        (BitProgram.primitiveCfg program (a.withPC (some program.entry)))
        (BitProgram.primitiveCfg program (b.withPC none)) := by
  obtain ⟨b, hr, he⟩ := program_runs edge initial ell d W a ha
  exact ⟨b, hr, BitProgram.primitive_execution program he⟩

/-- Identifying the materialized-family result with the full mathematical
family uses only the finite entropy inequality, never a machine oracle. -/
theorem containerFamily_eq_full (ell d : ℕ) (edge : Fin m → Finset (Fin N)) (initial : Word)
    (hell : 0 < ell) (hd : 0 < d)
    (hsmall : (smallFamily ell edge initial).card < d ^ ell) :
    containerFamily ell d edge initial = GreedyContainers.containers (ground initial)
      (canonicalFamily edge initial) ell d := by
  apply GreedyContainers.containers_small_family
  · exact hell
  · exact hd
  · intro chosen hchosen small hsubset
    exact CanonicalCover.family_downwardClosed _ _ _ hchosen hsubset
  · exact hsmall

end Sudoku.Frontier.LeafRateDigitCore
