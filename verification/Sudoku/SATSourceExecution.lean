import OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.NativeLeafContract
import OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.NativeOuterBudgets
import Sudoku.SATFormulaBatchExecution

/-!
# Source execution of the fixed SAT BitProgram

The proof retains the source execution constructed inside NativeLargeEntry
instead of discarding it after compilation to primitive tapes. Every input
is covered by an actual source trace of one fixed finite instruction table,
including the finite small-input fallback.
-/

namespace Sudoku.SATSourceExecution

open OAI.Algorithms.SubexponentialSAT
open SqrtLogSpace BitProgram StructuredCalls DisjointReuse SqrtLog.Statement
open SqrtLogSpace.NativeOuterBudgets

/-- Large inputs execute a fixed finite source instruction table. Its actual
trace and singleton Boolean output are retained for a verified caller. -/
theorem large_source (k : ℕ) (hk : 2 ≤ k) :
    ∃ cutoff : ℕ, ∃ C A : ℝ, ∃ d : ℕ, 1 ≤ C ∧ 1 ≤ A ∧
      ∀ (n : ℕ) (F : SAT.CNF (Fin n)), SAT.WidthAtMost k F → cutoff < n →
      ∃ time : ℕ, ∃ final : StructuredProgram.State 80 1220,
        Trace (Native.countingProgram cutoff k (NativeLeafProgram.command k)) time
          (initial (Native.countingProgram cutoff k (NativeLeafProgram.command k))
            (Encoding.encodeCNF F)) (final.withPC none) ∧
        final.stacks ABI.answerStack = [decide (0 < SAT.count F)] ∧
        (time : ℝ) ≤ runtimeBound C A d (Encoding.formulaBitLength F) n := by
  obtain ⟨Cp, _hCp, hsetup⟩ := Native.setupAfterFrontend_prepared_execution k hk
  let Ki := Cp + 1220
  obtain ⟨Cl, el, Ct, At, dt, Nleaf, hCt, hAt, _hdt, hleaf⟩ :=
    NativeLeafContract.uniform_contract k Ki 3 hk
  obtain ⟨Cg, eg, _hCg, hglobal⟩ := globalBound_polynomial k Ki 3 Cl el
  let K := Ki + Cg
  let E := 3 + eg
  obtain ⟨Cb, db, hbudget⟩ := entryTime_polynomial k K E
  obtain ⟨Cf, df, hCf, hleafTime⟩ := leafTime_runtimeBound k Cg eg Ct At hCt
    (by linarith) dt
  obtain ⟨C, hC, htime⟩ := runtime_of_tree_and_leaf k Cb db Cf At hCf (by linarith) df
  obtain ⟨Ns, hs⟩ := Filter.eventually_atTop.mp
    (sparsifySchedule_tendsto.eventually (Filter.eventually_ge_atTop 2))
  let cutoff := max 20 (max Nleaf Ns)
  refine ⟨cutoff, C, 256 + At, db + (4 * (k - 2) + 2) + df,
    hC, by linarith, ?_⟩
  intro n F hw hn
  let L := Encoding.formulaBitLength F
  let inputBound := Ki * (L + 1) ^ 3
  let bound := Cg * (L + 1) ^ eg
  let localTime := Nat.ceil (runtimeBound Ct At dt L n)
  let leafTime := NativeLeafContract.time n k localTime bound
  have hn20 : 20 ≤ n := by dsimp [cutoff] at hn; omega
  have hnleaf : Nleaf ≤ n := by dsimp [cutoff] at hn; omega
  have hscheduleTwo : 2 ≤ sparsifySchedule n := hs n (by dsimp [cutoff] at hn; omega)
  have hschedule : 1 ≤ sparsifySchedule n := by omega
  have hnL : n ≤ L := Encoding.numVariables_le_formulaBitLength F
  have hmL : F.card ≤ L := by have := Encoding.formulaBitLength_lower F; omega
  have hbody := Native.canonical_normalized_body_length F hw
  have hiK : inputBound ≤ K * (L + 1) ^ E := Nat.mul_le_mul
    (by dsimp [K]; omega) (Nat.pow_le_pow_right (by omega) (by dsimp [E]; omega))
  have hbK : bound ≤ K * (L + 1) ^ E := Nat.mul_le_mul
    (by dsimp [K]; omega) (Nat.pow_le_pow_right (by omega) (by dsimp [E]; omega))
  obtain ⟨binary, frontSteps, a, hbinary, hlen, hfrontTime, hfront, ready⟩ := Native.frontend_eval F
  obtain ⟨setupSteps, b, hsetupRun, _prepared, setupReady, hsetupTime⟩ :=
    hsetup F binary (FiniteFallback.cutoffResult a false) (ready.cutoff false)
      hbinary hlen hn20 hschedule
  have hthreshold : (b.stacks 259).length ≤ inputBound := hsetupRun.final_bound 259
  obtain ⟨hstartup, hvisit, hlocal, hclassifier, hpower⟩ :=
    hglobal n F.card L (SubexpNormalizationCorrectness.normalizedBody F).length
      inputBound (b.stacks 259).length (Cl * (L + 1) ^ el) hnL hmL hbody
      le_rfl hthreshold le_rfl
  have hcontract := hleaf n L inputBound bound hnleaf hnL le_rfl (b.stacks 259)
    setupReady.threshold hlocal hclassifier hpower
  obtain ⟨visits, outerSteps, out, houterTime, houter, hcount, hanswer, _hsat, hvisits⟩ :=
    Native.outer_from_setup k hk F hw (FiniteFallback.cutoffResult a false) b
      hsetupRun setupReady hschedule (NativeLeafProgram.command k) leafTime
      hstartup hvisit hcontract
  let sourceBound := entrySpace n L inputBound bound
  obtain ⟨hfrontBudget, hdispatchBudget, houterBudget⟩ :=
    entrySpace_requirements n L inputBound bound
  have hentry := Native.entry_large_bounded_eval
    (Native.outerCommand k (NativeLeafProgram.command k)) F binary a out hn
    hfront hfrontTime ready hlen hfrontBudget hdispatchBudget
    (DFSCountProgram.boundedEval_mono houter houterBudget)
  obtain ⟨htrace, _hprefix⟩ := Native.entry_bounded_trace_space
    (Native.outerCommand k (NativeLeafProgram.command k)) (Encoding.encodeCNF F) out hentry
  let time := frontSteps + (10 * n + 29 + outerSteps) + 1
  have hfrontPolynomial := hfrontTime.trans (Native.frontendBound_polynomial F)
  change frontSteps ≤ 4000 * (L + 1) ^ 2 at hfrontPolynomial
  change outerSteps ≤ setupSteps +
    Native.dfsTime k n (SubexpNormalizationCorrectness.normalizedBody F).length
      (b.stacks 259).length leafTime bound visits +
    12 * Native.outerBoundary inputBound bound n + 14 at houterTime
  have hmeasured : time ≤ entryTime k n L
      (SubexpNormalizationCorrectness.normalizedBody F).length (b.stacks 259).length
      leafTime inputBound bound visits setupSteps := by
    dsimp [time, entryTime]
    omega
  have hsetupK : setupSteps ≤ K * (L + 1) ^ E := by
    apply le_trans (Nat.le_succ setupSteps |>.trans hsetupTime)
    apply le_trans (Nat.mul_le_mul_right ((L + 1) ^ 3) (show Cp ≤ Ki by dsimp [Ki]; omega)) hiK
  have hpoly := hbudget n L (SubexpNormalizationCorrectness.normalizedBody F).length
    (b.stacks 259).length leafTime inputBound bound visits setupSteps hnL hbody
    (hthreshold.trans hiK) hiK hbK hsetupK
  have hleafReal : (leafTime : ℝ) ≤ runtimeBound Cf At df L n :=
    hleafTime n L bound hnL le_rfl
  have htotal := htime n L visits leafTime time hn20 hschedule hnL hvisits hleafReal
    (hmeasured.trans hpoly)
  exact ⟨time, out, htrace, hanswer, htotal⟩


/-- One fixed SAT BitProgram and one runtime triple cover every input size,
including the fixed small-input fallback. This is a real source trace
contract, not an existence assumption for an arbitrary Boolean oracle. -/
theorem source_count_and_sat (k : ℕ) (hk : 2 ≤ k) :
    ∃ (labels : ℕ) (program : Program 80 1220 labels)
      (C A : ℝ) (d : ℕ),
      program.outputStack = ABI.answerStack ∧
      0 < C ∧ 0 < A ∧ 0 < d ∧
      ∀ (n : ℕ) (F : SAT.CNF (Fin n)), SAT.WidthAtMost k F →
        ∃ (time : ℕ) (final : StructuredProgram.State 80 1220),
          Trace program time (initial program (Encoding.encodeCNF F))
            (final.withPC none) ∧
          final.stacks program.outputStack = [decide (0 < SAT.count F)] ∧
          (decide (0 < SAT.count F) = true ↔ SAT.Satisfiable F) ∧
          (time : ℝ) ≤ runtimeBound C A d (Encoding.formulaBitLength F) n := by
  obtain ⟨cutoff, C, A, d, hC, hA, hlarge⟩ := large_source k hk
  obtain ⟨hC', hA', hd', hbound⟩ :=
    NativeOuterBudgets.runtime_with_fallback C A d hC (by linarith)
  refine ⟨_, Native.countingProgram cutoff k (NativeLeafProgram.command k),
    C + 28700, A + 1, d + 2, rfl, hC', hA', hd', ?_⟩
  intro n F hw
  have hcorrect : decide (0 < SAT.count F) = true ↔ SAT.Satisfiable F := by
    simpa only [decide_eq_true_eq] using SAT.count_pos_iff F
  by_cases hn : n ≤ cutoff
  · obtain ⟨time, final, htrace, _hcount, hanswer, htime, _hspace⟩ :=
      Native.entry_small_trace (Native.outerCommand k (NativeLeafProgram.command k)) F hn
    have hsmall : time ≤ 28700 * (Encoding.formulaBitLength F + 1) ^ 2 := by omega
    exact ⟨time, final, htrace, hanswer, hcorrect,
      (Nat.cast_le.mpr hsmall).trans (hbound n (Encoding.formulaBitLength F)).2⟩
  · obtain ⟨time, final, htrace, hanswer, htime⟩ := hlarge n F hw (by omega)
    exact ⟨time, final, htrace, hanswer, hcorrect,
      htime.trans (hbound n (Encoding.formulaBitLength F)).1⟩

/-- Closed source contract for the actual fixed width-three SAT program.
This is the direct interface consumed by the checked batch/family wrappers. -/
theorem source_three_contract :
    ∃ (labels : ℕ) (program : Program 80 1220 labels)
      (C A : ℝ) (d : ℕ),
      0 < C ∧ 0 < A ∧ 0 < d ∧
      SATFormulaBatchExecution.SourceContract program C A d := by
  obtain ⟨labels, program, C, A, d, _hout, hC, hA, hd, hrun⟩ :=
    source_count_and_sat 3 (by decide)
  refine ⟨labels, program, C, A, d, hC, hA, hd, ?_⟩
  intro F hw
  obtain ⟨time, final, ht, ha, _hsat, htime⟩ := hrun F.1 F.2 hw
  refine ⟨time, final, ht, ?_, htime⟩
  rw [ha]
  rfl

end Sudoku.SATSourceExecution
