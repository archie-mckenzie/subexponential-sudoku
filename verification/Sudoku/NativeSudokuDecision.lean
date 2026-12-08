import Sudoku.NativeSudokuDecisionExecution
import Sudoku.DecisionQueryDomain
import Sudoku.FinitePrefixExecution
import Sudoku.RecoveryProgramSudoku

/-!
The concrete decision program is correct on every fixed-width global mask,
including masks incompatible with a given board. One uniform all-size runtime
is obtained from actual traces over the finite family of permitted binary
headers and masks. The finite-prefix maximum changes only the proof's bound.
-/

namespace Sudoku.NativeSudokuDecision

open OAI.Algorithms.SubexponentialSAT BitProgram
open Filter Asymptotics RecoveryProgramRuntime NativeSudokuDecisionExecution

noncomputable def answer (b : ℕ) (mask : List Bool) : Bool := by
  classical
  exact decide (SudokuContainerFormulas.BoundedCover b (FinMaskSelection.decode (b ^ 6) mask))

theorem answer_eq_true (b : ℕ) (mask : List Bool) :
    answer b mask = true ↔
      SudokuContainerFormulas.BoundedCover b (FinMaskSelection.decode (b ^ 6) mask) := by
  classical
  simp [answer]

theorem decode_encodeMask {m : ℕ} (available : Finset (Fin m)) :
    FinMaskSelection.decode m (SqrtLog.Squarefree.encodeMask available) = available := by
  ext i
  rw [FinMaskSelection.mem_decode]
  have hi : i.val < (SqrtLog.Squarefree.encodeMask available).length := by
    simpa [SqrtLog.Squarefree.encodeMask] using i.isLt
  rw [RecoveryProgramMask.mem_selected_at _ i.val hi]
  simp [SqrtLog.Squarefree.encodeMask]

theorem localCorrect {b : ℕ} (board : Board b) :
    RecoveryProgramSudoku.LocalCorrect board (answer b) := by
  apply RecoveryProgramSudoku.localCorrect_of_indexed
  intro available _
  rw [answer_eq_true, decode_encodeMask]
  rfl

variable {r s l : ℕ}

/-- Totality and correctness come from the exact native serializers and
executing SAT program, uniformly over every permitted membership mask. -/
theorem query_total (sat : Program r s l) (C A : ℝ) (d : ℕ)
    (hsat : SATFormulaBatchExecution.SourceContract sat C A d)
    (b : ℕ) (nb mask : List Bool)
    (hvalue : BinaryArithmetic.toNat nb = 4 * b ^ 4)
    (hnb : nb.length ≤ 4 * b ^ 4 + 1) (hmask : mask.length = b ^ 6) :
    ∃ t, ∃ final : ContainerSATDecision.FinalState r s, Trace (program sat) t
        (initial (program sat) (SudokuRecoveryInputProgram.context b nb ++ mask))
        (final.withPC none) ∧
      (final.stacks (program sat).outputStack).head? = some (answer b mask) := by
  obtain ⟨words, _hcount, _hlength, hfamily, t, final, ht, _hn, ho⟩ :=
    query_source sat C A d hsat b nb mask hvalue hnb hmask
  have ha : SATFormulaBatchExecution.result (SudokuContainerFormulas.forms b words) =
      answer b mask := by
    apply Bool.eq_iff_iff.mpr
    exact (SudokuContainerFormulas.result_correct b mask words hfamily).trans
      (answer_eq_true b mask).symm
  refine ⟨t, final, ht, ?_⟩
  rw [ho, ha]
  rfl

/-- The eventual threshold is shared by all headers and query masks. Every
physical duplicate formula is included in the charged batch allowance. -/
theorem eventually_query_runtime (sat : Program r s l) (C A : ℝ) (d : ℕ)
    (hC : 0 ≤ C) (hA : 0 ≤ A)
    (hsat : SATFormulaBatchExecution.SourceContract sat C A d) :
    ∀ᶠ b : ℕ in atTop, ∀ nb mask : List Bool,
      BinaryArithmetic.toNat nb = 4 * b ^ 4 →
      nb.length ≤ 4 * b ^ 4 + 1 → mask.length = b ^ 6 →
      ∃ t, ∃ final : ContainerSATDecision.FinalState r s, Trace (program sat) t
          (initial (program sat) (SudokuRecoveryInputProgram.context b nb ++ mask))
          (final.withPC none) ∧
        t ≤ DecisionPreprocessingRuntime.runtime sat C A d b ∧
        (final.stacks (program sat).outputStack).head? = some (answer b mask) := by
  filter_upwards [SudokuContainerFormulas.eventually_shape C A hC hA d]
    with b hshape nb mask hvalue hnb hmask
  obtain ⟨words, hcount, hlength, hfamily, t, final, ht, hn, ho⟩ :=
    query_source sat C A d hsat b nb mask hvalue hnb hmask
  have hshape' := hshape mask words hlength hfamily hcount
  have hsatTime := SATFamilyShape.sourceBound_uniform sat C A d b
    (SudokuContainerFormulas.forms b words) hshape'
  have ha : SATFormulaBatchExecution.result (SudokuContainerFormulas.forms b words) =
      answer b mask := by
    apply Bool.eq_iff_iff.mpr
    exact (SudokuContainerFormulas.result_correct b mask words hfamily).trans
      (answer_eq_true b mask).symm
  refine ⟨t, final, ht, ?_, ?_⟩
  · unfold allowance at hn
    unfold DecisionPreprocessingRuntime.runtime
    omega
  · rw [ho, ha]
    rfl

/-- One all-size runtime controls every recovery query. The program and SAT
instruction table are fixed before any size, board, header or query mask. -/
theorem uniform_source_contract (sat : Program r s l) (C A : ℝ) (d : ℕ)
    (hC : 0 ≤ C) (hA : 0 ≤ A)
    (hsat : SATFormulaBatchExecution.SourceContract sat C A d) :
    ∃ T : ℕ → ℕ,
      (∀ b, 0 < T b) ∧ LogSubexponential T ∧
      ∀ b nb, BinaryArithmetic.toNat nb = 4 * b ^ 4 →
        nb.length ≤ 4 * b ^ 4 + 1 →
        RecoveryProgram.SourceContract (program sat)
          (SudokuRecoveryInputProgram.context b nb) (answer b) (b ^ 6) (T b) := by
  classical
  letI : ∀ b, Fintype (DecisionQueryDomain.Query b) := DecisionQueryDomain.queryFintype
  let queryInput := fun b (q : DecisionQueryDomain.Query b) =>
    SudokuRecoveryInputProgram.context b (DecisionQueryDomain.header q) ++
      DecisionQueryDomain.mask q
  let queryAnswer := fun b (q : DecisionQueryDomain.Query b) => answer b (DecisionQueryDomain.mask q)
  let tail := fun b => DecisionPreprocessingRuntime.runtime sat C A d b + 1
  have hsmall : (fun b => Real.log (tail b : ℝ)) =o[atTop]
      (fun b : ℕ => (b : ℝ) ^ 4) := by
    simpa only [LogSubexponential, tail, Nat.cast_add, Nat.cast_one] using
      (DecisionPreprocessingRuntime.runtime_subexponential sat C A hC hA d)
  obtain ⟨T, hTpos, hrun, _htail, hTsmall⟩ :=
    FinitePrefixExecution.source_completion (program sat) queryInput queryAnswer
      (fun b q => query_total sat C A d hsat b (DecisionQueryDomain.header q)
        (DecisionQueryDomain.mask q) (DecisionQueryDomain.header_value q)
        (DecisionQueryDomain.header_length q) (DecisionQueryDomain.mask_length q))
      tail (fun _ => Nat.zero_lt_succ _) (by
        filter_upwards [eventually_query_runtime sat C A d hC hA hsat] with b hb
        intro q
        obtain ⟨t, final, ht, hn, ha⟩ := hb (DecisionQueryDomain.header q)
          (DecisionQueryDomain.mask q) (DecisionQueryDomain.header_value q)
          (DecisionQueryDomain.header_length q) (DecisionQueryDomain.mask_length q)
        exact ⟨t, final, ht, hn.trans (Nat.le_succ _), ha⟩) hsmall
  refine ⟨T, hTpos, BitProgramPipelineRuntime.logSubexponential_of_log T
    (Eventually.of_forall hTpos) hTsmall, ?_⟩
  intro b nb hvalue hnb mask hmask
  exact hrun b (DecisionQueryDomain.ofWords b nb mask hvalue hnb hmask)

end Sudoku.NativeSudokuDecision
