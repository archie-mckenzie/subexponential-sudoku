import Sudoku.SudokuSolverPipeline
import Sudoku.Digits.Machine.Compiler

/-!
# A tighter primitive-machine envelope for full Sudoku solution recovery

The direct two-step compiler executes the existing Sudoku source program,
including its SAT backend and original board and solution wires.
Both budgets count steps of the same primitive model on the same source traces.
-/

namespace Sudoku.Frontier.MachineSolver

open OAI.Algorithms.SubexponentialSAT
open BitProgram InputIndices RecoveryProgramRuntime SudokuSolverPipeline

variable {r s l : ℕ}

/-- The complete source allowance before applying a stack compiler. -/
def sourceBudget (p : Program r s l) (T : ℕ → ℕ) (b : ℕ) : ℕ :=
  10 * preparationBound b + 9 * inputBound b + 3 * 43 + 8 + recoveryBound p T b + 6

def budget (p : Program r s l) (T : ℕ → ℕ) (b : ℕ) : ℕ :=
  2 * sourceBudget p T b

/-- The original primitive budget and the direct compiler budget differ by exactly 7:2. -/
theorem budget_ratio (p : Program r s l) (T : ℕ → ℕ) (b : ℕ) :
    7 * budget p T b = 2 * SudokuSolverPipeline.runtime p T b := by
  change 7 * (2 * sourceBudget p T b) = 2 * (7 * sourceBudget p T b)
  exact Nat.mul_left_comm 7 2 _

theorem budget_le_original (p : Program r s l) (T : ℕ → ℕ) (b : ℕ) :
    budget p T b ≤ SudokuSolverPipeline.runtime p T b :=
  Nat.mul_le_mul_right (sourceBudget p T b) (by decide : 2 ≤ 7)

/-- Only one linear multiple of the backend running time is needed per
candidate. The remaining board preparation and recovery costs are polynomial. -/
theorem budget_le (p : Program r s l) (T : ℕ → ℕ) (b : ℕ) :
    budget p T b ≤ 6 * (b ^ 6 + 1) * T b +
      (50000000 + 12 * s + 4 * r) * (b + 1) ^ 20 := by
  unfold budget sourceBudget preparationBound inputBound recoveryBound
    RecoveryProgramRuntime.runtime contextBound SudokuRecoveryInputProgram.fieldBound
    SudokuWeightedInputProgram.maskWireBound
  generalize hx : b + 1 = x
  have xb : b ≤ x := by omega
  have xp : 0 < x := by omega
  have hp (k : ℕ) (hk : k ≤ 20) : b ^ k ≤ x ^ 20 :=
    (Nat.pow_le_pow_left xb k).trans (Nat.pow_le_pow_right xp hk)
  have h0 := hp 0 (by decide)
  have h1 := hp 1 (by decide)
  have h2 := hp 2 (by decide)
  have h4 := hp 4 (by decide)
  have h6 := hp 6 (by decide)
  have h10 := hp 10 (by decide)
  have h12 := hp 12 (by decide)
  have h16 := hp 16 (by decide)
  have h18 := hp 18 (by decide)
  have hs := Nat.mul_le_mul_left s h6
  have hr := Nat.mul_le_mul_left r h6
  have hs₀ := Nat.mul_le_mul_left s h0
  have hr₀ := Nat.mul_le_mul_left r h0
  ring_nf at hs hr hs₀ hr₀ h0 h1 ⊢
  omega

theorem budget_subexponential (p : Program r s l) (T : ℕ → ℕ)
    (hT : LogSubexponential T) : LogSubexponential (budget p T) := by
  exact @LogSubexponential.mono (budget p T) (SudokuSolverPipeline.runtime p T)
    (SudokuSolverPipeline.runtime_subexponential p T hT)
    (Filter.Eventually.of_forall (budget_le_original p T))

/-- The terminal output has exactly the original bit-level meaning. -/
def Output (M : Computation.PrimitiveMachine) (out : Fin M.tapeCount)
    {b : ℕ} (board : Board b) (c : M.Cfg) : Prop :=
  (c.state = .inl false ∧ c.tapes out = Turing.Tape.mk₁ [some false] ∧
    ¬ ∃ f : Completion b, IsSolution board f) ∨
  ∃ mask : List Bool, c.state = .inl true ∧
    c.tapes out = Turing.Tape.mk₁ ((true :: mask).map some) ∧
    RecoveryProgramSudoku.RepresentsSolution board mask

def SolvesWithin (M : Computation.PrimitiveMachine) (out : Fin M.tapeCount)
    (R : ℕ → ℕ) : Prop :=
  ∀ (b : ℕ) (board : Board b), ∃ c : M.Cfg,
    Computation.RunsIn M.step (R b) (M.init (boardWire board)) c ∧ Output M out board c

theorem source_solves (p : Program r s l) (T : ℕ → ℕ)
    (hdecision : DecisionContract p T) (b : ℕ) (board : Board b) :
    ∃ (n : ℕ) (final : StructuredProgram.State (8 + (r + 4) + 2) (43 + (s + 8) + 2))
      (word : List Bool), Trace (program p) n (initial (program p) (boardWire board))
        (final.withPC none) ∧ n ≤ sourceBudget p T b ∧
      final.stacks (program p).outputStack = word ∧
      ((word = [false] ∧ ¬ ∃ f : Completion b, IsSolution board f) ∨
        ∃ mask, word = true :: mask ∧ RecoveryProgramSudoku.RepresentsSolution board mask) := by
  obtain ⟨nb, hv, hl, tp, htp, hp⟩ := SudokuRecoveryInputProgram.program_run board
  obtain ⟨backend, hsource, hcorrect⟩ := hdecision b board nb hv hl
  let ctx := SudokuRecoveryInputProgram.context b nb
  let middle := SudokuRecoveryInputProgram.output board nb
  let first : StructuredProgram.State 8 43 := StructuredProgram.ioState prepare.outputStack middle
  have hs : RecoveryProgram.SourceContract p ctx backend (compatibilityMask board).length (T b) := by
    simpa only [compatibilityMask_length] using hsource
  obtain ⟨tq, second, hq, htq, ho⟩ := RecoveryProgramEntry.source_trace p ctx
    (compatibilityMask board) backend (T b) hs
  have hw : first.stacks prepare.outputStack = middle := by
    simp [first]
  have hp' : Trace prepare tp (initial prepare (boardWire board)) (first.withPC none) := hp
  have hq' : Trace (recover p) tq (initial (recover p) middle) (second.withPC none) := hq
  obtain ⟨n, final, hr, hn, hout⟩ := BitProgramPipeline.source_trace prepare (recover p)
    (boardWire board) middle tp tq first second hp' hw hq'
  have htq' : tq ≤ recoveryBound p T b := by
    apply htq.trans
    simpa only [recoveryBound, one_mul, RecoveryProgramEntry.sourceBound,
      compatibilityMask_length] using
      RecoveryProgramRuntime.sourceBound_le_runtime 1 s r T contextBound b
        (b ^ 6) (T b) ctx.length le_rfl le_rfl (context_length_le b nb hl)
  have htp' : tp ≤ preparationBound b := htp.trans (SudokuRecoveryInputProgram.sourceBudget_le b)
  have hi := boardWire_length_le board
  change (boardWire board).length ≤ inputBound b at hi
  refine ⟨n, final, _, hr, ?_, hout.trans ho, ?_⟩
  · exact hn.trans (Nat.add_le_add_right
      (Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add_right
        (Nat.add_le_add (Nat.mul_le_mul_left 10 htp') (Nat.mul_le_mul_left 9 hi)) (3 * 43)) 8)
        htq') 6)
  · cases h : RecoveryProgramSemantics.solve backend (compatibilityMask board) with
    | none =>
      exact Or.inl ⟨RecoveryProgramSemantics.outputWire_of_none _ _ h,
        (RecoveryProgramSudoku.solve_none_iff board backend hcorrect).mp h⟩
    | some mask =>
      exact Or.inr ⟨mask, RecoveryProgramSemantics.outputWire_of_some _ _ _ h,
        RecoveryProgramSudoku.solve_represents board backend hcorrect mask h⟩

/-- A concrete primitive solver executes the complete board-to-solution wire. -/
theorem executes (p : Program r s l) (T : ℕ → ℕ) (hdecision : DecisionContract p T) :
    SolvesWithin (MachineCompiler.primitive (program p)) (program p).outputStack (budget p T) := by
  intro b board
  obtain ⟨n, final, word, ht, hn, hw, hresult⟩ := source_solves p T hdecision b board
  obtain ⟨c, hc, hstate, hout⟩ := MachineCompiler.primitive_word_execution (program p)
    (n := sourceBudget p T b) ⟨n, hn, ht⟩ rfl hw
  refine ⟨c, hc, ?_⟩
  rcases hresult with ⟨rfl, hno⟩ | ⟨mask, rfl, hsol⟩
  · exact Or.inl ⟨hstate, hout, hno⟩
  · exact Or.inr ⟨mask, hstate, hout, hsol⟩

end Sudoku.Frontier.MachineSolver
