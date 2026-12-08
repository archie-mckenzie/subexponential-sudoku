import Sudoku.SudokuRecoveryInputProgram
import Sudoku.RecoveryProgramSudoku
import Sudoku.BitProgramPipelineRuntime

/-!
The complete physical board-input and solution-output boundaries. The one
remaining interface here is the source execution and correctness of a fixed
decision backend. Instantiating that interface requires the actual native
sparsification, CNF serialization, and SAT programs, not an oracle.
-/

namespace Sudoku.SudokuSolverPipeline

open OAI.Algorithms.SubexponentialSAT
open BitProgram RecoveryProgramRuntime InputIndices

variable {r s l : ℕ}

abbrev prepare := SudokuRecoveryInputProgram.program
abbrev recover (p : Program r s l) := RecoveryProgramEntry.program p
abbrev program (p : Program r s l) := BitProgramPipeline.program prepare (recover p)
noncomputable abbrev machine (p : Program r s l) :=
  BitProgramPipeline.machine prepare (recover p)

def inputBound (b : ℕ) : ℕ := b + 2 + (2 * b ^ 2 + 4) * b ^ 4
def contextBound (b : ℕ) : ℕ := 2 * SudokuRecoveryInputProgram.fieldBound b + 3
def preparationBound (b : ℕ) : ℕ := 2000000 * (b + 1) ^ 20
def recoveryBound (p : Program r s l) (T : ℕ → ℕ) : ℕ → ℕ :=
  RecoveryProgramRuntime.runtime 1 s r T contextBound
def runtime (p : Program r s l) (T : ℕ → ℕ) : ℕ → ℕ :=
  BitProgramPipelineRuntime.runtime 8 43 preparationBound (recoveryBound p T) inputBound

theorem inputBound_subexponential : LogSubexponential inputBound := by
  have hc := LogSubexponential.const
  exact (LogSubexponential.input.add (hc 2)).add
    ((((hc 2).mul (LogSubexponential.input.pow 2)).add (hc 4)).mul
      (LogSubexponential.input.pow 4))

theorem preparationBound_subexponential : LogSubexponential preparationBound :=
  (LogSubexponential.const 2000000).mul
    ((LogSubexponential.input.add (LogSubexponential.const 1)).pow 20)

theorem contextBound_subexponential : LogSubexponential contextBound := by
  apply (((LogSubexponential.const 2).mul preparationBound_subexponential).add
    (LogSubexponential.const 3)).mono
  apply Filter.Eventually.of_forall
  intro b
  have h := SudokuRecoveryInputProgram.sourceBudget_le b
  dsimp [contextBound, preparationBound]
  unfold SudokuRecoveryInputProgram.sourceBudget at h
  omega

theorem context_length_le (b : ℕ) (nb : List Bool) (hlen : nb.length ≤ 4 * b ^ 4 + 1) :
    (SudokuRecoveryInputProgram.context b nb).length ≤ contextBound b := by
  have hm := staticWire_length_le b
  have hw := SudokuWeightedInputProgram.weightedWire_length b
  unfold SudokuRecoveryInputProgram.context SudokuContextProgram.context contextBound
    SudokuRecoveryInputProgram.fieldBound
  simp only [List.length_append, Encoding.length_frame]
  rw [hw]
  change (staticWire b).length ≤ SudokuWeightedInputProgram.maskWireBound b at hm
  omega

theorem runtime_subexponential (p : Program r s l) (T : ℕ → ℕ)
    (hT : LogSubexponential T) : LogSubexponential (runtime p T) :=
  BitProgramPipelineRuntime.runtime_subexponential 8 43 preparationBound
    (recoveryBound p T) inputBound preparationBound_subexponential
    (RecoveryProgramRuntime.runtime_subexponential 1 s r T contextBound hT
      contextBound_subexponential) inputBound_subexponential

/-- This interface concerns actual traces of one finite program, uniformly
over every recovery mask. It also accepts padded binary universe words, as
the native arithmetic frontend is specified by value and physical length. -/
def DecisionContract (p : Program r s l) (T : ℕ → ℕ) : Prop :=
  ∀ (b : ℕ) (board : Board b) (nb : List Bool),
    BinaryArithmetic.toNat nb = 4 * b ^ 4 → nb.length ≤ 4 * b ^ 4 + 1 →
    ∃ backend : List Bool → Bool,
      RecoveryProgram.SourceContract p (SudokuRecoveryInputProgram.context b nb)
        backend (b ^ 6) (T b) ∧ RecoveryProgramSudoku.LocalCorrect board backend

/-- The original board word is the only machine input. Every preparation,
serialization, handoff, recovery query, and final output bit is executed. -/
theorem executes (p : Program r s l) (T : ℕ → ℕ)
    (hdecision : DecisionContract p T) (b : ℕ) (board : Board b) :
    ∃ c : (machine p).Cfg,
      Computation.RunsIn (machine p).step (runtime p T b)
        ((machine p).init (boardWire board)) c ∧
      ((c.state = .inl false ∧ c.tapes (program p).outputStack = Turing.Tape.mk₁ [some false] ∧
          ¬ ∃ f : Completion b, IsSolution board f) ∨
        ∃ mask : List Bool, c.state = .inl true ∧
          c.tapes (program p).outputStack = Turing.Tape.mk₁ ((true :: mask).map some) ∧
          RecoveryProgramSudoku.RepresentsSolution board mask) := by
  obtain ⟨nb, hv, hl, tp, htp, hp⟩ := SudokuRecoveryInputProgram.program_run board
  obtain ⟨backend, hsource, hcorrect⟩ := hdecision b board nb hv hl
  let ctx := SudokuRecoveryInputProgram.context b nb
  let middle := SudokuRecoveryInputProgram.output board nb
  let first : StructuredProgram.State 8 43 :=
    StructuredProgram.ioState prepare.outputStack middle
  have hs : RecoveryProgram.SourceContract p ctx backend (compatibilityMask board).length (T b) := by
    simpa only [compatibilityMask_length] using hsource
  obtain ⟨tq, second, hq, htq, ho⟩ := RecoveryProgramEntry.source_trace p ctx
    (compatibilityMask board) backend (T b) hs
  have hp' : Trace prepare tp (initial prepare (boardWire board)) (first.withPC none) := hp
  have hw : first.stacks prepare.outputStack = middle := by
    simp [first, StructuredProgram.ioState]
  have hq' : Trace (recover p) tq (initial (recover p) middle) (second.withPC none) := hq
  have htq' : tq ≤ recoveryBound p T b := by
    apply htq.trans
    simpa only [recoveryBound, one_mul, RecoveryProgramEntry.sourceBound,
      compatibilityMask_length] using
      RecoveryProgramRuntime.sourceBound_le_runtime 1 s r T contextBound b
        (b ^ 6) (T b) ctx.length le_rfl le_rfl (context_length_le b nb hl)
  obtain ⟨c, hc, hstate, hout⟩ := BitProgramPipelineRuntime.word_execution
    prepare (recover p) preparationBound (recoveryBound p T) inputBound b
    (boardWire board) middle tp tq first second hp' hw hq'
    (htp.trans (SudokuRecoveryInputProgram.sourceBudget_le b)) htq' (boardWire_length_le board)
  change second.stacks (recover p).outputStack = _ at ho
  rw [ho, RecoveryProgramPrimitive.outputWire_head] at hstate
  rw [ho] at hout
  refine ⟨c, hc, ?_⟩
  cases hresult : RecoveryProgramSemantics.solve backend (compatibilityMask board) with
  | none =>
    have hb : backend (compatibilityMask board) = false := by
      cases h : backend (compatibilityMask board)
      · rfl
      · simp [RecoveryProgramSemantics.solve, h] at hresult
    rw [hb] at hstate
    rw [RecoveryProgramSemantics.outputWire_of_none _ _ hresult] at hout
    exact Or.inl ⟨hstate, hout,
      (RecoveryProgramSudoku.solve_none_iff board backend hcorrect).mp hresult⟩
  | some mask =>
    have hb : backend (compatibilityMask board) = true := by
      simp only [RecoveryProgramSemantics.solve] at hresult
      split at hresult
      · assumption
      · simp at hresult
    rw [hb] at hstate
    rw [RecoveryProgramSemantics.outputWire_of_some _ _ mask hresult] at hout
    exact Or.inr ⟨mask, hstate, hout,
      RecoveryProgramSudoku.solve_represents board backend hcorrect mask hresult⟩

/-- The complete machine and runtime function precede every board input.
The native decision construction must discharge `DecisionContract`. -/
theorem fixed_solver_from_decision (p : Program r s l) (T : ℕ → ℕ)
    (hT : LogSubexponential T) (hdecision : DecisionContract p T) :
    ∃ M : Computation.PrimitiveMachine, ∃ out : Fin M.tapeCount, ∃ R : ℕ → ℕ,
      LogSubexponential R ∧ ∀ (b : ℕ) (board : Board b),
        ∃ c : M.Cfg, Computation.RunsIn M.step (R b) (M.init (boardWire board)) c ∧
          ((c.state = .inl false ∧ c.tapes out = Turing.Tape.mk₁ [some false] ∧
              ¬ ∃ f : Completion b, IsSolution board f) ∨
            ∃ mask : List Bool, c.state = .inl true ∧
              c.tapes out = Turing.Tape.mk₁ ((true :: mask).map some) ∧
              RecoveryProgramSudoku.RepresentsSolution board mask) :=
  ⟨machine p, (program p).outputStack, runtime p T, runtime_subexponential p T hT,
    executes p T hdecision⟩

end Sudoku.SudokuSolverPipeline
