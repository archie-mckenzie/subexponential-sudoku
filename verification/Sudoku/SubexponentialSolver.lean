import Sudoku.SATSourceExecution
import Sudoku.NativeSudokuDecision
import Sudoku.SudokuSolverPipeline

/-!
The closed solver construction, exported by `Sudoku`. The source trace of
the actual SAT program supplies the decision backend; native preprocessing
and solution recovery complete the machine.
-/

namespace Sudoku.SubexponentialSolver

open OAI.Algorithms.SubexponentialSAT
open RecoveryProgramRuntime

/-- One fixed executing decision program has one all-size subexponential
bound for every permitted header and every global candidate mask. The SAT
source contract is instantiated here, rather than left as a hypothesis. -/
theorem exists_uniform_decision_backend :
    ∃ (r s labels : ℕ) (p : BitProgram.Program r s labels) (T : ℕ → ℕ),
      (∀ b, 0 < T b) ∧ LogSubexponential T ∧
      ∀ b nb, BinaryArithmetic.toNat nb = 4 * b ^ 4 →
        nb.length ≤ 4 * b ^ 4 + 1 →
        RecoveryProgram.SourceContract p (SudokuRecoveryInputProgram.context b nb)
          (NativeSudokuDecision.answer b) (b ^ 6) (T b) := by
  obtain ⟨labels, sat, C, A, d, hC, hA, _hd, hsat⟩ :=
    SATSourceExecution.source_three_contract
  obtain ⟨T, hpositive, hT, hsource⟩ := NativeSudokuDecision.uniform_source_contract
    sat C A d hC.le hA.le hsat
  exact ⟨_, _, _, NativeSudokuDecisionExecution.program sat, T, hpositive, hT, hsource⟩

/-- One fixed finite primitive machine reads the encoded Sudoku board and
writes either rejection or a full solution membership word. Its uniform
runtime has logarithm negligible in the number `b ^ 4` of cells. There is
no decision oracle, source-execution contract, or runtime premise in this
statement: the actual SAT source theorem supplies the final implementation.
-/
theorem exists_subexponential_solver :
    ∃ M : Computation.PrimitiveMachine, ∃ out : Fin M.tapeCount, ∃ R : ℕ → ℕ,
      LogSubexponential R ∧ ∀ (b : ℕ) (board : Board b),
        ∃ c : M.Cfg,
          Computation.RunsIn M.step (R b) (M.init (InputIndices.boardWire board)) c ∧
          ((c.state = .inl false ∧ c.tapes out = Turing.Tape.mk₁ [some false] ∧
              ¬ ∃ f : Completion b, IsSolution board f) ∨
            ∃ mask : List Bool, c.state = .inl true ∧
              c.tapes out = Turing.Tape.mk₁ ((true :: mask).map some) ∧
              RecoveryProgramSudoku.RepresentsSolution board mask) := by
  obtain ⟨r, s, labels, p, T, _hpositive, hT, hsource⟩ :=
    exists_uniform_decision_backend
  apply SudokuSolverPipeline.fixed_solver_from_decision p T hT
  intro b board nb hvalue hlength
  exact ⟨NativeSudokuDecision.answer b, hsource b nb hvalue hlength,
    NativeSudokuDecision.localCorrect board⟩

end Sudoku.SubexponentialSolver
