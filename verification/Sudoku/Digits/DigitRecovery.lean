import Sudoku.Digits.Recovery.Bound
import Sudoku.Digits.Recovery.Rate
import Sudoku.Digits.Machine.Solver

/-! Recovery for the digit solver starts from the unmodified board wire. The
source controller repeatedly invokes a decision instruction table on padded
headers and changing masks. Input preparation, workspace, every call, and
writing the solution are charged by the primitive-machine trace. -/
namespace Sudoku.Frontier.DigitRecovery

open Filter Asymptotics SparseSchedule UniformRecoveryRuntime
open OAI.Algorithms.SubexponentialSAT BitProgram
open NativeAlgebra DigitRecoveryBound DigitRecoveryRate

/-- Fixed-digit decision backend. Both timing and correctness refer to the
same finite source table on the encoded query. -/
def Backend (k : ℕ) : Prop :=
  ∃ (r s l : ℕ) (p : Program r s l) (C A : ℝ) (d : ℕ),
    0 ≤ C ∧ 0 ≤ A ∧ Total p ∧
      Timed p (fun b => C*((b:ℝ)+1)^d * Real.exp
        (A * (universeSize b : ℝ) * LeafRateDigits.rate k (universeSize b)))

/-- An all-size raw-board solver and its uniform primitive transition bound. -/
def FastSolver (γ : ℝ) : Prop :=
  ∃ M : Computation.PrimitiveMachine, ∃ out : Fin M.tapeCount, ∃ R : ℕ → ℕ,
    Budget (G γ) R ∧ RecoveryProgramRuntime.LogSubexponential R ∧
    MachineSolver.SolvesWithin M out R

/-- Inclusion of a polynomial number of adaptive calls preserves the
logarithmic saving. The auxiliary positive exponent also ensures
subexponentiality for nonpositive requests. -/
theorem solver_of_backends (γ : ℝ) (hγ : γ < 1/2)
    (hback : ∀ k : ℕ, 0 < k → Backend k) : FastSolver γ := by
  let η := max γ (1/4 : ℝ)
  have hη : η < 1/2 := max_lt hγ (by norm_num)
  have hηpos : 0 < η := (by norm_num : (0:ℝ) < 1/4).trans_le (le_max_right ..)
  obtain ⟨k, hk, hrate⟩ := LeafRateDigits.exists_rate_isLittleO_inv_pow η hη
  obtain ⟨r,s,l,p,C,A,d,hC,hA,htotal,htimed⟩ := hback k hk
  obtain ⟨T, hd, hb⟩ := uniform htotal htimed (Eventually.of_forall fun b => by
    positivity)
  have hT := budget_of_bound hη hC hA hrate hb
  have hR := NativeAlgebra.pipeline p (one_bound η hη) (input_bound η hη) hT
  have hfast : Budget (G η) (MachineSolver.budget p T) :=
    hR.mono (Eventually.of_forall (MachineSolver.budget_le_original p T))
  exact ⟨MachineCompiler.primitive (SudokuSolverPipeline.program p),
    (SudokuSolverPipeline.program p).outputStack, MachineSolver.budget p T,
    IsBigO.trans hfast (G_mono (le_max_left ..)),
    IsBigO.trans_isLittleO hfast (G_sublinear hηpos), MachineSolver.executes p T hd⟩

/-- Display the actual (unlogged) exponential runtime bound. -/
theorem explicit {γ : ℝ} (h : FastSolver γ) :
    ∃ M : Computation.PrimitiveMachine, ∃ out : Fin M.tapeCount,
    ∃ (R : ℕ → ℕ) (K : ℝ), 0 < K ∧
      (∀ᶠ b : ℕ in atTop, (R b : ℝ) ≤ Real.exp (K * G γ b)) ∧
      RecoveryProgramRuntime.LogSubexponential R ∧ MachineSolver.SolvesWithin M out R := by
  obtain ⟨M,out,R,hR,hsub,hsolve⟩ := h
  obtain ⟨K,hK,hbound⟩ := isBigO_iff'.mp hR
  refine ⟨M,out,R,K,hK,?_,hsub,hsolve⟩
  filter_upwards [hbound] with b hb
  have hp : 0 < (R b : ℝ)+1 := by positivity
  have hn : 0 ≤ Real.log ((R b : ℝ) + 1) := Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) (R b)])
  have hh : Real.log ((R b : ℝ) + 1) ≤ K * G γ b := by
    simpa only [Real.norm_eq_abs, abs_of_nonneg hn, abs_of_nonneg (G_nonneg γ b)] using hb
  exact (by linarith : (R b : ℝ) ≤ (R b : ℝ) + 1).trans ((Real.log_le_iff_le_exp hp).mp hh)

end Sudoku.Frontier.DigitRecovery
