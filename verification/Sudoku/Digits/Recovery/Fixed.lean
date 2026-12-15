import Sudoku.Digits.Decision.Interface
import Sudoku.Digits.DigitRecovery
import Sudoku.Digits.Machine.Solver

/-! Preserve the quantitative exponent of a specified digit count through
the whole recovery controller. This also gives explicit members of the
family, including the two-digit width-four solver. -/
namespace Sudoku.Frontier.DigitRecoveryFixed

open Filter Asymptotics SparseSchedule UniformRecoveryRuntime
open OAI.Algorithms.SubexponentialSAT
open DigitDecisionInterface (work)
open NativeAlgebra DigitRecoveryRate

private theorem work_ge (k : ℕ) :
    ∀ᶠ b : ℕ in atTop, G (LeafRateDigits.gain k) b ≤ work k b := by
  filter_upwards [(Real.tendsto_log_atTop.comp (logSize_tendsto_atTop.comp
    universeSize_tendsto)).eventually_ge_atTop 1] with b hb
  change 1 ≤ Real.log (logSize (universeSize b)) at hb
  have hsq : 1 ≤ (Real.log (logSize (universeSize b)))^2 := one_le_pow₀ hb
  have hL := (SqrtLog.Statement.log_shift_pos (universeSize b)).le
  change (universeSize b : ℝ) / _ ≤ (universeSize b : ℝ) * (_ / _)
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right (le_mul_of_one_le_right (Nat.cast_nonneg _) hsq)
    (Real.rpow_nonneg hL _)

private theorem work_nonneg (k b : ℕ) : 0 ≤ work k b :=
  mul_nonneg (Nat.cast_nonneg _) (div_nonneg (sq_nonneg _)
    (Real.rpow_nonneg (SqrtLog.Statement.log_shift_pos _).le _))

private theorem sublinear (k : ℕ) (hk : 0 < k) :
    work k =o[atTop] (fun b : ℕ => (b : ℝ)^4) := by
  have h := ((isLittleO_one_iff ℝ).mpr ((LeafRateDigits.rate_tendsto_zero k hk).comp
    universeSize_tendsto)).mul_isBigO (isBigO_refl (fun b : ℕ => (universeSize b : ℝ)) atTop)
  change (fun b => (universeSize b : ℝ) * LeafRateDigits.rate k (universeSize b)) =o[atTop] _
  apply IsLittleO.of_const_mul_right (c := (4:ℝ))
  simpa only [work, DigitLeafCount.universeSize, universeSize, Function.comp_def,
    Pi.mul_apply, one_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, mul_comm] using h

private theorem log_bound {k d : ℕ} {T : ℕ → ℕ} {C A : ℝ} (hc : 0 ≤ C) (ha : 0 ≤ A)
    (h : ∀ᶠ b : ℕ in atTop, (T b : ℝ) ≤ C*((b:ℝ)+1)^d * Real.exp (A * work k b)) :
    Budget (work k) T := by
  have hg := LeafRateDigits.gain_lt_half k
  apply IsBigO.of_bound (Real.log (C+1) + d + A)
  filter_upwards [h, eventually_one_input _ hg, work_ge k] with b hb hin hw
  have hone := hin.1.trans hw
  have hi := hin.2.trans hw
  let P := ((b:ℝ)+1)^d
  let E := Real.exp (A * work k b)
  have hp : 1 ≤ P := one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) b])
  have he : 1 ≤ E := Real.one_le_exp (mul_nonneg ha (work_nonneg k b))
  have hsum : (T b:ℝ)+1 ≤ (C+1)*P*E := by
    calc _ ≤ C*P*E + P*E := add_le_add hb (one_le_mul_of_one_le_of_one_le hp he)
         _ = _ := by ring
  have ht0 : 0 ≤ Real.log ((T b:ℝ)+1) :=
    Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) (T b)])
  rw [Real.norm_eq_abs, abs_of_nonneg ht0, Real.norm_eq_abs, abs_of_nonneg (work_nonneg k b)]
  calc _ ≤ Real.log ((C+1)*P*E) := Real.log_le_log (by positivity) hsum
       _ = Real.log (C+1) + (d:ℝ)*Real.log ((b:ℝ)+1) + A*work k b := by
            dsimp [P,E]
            rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
              Real.log_pow, Real.log_exp]
       _ ≤ Real.log (C+1)*work k b + (d:ℝ)*work k b + A*work k b :=
            add_le_add (add_le_add (le_mul_of_one_le_right (Real.log_nonneg (show 1 ≤ C+1 by linarith)) hone)
              (mul_le_mul_of_nonneg_left hi (Nat.cast_nonneg d))) (le_refl _)
       _ = _ := by ring

theorem solver_of_backend (k : ℕ) (hk : 0 < k) (h : DigitRecovery.Backend k) :
    ∃ M : Computation.PrimitiveMachine, ∃ out : Fin M.tapeCount, ∃ R : ℕ → ℕ,
      Budget (work k) R ∧ RecoveryProgramRuntime.LogSubexponential R ∧ MachineSolver.SolvesWithin M out R := by
  obtain ⟨r,s,l,p,C,A,d,hC,hA,ht,hr⟩ := h
  obtain ⟨T, hd, hb⟩ := DigitRecoveryBound.uniform ht hr (Eventually.of_forall fun b => by
    positivity)
  have hbig : G (LeafRateDigits.gain k) =O[atTop] work k := by
    apply IsBigO.of_norm_eventuallyLE
    filter_upwards [work_ge k] with b hle
    simpa only [Real.norm_eq_abs, abs_of_nonneg (G_nonneg _ _)] using hle
  have hT := log_bound hC hA (by simpa only [work, DigitLeafCount.universeSize, universeSize, mul_assoc] using hb :
    ∀ᶠ b : ℕ in atTop, (T b : ℝ) ≤ C*((b:ℝ)+1)^d * Real.exp (A * work k b))
  have hg := LeafRateDigits.gain_lt_half k
  have hR := NativeAlgebra.pipeline p ((one_bound _ hg).trans hbig) (IsBigO.trans (input_bound _ hg) hbig) hT
  have hfast := NativeAlgebra.Budget.mono hR (Eventually.of_forall (MachineSolver.budget_le_original p T))
  exact ⟨MachineCompiler.primitive (SudokuSolverPipeline.program p), (SudokuSolverPipeline.program p).outputStack,
    MachineSolver.budget p T, hfast, IsBigO.trans_isLittleO hfast (sublinear k hk),
    MachineSolver.executes p T hd⟩

end Sudoku.Frontier.DigitRecoveryFixed
