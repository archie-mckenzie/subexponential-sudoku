import Sudoku.Digits.DigitRecovery

/-! Choosing a fixed digit count for an intermediate exponent yields strict
little-o at the requested exponent. The machine is fixed before the board. -/
namespace Sudoku.Frontier.DigitRecovery

open Filter Asymptotics OAI.Algorithms.SubexponentialSAT
open SparseSchedule UniformRecoveryRuntime DigitRecoveryRate
open scoped Topology

theorem G_isLittleO {γ η : ℝ} (h : γ < η) : G η =o[atTop] G γ := by
  have ht := (tendsto_rpow_neg_atTop (sub_pos.mpr h)).comp
    (logSize_tendsto_atTop.comp universeSize_tendsto)
  have hh := ((isLittleO_one_iff ℝ).mpr ht).mul_isBigO (isBigO_refl (G γ) atTop)
  convert hh using 1
  · ext b
    let n := universeSize b
    have hL : 0 < logSize n := SqrtLog.Statement.log_shift_pos _
    change (n:ℝ) / (logSize n)^η = (logSize n)^(-(η - γ)) * ((n:ℝ) / (logSize n)^γ)
    have hp : (logSize n)^η = (logSize n)^(η-γ) * (logSize n)^γ := by
      rw [← Real.rpow_add hL, sub_add_cancel]
    rw [hp, Real.rpow_neg hL.le]
    ring
  · ext b; simp

theorem strict_of_backends (γ : ℝ) (hγ : γ < 1/2)
    (hback : ∀ k : ℕ, 0 < k → Backend k) :
    ∃ M : Computation.PrimitiveMachine, ∃ out : Fin M.tapeCount, ∃ R : ℕ → ℕ,
      (fun b => Real.log ((R b : ℝ)+1)) =o[atTop] G γ ∧
      RecoveryProgramRuntime.LogSubexponential R ∧ MachineSolver.SolvesWithin M out R := by
  let η := (γ + 1/2) / 2
  have hη : η < 1/2 := by dsimp [η]; linarith
  have hmid : γ < η := by dsimp [η]; linarith
  obtain ⟨M,out,R,hR,hsub,hsolve⟩ := solver_of_backends η hη hback
  exact ⟨M,out,R,IsBigO.trans_isLittleO hR (G_isLittleO hmid),hsub,hsolve⟩

end Sudoku.Frontier.DigitRecovery
