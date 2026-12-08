import Sudoku.Digits.DigitRecovery

/-! A constant absorbs the finite prefix in the bound on primitive transitions.
Adding one in the exponent also covers the zero-cell board. -/
namespace Sudoku.Frontier.DigitRecovery

open Filter DigitRecoveryRate OAI.Algorithms.SubexponentialSAT

theorem explicit_all {γ : ℝ} (h : FastSolver γ) :
    ∃ M : Computation.PrimitiveMachine, ∃ out : Fin M.tapeCount,
    ∃ (R : ℕ → ℕ) (K : ℝ), 0 < K ∧
      (∀ b, (R b : ℝ) ≤ Real.exp (K * (1 + G γ b))) ∧
      RecoveryProgramRuntime.LogSubexponential R ∧ MachineSolver.SolvesWithin M out R := by
  obtain ⟨M,out,R,C,hC,ht,hsub,hsolve⟩ := explicit h
  obtain ⟨B,hB⟩ := eventually_atTop.mp ht
  let cap := (Finset.range B).sup R
  let K := C + cap
  have hK : 0 < K := by dsimp [K]; positivity
  refine ⟨M,out,R,K,hK,?_,hsub,hsolve⟩
  intro b
  have hg := G_nonneg γ b
  by_cases hb : b < B
  · have hcap : R b ≤ cap := Finset.le_sup (f := R) (Finset.mem_range.mpr hb)
    have hsmall : (R b : ℝ) ≤ K := by
      dsimp [K]
      have hc := Nat.cast_le (α := ℝ).mpr hcap
      linarith
    have hm : K ≤ K * (1 + G γ b) := by nlinarith [mul_nonneg hK.le hg]
    exact (hsmall.trans hm).trans (by linarith [Real.add_one_le_exp (K * (1 + G γ b))])
  · apply (hB b (Nat.le_of_not_gt hb)).trans
    apply Real.exp_le_exp.mpr
    calc C * G γ b ≤ K * G γ b :=
           mul_le_mul_of_nonneg_right (by dsimp [K]; linarith [Nat.cast_nonneg (α := ℝ) cap]) hg
         _ ≤ K * (1 + G γ b) :=
           mul_le_mul_of_nonneg_left (by linarith) hK.le

end Sudoku.Frontier.DigitRecovery
