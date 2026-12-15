import Sudoku.Offset.OffsetFinalBatch
import Sudoku.Offset.OffsetFinalForward

/-! From a sparse single-mask tester to a primitive board solver. The input
is a bare board word. The checked machine prepares and repeats queries,
writes a full solution mask or rejects, and halts. -/
namespace Sudoku.Frontier.OffsetFinal
open Filter Asymptotics OAI.Algorithms.SubexponentialSAT BitProgram
open NativeAlgebra DigitBatchRate DigitRecoveryBound
open SimplexRate (target target_little)
open MachineSolverComparison (HaltsAfter worst)

theorem decision {r s l : ℕ} (p : Program r s l) (B : ℕ → ℝ)
    (ht : Total p) (hg : Majorized target B) (hh : Timed p B) :
    ∃ T : ℕ → ℕ, SudokuSolverPipeline.DecisionContract p T ∧
      Majorized target (fun b => (T b:ℝ)) := by
  obtain ⟨C,A,d,hC,hA,h⟩ := hg
  let G := fun b : ℕ => C*((b:ℝ)+1)^d * Real.exp (A * target b)
  have hh' : Timed p G := by
    filter_upwards [hh,h] with b hb hcost
    intro nb mask hv hl hm
    obtain ⟨t,htr,hu⟩ := hb nb mask hv hl hm
    exact ⟨t,htr,hu.trans hcost⟩
  obtain ⟨T,hd,hT⟩ := uniform ht hh' (Eventually.of_forall fun b => by unfold G; positivity)
  exact ⟨T,hd,C,A,d,hC,hA,hT⟩

set_option maxRecDepth 2048
theorem solver (t : Tester) :
    ∃ M : Computation.PrimitiveMachine, ∃ out : Fin M.tapeCount, ∃ R : ℕ → ℕ,
      MachineSolver.SolvesWithin M out R ∧
      ((fun b => Real.log ((R b:ℝ)+1)) =O[atTop] target) ∧
      ((fun b => Real.log ((R b:ℝ)+1)) =o[atTop] (fun b => CSPRate.exponent (4*b^4))) := by
  obtain ⟨B,hg,hh⟩ := timed OffsetPre.generator t
  obtain ⟨T,hd,hT⟩ := decision _ B (total OffsetPre.generator t) hg hh
  exact ⟨_,_,_,of_contract _ T hd hT⟩

/-- The maximum of actual halting times also obeys the comparison. -/
theorem exact_worst (t : Tester) :
    ∃ M : Computation.PrimitiveMachine, ∃ out : Fin M.tapeCount, ∃ time : ∀ b, Board b → ℕ,
      (∀ b B, HaltsAfter M out B (time b B)) ∧
      ((fun b => Real.log ((worst time b:ℝ)+1)) =O[atTop] target) ∧
      ((fun b => Real.log ((worst time b:ℝ)+1)) =o[atTop]
        (fun b => CSPRate.exponent (4*b^4))) := by
  obtain ⟨M,out,R,hm,hr,_⟩ := solver t
  obtain ⟨time,h,hu,ho⟩ := worst_case hm hr
  exact ⟨M,out,time,fun b B => (h b B).1,hu,ho⟩

end Sudoku.Frontier.OffsetFinal
