import Sudoku.Offset.SimplexRateCompare
import Sudoku.Offset.SimplexSweepSharp
import Sudoku.Offset.RefinedRecoveryCore
import Sudoku.Digits.Batch.Rate
import Sudoku.Offset.MachineSolverComparison

/-! Passing the offset exponent through native recovery and compilation.
The time functions below bound transitions of a fixed machine whose
only input is the board word. The finite maximum in the proof of
'worst_case' concerns actual terminal trace lengths. -/
namespace Sudoku.Frontier.OffsetFinal
open Filter Asymptotics OAI.Algorithms.SubexponentialSAT BitProgram
open NativeAlgebra DigitBatchRate DigitRecoveryBound
open SimplexRate (target target_little)
open MachineSolverComparison (HaltsAfter worst)
open private ge tends comparison from Sudoku.Offset.SimplexSweepSharp
open private log_bound from Sudoku.Offset.RefinedRecoveryCore

theorem lower : ∀ᶠ b : ℕ in atTop, 1 ≤ target b ∧ Real.log ((b:ℝ)+1) ≤ target b := by
  filter_upwards [tends.eventually ge, comparison, eventually_ge_atTop (4:ℕ),
    tends.eventually (SparseSchedule.logSize_tendsto_atTop.eventually_ge_atTop 4)]
      with b g h hb hL
  have hh := g.2.2.1.trans h
  have bx : 4 ≤ (b:ℝ) := by exact_mod_cast hb
  have le : ((b:ℝ)+1)^4 ≤ ((SimplexSweep.size b:ℝ)+16) := by
    change _ ≤ ((4*b^4:ℕ):ℝ)+16
    push_cast
    have u := pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ b+1)
      (show (b:ℝ)+1 ≤ 5/4*b by linarith) 4
    linarith only [u, show 0 ≤ (b:ℝ)^4 by positivity]
  have logle := Real.log_le_log (by positivity) le
  rw [Real.log_pow, Nat.cast_ofNat] at logle
  change 4 * Real.log ((b:ℝ)+1) ≤ SparseSchedule.logSize (SimplexSweep.size b) at logle
  constructor <;> linarith only [hL,hh,logle]

theorem nonneg : ∀ᶠ b : ℕ in atTop, 0 ≤ target b :=
  lower.mono fun _ h => zero_le_one.trans h.1

theorem of_majorized {T : ℕ → ℕ} (h : Majorized target (fun b => (T b:ℝ))) :
    Budget target T := by
  obtain ⟨C,A,d,hC,hA,hb⟩ := h
  exact log_bound hC.le hA.le lower hb

theorem to_majorized {T : ℕ → ℕ} (h : Budget target T) :
    Majorized target (fun b => (T b:ℝ)) := by
  obtain ⟨A, ha, hlog⟩ := (show (fun b => Real.log ((T b:ℝ)+1)) =O[atTop] target from h).exists_pos
  refine ⟨1,A,0,one_pos,ha,?_⟩
  filter_upwards [hlog.bound, nonneg] with b hb hn
  rw [Real.norm_of_nonneg hn] at hb
  have hx := (Real.le_norm_self _).trans hb
  rw [pow_zero,one_mul, one_mul]
  exact (le_add_of_nonneg_right zero_le_one).trans ((Real.log_le_iff_le_exp (by positivity)).mp hx)

/-- A fixed backend satisfying the actual source contract for all masks
suffices. No charges from the abstract traversal enter the result. -/
theorem of_contract {r s l : ℕ} (p : Program r s l) (T : ℕ → ℕ)
    (hd : SudokuSolverPipeline.DecisionContract p T)
    (hg : Majorized target (fun b => (T b:ℝ))) :
    let R := MachineSolver.budget p T
    let P := SudokuSolverPipeline.program p
    MachineSolver.SolvesWithin (MachineCompiler.primitive P) P.outputStack R ∧
      (fun b => Real.log ((R b:ℝ)+1)) =O[atTop] target ∧
      (fun b => Real.log ((R b:ℝ)+1)) =o[atTop] (fun b => CSPRate.exponent (4*b^4)) := by
  have hc : (fun _ : ℕ => (1:ℝ)) =O[atTop] target := by
    apply IsBigO.of_norm_eventuallyLE
    filter_upwards [lower] with b h
    simpa only [norm_one] using h.1
  have hi : Budget target id := by
    apply IsBigO.of_norm_eventuallyLE
    filter_upwards [lower] with b h
    have hx : 0 ≤ Real.log ((b:ℝ)+1) := Real.log_nonneg (le_add_of_nonneg_left (Nat.cast_nonneg _))
    simpa only [id_eq,Real.norm_of_nonneg hx] using h.2
  have hR : (fun b => Real.log ((MachineSolver.budget p T b:ℝ)+1)) =O[atTop] target :=
    (pipeline p hc hi (of_majorized hg)).mono
      (Eventually.of_forall (MachineSolver.budget_le_original p T))
  exact ⟨MachineSolver.executes p T hd,hR,hR.trans_isLittleO target_little⟩

/-- Quantify over the actual terminal time on each raw board. -/
theorem worst_case {M : Computation.PrimitiveMachine} {out : Fin M.tapeCount} {R : ℕ → ℕ}
    (hm : MachineSolver.SolvesWithin M out R) (hr : Budget target R) :
    ∃ time : ∀ b, Board b → ℕ,
      (∀ b B, HaltsAfter M out B (time b B) ∧ time b B ≤ R b) ∧
      ((fun b => Real.log ((worst time b:ℝ)+1)) =O[atTop] target) ∧
      ((fun b => Real.log ((worst time b:ℝ)+1)) =o[atTop]
        (fun b => CSPRate.exponent (4*b^4))) := by
  classical
  have aux (b : ℕ) (B : Board b) : ∃ t, HaltsAfter M out B t ∧ t ≤ R b := by
    obtain ⟨c,⟨t,ht,tr⟩,ho⟩ := hm b B
    exact ⟨t, ⟨c,tr,ho⟩, ht⟩
  choose time ht using aux
  have hsharp : (fun b => Real.log ((worst time b:ℝ)+1)) =O[atTop] target :=
    Budget.mono hr (S := worst time) (Eventually.of_forall fun b =>
      Finset.sup_le fun B _ => (ht b B).2)
  exact ⟨time,ht,hsharp,hsharp.trans_isLittleO target_little⟩

end Sudoku.Frontier.OffsetFinal
