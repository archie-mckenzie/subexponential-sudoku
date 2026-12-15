import Sudoku.Digits.Containers.Polynomial
import Sudoku.Digits.Containers.Outer
import Sudoku.Digits.Bounds.LeafRateDigitWork
import Sudoku.NativeSudokuDecisionExecution

/-! The native query parser, parameter prelude and two container branches
share one board-size bound. The same bound covers every candidate mask
and every permitted binary encoding of the universe size. -/
namespace Sudoku.Frontier.RawBudget

open Filter OAI.Algorithms.SubexponentialSAT
open LeafRateDigitSchedule (ell degree)
open DecisionPreprocessingRuntime (requirementCount maskLength weightLength)

/-- Charge the maximum permitted header and table lengths, then the prelude
and a full container pass. The final unit also covers a terminal instruction. -/
def bound (k b t W : ℕ) : ℕ :=
  RawOuter.sourceBudget (ell k (requirementCount b)) (degree k (requirementCount b))
    t W (b^6) (requirementCount b) (requirementCount b+1)
    (maskLength b) (weightLength b) + 1

theorem bound_pos (k b t W : ℕ) : 0 < bound k b t W := Nat.succ_pos _

theorem sourceCost_le (k b : ℕ) (size : List Bool) (hsize : size.length ≤ 4*b^4+1)
    {t T w W : ℕ} (ht : t ≤ T) (hw : w ≤ W) :
    RawOuter.sourceBudget (ell k (4*b^4)) (degree k (4*b^4)) t w (b^6) (4*b^4)
      size.length (Encoding.encodeList id (InputIndices.allRecords b)).length
      (OuterPreprocessingProgram.weighted (InputIndices.indexedEdge b)).length ≤ bound k b T W := by
  have hm := InputIndices.staticWire_length_le b
  change (Encoding.encodeList id (InputIndices.allRecords b)).length ≤ maskLength b at hm
  rw [NativeSudokuDecisionExecution.weighted_length]
  apply le_trans _ (Nat.le_add_right _ 1)
  unfold RawOuter.sourceBudget LeafRateDigitCore.budget
  change _ ≤ 9 * ((4*b^4 + 1) + maskLength b + weightLength b) + 6*b^6 + 30 + T +
    10^160 * (b^6 + 4*b^4 + W + SubsetTargetProgram.targetCount (4*b^4) (4*ell k (4*b^4)) +
      ell k (4*b^4)*degree k (4*b^4) + 2)^48 + 12*b^6 + 16
  gcongr

private def overhead (b t : ℕ) : ℕ :=
  9 * ((requirementCount b + 1) + maskLength b + weightLength b) + 6*b^6+30+t+12*b^6+17

private def workPolynomial (b W : ℕ) : ℕ :=
  10^160*(b^6+requirementCount b+W+(requirementCount b+1)^5+3)^48

private theorem cast_workFactor (m n w : ℕ) :
    ((10^160*(m+n+w+(n+1)^5+3)^48 : ℕ) : ℝ) =
      10^160*((m:ℝ)+n+w+((n:ℝ)+1)^5+3)^48 := by
  push_cast
  norm_num

private theorem overhead_poly {T : ℕ → ℕ} (ht : BoardPolynomial T) :
    BoardPolynomial (fun b => overhead b (T b)) := by
  have hc := BoardPolynomial.const
  have hm := BoardPolynomial.id.pow 6
  have hlen := (((BoardPolynomial.requirementCount.add (hc 1)).add
    BoardPolynomial.maskLength).add BoardPolynomial.weightLength)
  exact (((((((hc 9).mul hlen).add ((hc 6).mul hm)).add (hc 30)).add ht).add
    ((hc 12).mul hm)).add (hc 17))

private theorem work_poly {W : ℕ → ℕ} (hw : BoardPolynomial W) :
    BoardPolynomial (fun b => workPolynomial b (W b)) := by
  have hc := BoardPolynomial.const
  have hu := BoardPolynomial.requirementCount
  have hbase := (((((BoardPolynomial.id.pow 6).add hu).add hw).add
    ((hu.add (hc 1)).pow 5)).add (hc 3))
  exact (hc (10^160)).mul (hbase.pow 48)

theorem eventually_bound (k : ℕ) (hk : 0 < k) {T W : ℕ → ℕ}
    (ht : BoardPolynomial T) (hw : BoardPolynomial W) :
    ∃ C d : ℕ, 0 < C ∧ ∀ᶠ b : ℕ in atTop,
      (bound k b (T b) (W b) : ℝ) ≤ C*((b:ℝ)+1)^d *
        Real.exp ((48*(16*8^k):ℝ)* (requirementCount b : ℝ) *
          LeafRateDigits.rate k (requirementCount b)) := by
  obtain ⟨C,d,hp⟩ := (overhead_poly ht).add (work_poly hw)
  refine ⟨C+1, d, Nat.succ_pos _, ?_⟩
  have htop : Tendsto requirementCount atTop atTop :=
    tendsto_atTop_mono (fun b => by dsimp [requirementCount]; omega)
      (tendsto_pow_atTop (by decide : 4 ≠ 0))
  filter_upwards [htop.eventually (LeafRateDigitWork.eventually_work_le k hk)]
    with b hwork
  let n := requirementCount b
  let X := Real.exp ((48*(16*8^k):ℝ) * (n : ℝ) * LeafRateDigits.rate k n)
  have hX : 1 ≤ X := by
    apply Real.one_le_exp_iff.mpr
    have hlog : 0 ≤ SparseSchedule.logSize n :=
      (SqrtLog.Statement.log_shift_pos n).le
    unfold LeafRateDigits.rate
    positivity
  have hn : bound k b (T b) (W b) =
      overhead b (T b) + LeafRateDigitWork.work k (b^6) n (W b) := by
    unfold bound RawOuter.sourceBudget overhead LeafRateDigitWork.work LeafRateDigitCore.budget
    dsimp [n]
    omega
  have hs : (LeafRateDigitWork.work k (b^6) n (W b) : ℝ) ≤
      (workPolynomial b (W b) : ℝ)*X := by
    unfold workPolynomial
    rw [cast_workFactor]
    exact hwork (b^6) (W b)
  have hsum : (overhead b (T b) : ℝ) + workPolynomial b (W b) ≤
      ((C+1:ℕ):ℝ)*((b:ℝ)+1)^d := by
    exact_mod_cast (hp b).trans (Nat.mul_le_mul_right ((b+1)^d) (Nat.le_succ C))
  rw [hn, Nat.cast_add]
  change _ ≤ ((C+1:ℕ):ℝ)*((b:ℝ)+1)^d*X
  calc
    _ ≤ (overhead b (T b) : ℝ)*X + (workPolynomial b (W b) : ℝ)*X :=
      add_le_add (le_mul_of_one_le_right (Nat.cast_nonneg _) hX) hs
    _ = ((overhead b (T b):ℝ) + workPolynomial b (W b))*X := (add_mul ..).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right hsum (Real.exp_nonneg _)

end Sudoku.Frontier.RawBudget
