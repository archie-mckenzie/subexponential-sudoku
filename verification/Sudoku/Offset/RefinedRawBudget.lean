import Sudoku.Digits.Containers.Budget
import Sudoku.Digits.Batch.Rate

/-! The native container generator admits a schedule-independent runtime estimate.
Its only potentially superpolynomial input is the size of the subset target list. -/
namespace Sudoku.Frontier.RefinedRawBudget

open Filter OAI.Algorithms.SubexponentialSAT
open DecisionPreprocessingRuntime (requirementCount maskLength weightLength)
open RawBudget (BoardPolynomial)
open DigitBatchRate (Majorized)

/-- Maximum cost of one raw invocation, with a final unit for termination. -/
def bound (ell : ℕ → ℕ) (b t W : ℕ) : ℕ :=
  RawOuter.sourceBudget (ell (requirementCount b))
    (ContainerEntropy.degree (requirementCount b) (ell (requirementCount b)))
    t W (b^6) (requirementCount b) (requirementCount b+1)
    (maskLength b) (weightLength b) + 1

theorem bound_pos (ell : ℕ → ℕ) (b t W : ℕ) : 0 < bound ell b t W := Nat.succ_pos _

theorem sourceCost_le (ell : ℕ → ℕ) (b : ℕ) (size : List Bool) (hsize : size.length ≤ 4*b^4+1)
    {t T w W : ℕ} (ht : t ≤ T) (hw : w ≤ W) :
    RawOuter.sourceBudget (ell (4*b^4)) (ContainerEntropy.degree (4*b^4) (ell (4*b^4)))
      t w (b^6) (4*b^4) size.length (Encoding.encodeList id (InputIndices.allRecords b)).length
      (OuterPreprocessingProgram.weighted (InputIndices.indexedEdge b)).length ≤
      bound ell b T W := by
  have hm := InputIndices.staticWire_length_le b
  change (Encoding.encodeList id (InputIndices.allRecords b)).length ≤ maskLength b at hm
  rw [NativeSudokuDecisionExecution.weighted_length]
  apply le_trans _ (Nat.le_add_right _ 1)
  unfold RawOuter.sourceBudget LeafRateDigitCore.budget
  change _ ≤ 9 * ((4*b^4 + 1) + maskLength b + weightLength b) + 6*b^6 + 30 + T +
    10^160 * (b^6 + 4*b^4 + W + SubsetTargetProgram.targetCount (4*b^4) (4*ell (4*b^4)) +
      ell (4*b^4)*ContainerEntropy.degree (4*b^4) (ell (4*b^4)) + 2)^48 + 12*b^6 + 16
  gcongr

private theorem majorized_pow {G : ℕ → ℝ} {f : ℕ → ℕ}
    (hG : ∀ᶠ b in atTop, 0 ≤ G b) (hf : Majorized G (fun b => (f b : ℝ))) (d : ℕ) :
    Majorized G (fun b => (f b : ℝ)^d) := by
  induction d with
  | zero => simpa using DigitBatchRate.Majorized.const hG 1
  | succ d ih =>
    simpa only [pow_succ] using ih.mul hf (Eventually.of_forall fun b => Nat.cast_nonneg (f b))

/-- Polynomial prelude costs and storage preserve any exponential envelope for
the subset target count, uniformly over the raw board and candidate mask. -/
theorem eventually_bound (ell : ℕ → ℕ) {G : ℕ → ℝ} {T W : ℕ → ℕ}
    (hsmall : ∀ n, ell n ≤ n+1) (hG : ∀ᶠ b in atTop, 0 ≤ G b)
    (ht : BoardPolynomial T) (hw : BoardPolynomial W)
    (hcount : Majorized G (fun b => (SubsetTargetProgram.targetCount (requirementCount b)
      (4 * ell (requirementCount b)) : ℝ))) :
    Majorized G (fun b => (bound ell b (T b) (W b) : ℝ)) := by
  let overhead (b : ℕ) :=
    9 * ((requirementCount b + 1) + maskLength b + weightLength b) +
      6*b^6 + 30 + T b + 12*b^6 + 17
  let base (b : ℕ) := b^6 + requirementCount b + W b + (requirementCount b + 1)^5 + 2
  let count (b : ℕ) := SubsetTargetProgram.targetCount (requirementCount b)
    (4 * ell (requirementCount b))
  have hc := RawBudget.BoardPolynomial.const
  have hm := RawBudget.BoardPolynomial.id.pow 6
  have hn := RawBudget.BoardPolynomial.requirementCount
  have hlen := (((hn.add (hc 1)).add RawBudget.BoardPolynomial.maskLength).add
    RawBudget.BoardPolynomial.weightLength)
  have ho : BoardPolynomial overhead :=
    (((((((hc 9).mul hlen).add ((hc 6).mul hm)).add (hc 30)).add ht).add
      ((hc 12).mul hm)).add (hc 17))
  have hb : BoardPolynomial base :=
    (((((hm.add hn).add hw).add ((hn.add (hc 1)).pow 5)).add (hc 2)))
  have hs : Majorized G (fun b => ((base b + count b : ℕ) : ℝ)) := by
    simpa only [Nat.cast_add] using
      (DigitBatchRate.Majorized.of_nat_polynomial hG hb).add hcount hG
  have hp := (majorized_pow hG hs 48).const_mul (K := (10:ℝ)^160) (by positivity)
  apply ((DigitBatchRate.Majorized.of_nat_polynomial hG ho).add hp hG).mono
  apply Eventually.of_forall
  intro b
  exact_mod_cast (show bound ell b (T b) (W b) ≤ overhead b +
      10^160*(base b + count b)^48 by
    let n := requirementCount b
    have hd : ell n * ContainerEntropy.degree n (ell n) ≤ (n+1)^5 := by
      rw [show 5 = 4 + 1 from rfl, pow_succ, Nat.mul_comm ((n+1)^4)]
      exact Nat.mul_le_mul (hsmall n)
        (Nat.pow_le_pow_left (Nat.succ_le_succ (Nat.div_le_self n (ell n))) 4)
    have hinner : b^6+n+W b+count b+ell n*ContainerEntropy.degree n (ell n)+2 ≤
        base b + count b := by
      dsimp only [base, n] at *
      omega
    have hwork := Nat.mul_le_mul_left (10^160) (Nat.pow_le_pow_left hinner 48)
    unfold bound RawOuter.sourceBudget LeafRateDigitCore.budget
    dsimp only [overhead, n, count] at *
    omega)

end Sudoku.Frontier.RefinedRawBudget
