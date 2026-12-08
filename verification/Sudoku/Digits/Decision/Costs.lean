import Sudoku.Digits.Decision.Interface
import Sudoku.Digits.Batch.Rate
import Sudoku.Digits.Containers.Polynomial
import Sudoku.UniformRecoveryRuntime

/-! Uniform costs of the digit decision program on the physical recovery query. -/
namespace Sudoku.Frontier.DigitDecisionCosts

open Filter OAI.Algorithms.SubexponentialSAT DigitDecisionInterface
open DigitLeafCount (universeSize)
open DigitBatchRate

theorem work_nonneg (k b : ℕ) : 0 ≤ work k b :=
  mul_nonneg (Nat.cast_nonneg _) (div_nonneg (sq_nonneg _) (Real.rpow_nonneg
    (SqrtLog.Statement.log_shift_pos _).le _))

/-- Counts every physical record emitted by the generator, irrespective of duplicates. -/
theorem eventually_count (k : ℕ) (hk : 0 < k) :
    ∀ᶠ b : ℕ in atTop, ∀ m : ℕ,
      m ≤ (if 4 * LeafRateDigitSchedule.ell k (universeSize b) ≤ universeSize b then
        SubsetTargetProgram.targetCount (universeSize b) (4 * LeafRateDigitSchedule.ell k (universeSize b))
        else 1) → (m : ℝ) ≤ Real.exp ((16 * 8^k : ℝ) * work k b) := by
  filter_upwards [UniformRecoveryRuntime.universeSize_tendsto.eventually
    (LeafRateDigitSchedule.eventually_valid k hk), UniformRecoveryRuntime.universeSize_tendsto.eventually
    (DigitLeafCount.eventually_card k hk)] with b hv hb m hm
  have hsize : 4 * LeafRateDigitSchedule.ell k (universeSize b) ≤ universeSize b := hv.2
  simp only [hsize, ↓reduceIte] at hm
  have hcard := (ContainerEntropy.four_uniform_budget (universeSize b) _ hv.1 hv.2).le
  exact (Nat.cast_le (α := ℝ).mpr (hm.trans hcard)).trans (by
    simpa only [work, LeafRateDigitSchedule.degree, UniformRecoveryRuntime.universeSize,
      DigitLeafCount.universeSize, mul_assoc] using hb)

private theorem input_polynomial : RawBudget.BoardPolynomial DecisionPreprocessingRuntime.inputLength := by
  open RawBudget.BoardPolynomial in
    exact (((const 2).mul (((requirementCount.add (const 1)).add maskLength).add weightLength)).add
      (const 3)).add (id.pow 6)

/-- Joint envelope for a complete decision query. The factor counting records multiplies both
the physical serialization cost and the cost of the SAT invocation. -/
theorem cost {k : ℕ} (g : Generator k) (e : Encoder k) {K C A : ℝ}
    (hK : 0 < K) (hC : 0 < C) (hA : 0 < A) (d : ℕ) :
    Majorized (work k) (fun b => K * (1 + (g.bound b : ℝ) +
      (DecisionPreprocessingRuntime.inputLength b : ℝ) +
      (Real.exp ((16 * 8^k : ℝ) * work k b) + 1) *
        (1 + ((b^6 : ℕ) : ℝ) + ((e.coeff * (b+1)^e.power : ℕ) : ℝ) +
          C * ((b:ℝ) + 1)^d * Real.exp (A * work k b)))) := by
  have hG : ∀ᶠ b : ℕ in atTop, 0 ≤ work k b := Eventually.of_forall (work_nonneg k)
  obtain ⟨D, B, j, hD, hB, houter⟩ := g.growth
  have hcount : Majorized (work k) (fun b => Real.exp ((16 * 8^k : ℝ) * work k b)) :=
    ⟨1, 16*8^k, 0, by norm_num, by positivity, Eventually.of_forall fun _ => by simp⟩
  apply Majorized.batch hK hG (Majorized.of_nonneg_envelope hG hD hB houter)
    (Majorized.of_nat_polynomial hG input_polynomial) hcount
    (Majorized.of_nat_polynomial hG (RawBudget.BoardPolynomial.id.pow 6))
    (Majorized.of_nat_polynomial hG ⟨e.coeff, e.power, fun _ => le_rfl⟩)
    (Majorized.envelope d hC hA)
  exact Eventually.of_forall fun _ => by positivity

end Sudoku.Frontier.DigitDecisionCosts
