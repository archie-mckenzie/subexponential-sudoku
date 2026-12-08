import Sudoku.OuterTargetGeneration
import Sudoku.OuterCanonicalStage

/-!
# A common bit budget for the large-input preprocessing branch

This arithmetic module combines the bounds of target generation, canonical
family construction, and the greedy scan. The caller supplies the measured
transition counts from those concrete programs. The degree and coefficient
of the resulting polynomial are fixed, independently of the input.
-/

namespace Sudoku.OuterLargeBranchBudget

def ell (N : ℕ) : ℕ := ComputableContainerSchedule.fingerprintLimit N

def B (N : ℕ) : ℕ := SubsetTargetProgram.targetCount N (4 * ell N)

def base (m N W : ℕ) : ℕ :=
  m + N + W + B N + ell N * ComputableContainerSchedule.degree N + 2

def sourceBudget (m N W : ℕ) : ℕ := 10 ^ 160 * base m N W ^ 48

/-- A uniform numerical envelope for the actual three stage costs and the
final halt. In particular, the canonical output's framed bit length is
charged inside the greedy input length `L`. -/
theorem sum_le (m N W r L tTarget tCanonical tGreedy : ℕ)
    (hEll : ell N ≤ W) (hr : r ≤ B N)
    (hL : L ≤ 5 * W + (1 + (2 * m + 2) * B N) + m)
    (hTarget : tTarget ≤ OuterTargetGeneration.bound N (ell N))
    (hCanonical : tCanonical ≤ OuterCanonicalStage.sourceBudget m (B N) N (ell N))
    (hGreedy : tGreedy ≤ 10 ^ 114 *
      (L + m + r + ell N + ell N * ComputableContainerSchedule.degree N + 2) ^ 24) :
    tTarget + (tCanonical + tGreedy) + 1 ≤ sourceBudget m N W := by
  let Z := base m N W
  have hZ : 0 < Z := by dsimp [Z, base]; omega
  have hZ1 : 1 ≤ Z := by omega
  have hM : m ≤ Z := by dsimp [Z, base]; omega
  have hM1 : m + 1 ≤ Z := by dsimp [Z, base]; omega
  have hB : B N ≤ Z := by dsimp [Z, base]; omega
  have h12 : Z ≤ Z ^ 2 := by
    simpa only [pow_one] using Nat.pow_le_pow_right hZ (by decide : 1 ≤ 2)
  have h248 : Z ^ 2 ≤ Z ^ 48 := Nat.pow_le_pow_right hZ (by decide : 2 ≤ 48)
  have h348 : Z ^ 3 ≤ Z ^ 48 := Nat.pow_le_pow_right hZ (by decide : 3 ≤ 48)
  have h748 : Z ^ 7 ≤ Z ^ 48 := Nat.pow_le_pow_right hZ (by decide : 7 ≤ 48)
  have hOne48 : 1 ≤ Z ^ 48 := (hZ1.trans h12).trans h248
  have hRecords : (2 * m + 2) * B N ≤ 2 * Z ^ 2 := by
    calc
      _ ≤ (2 * Z) * Z := Nat.mul_le_mul (by omega) hB
      _ = 2 * Z ^ 2 := by ring
  have hTail : 5 * W + m + 1 ≤ 6 * Z := by
    dsimp [Z, base]
    omega
  have hLength : L ≤ 8 * Z ^ 2 := by
    have ht := hTail.trans (Nat.mul_le_mul_left 6 h12)
    omega
  have hRest : m + r + ell N + ell N * ComputableContainerSchedule.degree N + 2 ≤ Z := by
    dsimp [Z, base]
    omega
  have hArgument : L + m + r + ell N + ell N * ComputableContainerSchedule.degree N + 2 ≤
      10 * Z ^ 2 := by
    have hh := hRest.trans h12
    omega
  have hGreedyBound : tGreedy ≤ 10 ^ 138 * Z ^ 48 := by
    calc
      _ ≤ 10 ^ 114 *
          (L + m + r + ell N + ell N * ComputableContainerSchedule.degree N + 2) ^ 24 := hGreedy
      _ ≤ 10 ^ 114 * (10 * Z ^ 2) ^ 24 :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hArgument 24)
      _ = 10 ^ 138 * Z ^ 48 := by ring
  have hTargetArgument : N + 4 * ell N + B N + 2 ≤ 10 * Z := by
    dsimp [Z, base]
    omega
  have hTargetSmall : tTarget ≤ 10 ^ 10 * Z ^ 3 := by
    calc
      _ ≤ OuterTargetGeneration.bound N (ell N) := hTarget
      _ ≤ 10000000 * (N + 4 * ell N + B N + 2) ^ 3 :=
        OuterTargetGeneration.bound_le_polynomial N (ell N)
      _ ≤ 10000000 * (10 * Z) ^ 3 :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hTargetArgument 3)
      _ = 10 ^ 10 * Z ^ 3 := by ring
  have hCanonicalArgument : CanonicalFamilyPreparedCorrectness.sizeBound m (B N) N (ell N) ≤
      10 * Z := by
    dsimp [CanonicalFamilyPreparedCorrectness.sizeBound, Z, base]
    omega
  have hCanonicalSmall : tCanonical ≤ 10 ^ 25 * Z ^ 7 := by
    calc
      _ ≤ OuterCanonicalStage.sourceBudget m (B N) N (ell N) := hCanonical
      _ ≤ 1000000000000000000 * (10 * Z) ^ 7 := by
        unfold OuterCanonicalStage.sourceBudget
        exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hCanonicalArgument 7)
      _ = 10 ^ 25 * Z ^ 7 := by ring
  have hTargetBound : tTarget ≤ 10 ^ 138 * Z ^ 48 := by
    exact hTargetSmall.trans (Nat.mul_le_mul
      (Nat.pow_le_pow_right (by decide : 0 < (10 : ℕ)) (by decide : 10 ≤ 138)) h348)
  have hCanonicalBound : tCanonical ≤ 10 ^ 138 * Z ^ 48 := by
    exact hCanonicalSmall.trans (Nat.mul_le_mul
      (Nat.pow_le_pow_right (by decide : 0 < (10 : ℕ)) (by decide : 25 ≤ 138)) h748)
  have hSum : tTarget + (tCanonical + tGreedy) + 1 ≤ (3 * 10 ^ 138 + 1) * Z ^ 48 := by
    omega
  have hCoefficient : 3 * (10 : ℕ) ^ 138 + 1 ≤ 10 ^ 160 := by norm_num
  change tTarget + (tCanonical + tGreedy) + 1 ≤ 10 ^ 160 * Z ^ 48
  exact hSum.trans (Nat.mul_le_mul_right _ hCoefficient)

end Sudoku.OuterLargeBranchBudget
