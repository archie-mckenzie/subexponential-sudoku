import Sudoku.ComputableContainerSchedule

/-!
# Combining measured preprocessing component bounds

The natural-number budget below absorbs any fixed polynomial in the input
size, the small-family bound, and the small-universe DP table size. Its
parameters are executable. A component must still prove its execution fits
this budget; the asymptotic theorem does not supply such a premise for free.
-/

namespace Sudoku.PreprocessingBitBudget

open Filter Asymptotics
open scoped Topology
open ComputableContainerSchedule

def universeSize (b : ℕ) : ℕ := 4 * b ^ 4

def familyBound (b : ℕ) : ℕ :=
  degree (universeSize b) ^ fingerprintLimit (universeSize b)

/-- Input polynomial, canonical-family bound and table-size allowance. -/
def workScale (b : ℕ) : ℕ :=
  (b + 1) ^ 6 * familyBound b * 2 ^ (4 * fingerprintLimit (universeSize b) + 1)

def budget (C D b : ℕ) : ℕ := (C + 1) * workScale b ^ D

theorem familyBound_pos (b : ℕ) : 0 < familyBound b :=
  pow_pos (ContainerEntropy.degree_pos _ _) _

theorem workScale_pos (b : ℕ) : 0 < workScale b := by
  unfold workScale
  have := familyBound_pos b
  positivity

theorem budget_pos (C D b : ℕ) : 0 < budget C D b := by
  unfold budget
  have := workScale_pos b
  positivity

theorem universeSize_tendsto : Tendsto universeSize atTop atTop := by
  have hp : Tendsto (fun b : ℕ => b ^ 4) atTop atTop :=
    tendsto_pow_atTop (by decide : 4 ≠ 0)
  exact tendsto_atTop_mono (fun b => by dsimp [universeSize]; omega) hp

theorem lift_isLittleO (f : ℕ → ℝ)
    (hf : f =o[atTop] (fun n : ℕ => (n : ℝ))) :
    (fun b => f (universeSize b)) =o[atTop] (fun b : ℕ => (b : ℝ) ^ 4) := by
  have hscale : (fun b : ℕ => (universeSize b : ℝ)) =O[atTop]
      (fun b : ℕ => (b : ℝ) ^ 4) := by
    simpa only [universeSize, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow] using
      (isBigO_refl (fun b : ℕ => (b : ℝ) ^ 4) atTop).const_mul_left 4
  exact (hf.comp_tendsto universeSize_tendsto).trans_isBigO hscale

theorem const_isLittleO_cells (C : ℝ) :
    (fun _b : ℕ => C) =o[atTop] (fun b : ℕ => (b : ℝ) ^ 4) := by
  have hpow : Tendsto (fun b : ℕ => (b : ℝ) ^ 4) atTop atTop := by
    simpa only [Function.comp_def, Nat.cast_pow] using
      (tendsto_natCast_atTop_atTop (R := ℝ)).comp
        (tendsto_pow_atTop (by decide : 4 ≠ 0))
  simpa only [Function.comp_def, Function.id_def] using
    (isLittleO_const_id_atTop C).comp_tendsto hpow

theorem log_workScale (b : ℕ) :
    Real.log (workScale b : ℝ) = 6 * Real.log ((b : ℝ) + 1) +
      Real.log (familyBound b : ℝ) +
      (4 * (fingerprintLimit (universeSize b) : ℝ) + 1) * Real.log 2 := by
  have hp : (0 : ℝ) < familyBound b := Nat.cast_pos.mpr (familyBound_pos b)
  simp only [workScale, Nat.cast_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_one,
    Nat.cast_ofNat]
  rw [Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) hp.ne', Real.log_pow, Real.log_pow]
  push_cast
  ring

/-- All fixed polynomial combinations of the component sizes remain
subexponential in the number of Sudoku cells. -/
theorem workScale_log_isLittleO_cells :
    (fun b : ℕ => Real.log (workScale b : ℝ)) =o[atTop]
      (fun b : ℕ => (b : ℝ) ^ 4) := by
  have hfamily := lift_isLittleO _ fingerprint_log_isLittleO
  have hell := lift_isLittleO _ fingerprintLimit_isLittleO
  have h := ((SparseSchedule.log_succ_isLittleO_cells.const_mul_left 6).add hfamily).add
    (((hell.const_mul_left 4).add (const_isLittleO_cells 1)).const_mul_left (Real.log 2))
  convert h using 1
  ext b
  rw [log_workScale]
  dsimp only [familyBound]
  ring

theorem log_budget (C D b : ℕ) :
    Real.log (budget C D b : ℝ) =
      Real.log ((C : ℝ) + 1) + (D : ℝ) * Real.log (workScale b : ℝ) := by
  have hp : (0 : ℝ) < workScale b := Nat.cast_pos.mpr (workScale_pos b)
  simp only [budget, Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_pow]
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]

theorem budget_subexponential (C D : ℕ) :
    (fun b : ℕ => Real.log (budget C D b : ℝ)) =o[atTop]
      (fun b : ℕ => (b : ℝ) ^ 4) := by
  simpa only [log_budget] using
    (const_isLittleO_cells ((C : ℝ) + 1).log).add
      (workScale_log_isLittleO_cells.const_mul_left (D : ℝ))

/-- Transfer to an actual measured step count only after its component
execution proof supplies the displayed pointwise bound. -/
theorem steps_subexponential (steps : ℕ → ℕ) (C D : ℕ)
    (hsteps : ∀ᶠ b in atTop, steps b + 1 ≤ budget C D b) :
    (fun b : ℕ => Real.log ((steps b : ℝ) + 1)) =o[atTop]
      (fun b : ℕ => (b : ℝ) ^ 4) := by
  apply IsBigO.trans_isLittleO _ (budget_subexponential C D)
  apply IsBigO.of_norm_eventuallyLE
  filter_upwards [hsteps] with b hb
  have hnonneg : 0 ≤ Real.log ((steps b : ℝ) + 1) :=
    Real.log_nonneg (by have := Nat.cast_nonneg (α := ℝ) (steps b); linarith)
  rw [Real.norm_eq_abs, abs_of_nonneg hnonneg]
  apply Real.log_le_log (by positivity)
  exact_mod_cast hb

end Sudoku.PreprocessingBitBudget
