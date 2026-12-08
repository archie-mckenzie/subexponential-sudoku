import Sudoku.SparsifiedSudokuBudget
import Sudoku.SATRuntimeEnvelope

/-!
# The full upstream SAT runtime expression on the generated formula family

This file sums the existing upstream `runtimeBound` at each concrete formula
generated from a Sudoku board. Its polynomial factor uses the formula's
actual binary encoding length. The logarithm of that sum is `o(b^4)`.

This is an unconditional numerical theorem about the generated formulas and
the upstream cost expression. Applying it to a running SAT machine still
requires the upstream machine theorem and preprocessing implementation costs.
-/

namespace Sudoku.SparsifiedSATRuntime

open OAI.Algorithms.SubexponentialSAT
open SparsifiedSudoku SparsifiedSudokuBudget SparsifierRuntime
open Filter Asymptotics
open scoped Topology BigOperators

noncomputable section

private theorem universeSize_tendsto :
    Tendsto (fun b : ℕ => 4 * b ^ 4) atTop atTop := by
  have hp : Tendsto (fun b : ℕ => b ^ 4) atTop atTop :=
    tendsto_pow_atTop (by decide : 4 ≠ 0)
  exact tendsto_atTop_mono (fun b => by omega) hp

/-- The original Sudoku candidate count supplies a common polynomial bound
for every formula's variable count, independently of sparsity estimates. -/
theorem formula_variables_polynomial_bound {b : ℕ} (board : Board b) (ell : ℕ)
    (hell : 0 < ell) (hsize : ell ≤ b ^ 4) (F : Formula)
    (hF : F ∈ formulas board ell) :
    (F.1 : ℝ) + 1 ≤ 10 * ((b : ℝ) + 1) ^ 6 := by
  obtain ⟨C, hC, rfl⟩ := Finset.mem_image.mp hF
  have hsub := ((container_bounds board ell hell hsize).2 C hC).1
  have hcard : C.card ≤ b ^ 6 :=
    (Finset.card_le_card hsub).trans (SetCoverReduction.setFamily_card_le board)
  have hcount := SparseCoverApplication.formula_variable_count board C hsub
  dsimp only [branch]
  rw [hcount]
  have hb6 : (b : ℝ) ^ 6 ≤ ((b : ℝ) + 1) ^ 6 := by gcongr; linarith
  have hb4 : (b : ℝ) ^ 4 ≤ ((b : ℝ) + 1) ^ 6 := by
    calc
      _ ≤ ((b : ℝ) + 1) ^ 4 := by gcongr; linarith
      _ ≤ ((b : ℝ) + 1) ^ 6 := pow_le_pow_right₀
        (by have := Nat.cast_nonneg (α := ℝ) b; linarith) (by decide)
  have hone : (1 : ℝ) ≤ ((b : ℝ) + 1) ^ 6 :=
    one_le_pow₀ (by have := Nat.cast_nonneg (α := ℝ) b; linarith)
  have hc : (C.card : ℝ) ≤ (b : ℝ) ^ 6 := by exact_mod_cast hcard
  push_cast
  nlinarith

/-- Every generated formula has constant clause density in its own variable
count. Thus the upstream serialization bound applies to its actual input. -/
theorem formula_density {b : ℕ} (board : Board b) (ell : ℕ)
    (hell : 0 < ell) (hsize : ell ≤ b ^ 4) (F : Formula)
    (hF : F ∈ formulas board ell) : F.2.card ≤ 4 * F.1 := by
  obtain ⟨C, hC, rfl⟩ := Finset.mem_image.mp hF
  exact SparseCoverApplication.formulaFin_clause_count_le_four_variables board C
    ((container_bounds board ell hell hsize).2 C hC).1

theorem formula_bits_polynomial_bound {b : ℕ} (board : Board b) (ell : ℕ)
    (hell : 0 < ell) (hsize : ell ≤ b ^ 4) (F : Formula)
    (hF : F ∈ formulas board ell) :
    (Encoding.formulaBitLength F.2 : ℝ) + 1 ≤ 12800 * ((b : ℝ) + 1) ^ 12 := by
  have hbits : (Encoding.formulaBitLength F.2 : ℝ) + 1 ≤ 128 * ((F.1 : ℝ) + 1) ^ 2 := by
    exact_mod_cast SATRuntimeEnvelope.formulaBitLength_le F.1 F.2
      (formulas_width board ell F hF) (formula_density board ell hell hsize F hF)
  have hv := formula_variables_polynomial_bound board ell hell hsize F hF
  calc
    _ ≤ 128 * ((F.1 : ℝ) + 1) ^ 2 := hbits
    _ ≤ 128 * (10 * ((b : ℝ) + 1) ^ 6) ^ 2 := by gcongr
    _ = _ := by ring

/-- A common polynomial factor bounds the complete upstream runtime
expression for every generated formula. -/
theorem formula_runtimeBound_le {b : ℕ} (C A : ℝ) (hC : 0 ≤ C) (d : ℕ)
    (board : Board b) (ell : ℕ) (hell : 0 < ell) (hsize : ell ≤ b ^ 4)
    (F : Formula) (hF : F ∈ formulas board ell) :
    SqrtLog.Statement.runtimeBound C A d (Encoding.formulaBitLength F.2) F.1 ≤
      C * 12800 ^ d * ((b : ℝ) + 1) ^ (12 * d) *
        Real.exp ((A * Real.log 2) * satExponent F.1) := by
  have hp := pow_le_pow_left₀
    (by positivity : (0 : ℝ) ≤ (Encoding.formulaBitLength F.2 : ℝ) + 1)
    (formula_bits_polynomial_bound board ell hell hsize F hF) d
  have he : (2 : ℝ) ^ (A * SqrtLog.Statement.runtimeScale F.1) =
      Real.exp ((A * Real.log 2) * satExponent F.1) := by
    rw [SATRuntimeEnvelope.runtimeScale_eq_satExponent, Real.rpow_def_of_pos (by norm_num)]
    congr 1
    ring
  unfold SqrtLog.Statement.runtimeBound
  rw [he]
  calc
    _ ≤ C * (12800 * ((b : ℝ) + 1) ^ 12) ^ d *
        Real.exp ((A * Real.log 2) * satExponent F.1) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp hC) (by positivity)
    _ = _ := by rw [mul_pow, ← pow_mul]; ring

/-- The actual upstream runtime expressions, evaluated at all actual
generated formulas and their actual binary encoding lengths. -/
def familyRuntimeWeight {b : ℕ} (C A : ℝ) (d : ℕ) (board : Board b) : ℝ :=
  1 + ∑ F ∈ scheduledFormulas board,
    SqrtLog.Statement.runtimeBound C A d (Encoding.formulaBitLength F.2) F.1

theorem one_le_familyRuntimeWeight {b : ℕ} (C A : ℝ) (hC : 0 ≤ C)
    (d : ℕ) (board : Board b) : 1 ≤ familyRuntimeWeight C A d board := by
  unfold familyRuntimeWeight
  have hs : 0 ≤ ∑ F ∈ scheduledFormulas board,
      SqrtLog.Statement.runtimeBound C A d (Encoding.formulaBitLength F.2) F.1 := by
    apply Finset.sum_nonneg
    intro F _
    unfold SqrtLog.Statement.runtimeBound
    positivity
  linarith

/-- The numerical sum of full upstream SAT bounds is bounded by the actual
family's exponential mass times a fixed polynomial in block side. -/
theorem eventually_familyRuntimeWeight_le (C A : ℝ) (hC : 0 ≤ C) (d : ℕ) :
    ∀ᶠ b : ℕ in atTop, ∀ board : Board b,
      familyRuntimeWeight C A d board ≤
        (C + 1) * 12800 ^ d * ((b : ℝ) + 1) ^ (12 * d) *
          familySATMass (A * Real.log 2) board := by
  filter_upwards [universeSize_tendsto.eventually
    IntegerContainerSchedule.eventually_fingerprint_parameters] with b hb board
  let P : ℝ := (C + 1) * 12800 ^ d * ((b : ℝ) + 1) ^ (12 * d)
  have hP : 1 ≤ P := by
    dsimp [P]
    have hpow : (1 : ℝ) ≤ (12800 : ℝ) ^ d := one_le_pow₀ (by norm_num)
    have hbpow : (1 : ℝ) ≤ ((b : ℝ) + 1) ^ (12 * d) :=
      one_le_pow₀ (by have := Nat.cast_nonneg (α := ℝ) b; linarith)
    have hfirst : (1 : ℝ) ≤ (C + 1) * (12800 : ℝ) ^ d := by
      simpa only [one_mul] using
        mul_le_mul (by linarith : (1 : ℝ) ≤ C + 1) hpow
          (by norm_num : (0 : ℝ) ≤ 1) (by positivity : 0 ≤ C + 1)
    simpa only [one_mul] using mul_le_mul hfirst hbpow
      (by norm_num : (0 : ℝ) ≤ 1) (by positivity : 0 ≤ (C + 1) * (12800 : ℝ) ^ d)
  have hs : (∑ F ∈ scheduledFormulas board,
      SqrtLog.Statement.runtimeBound C A d (Encoding.formulaBitLength F.2) F.1) ≤
      P * ∑ F ∈ scheduledFormulas board, Real.exp ((A * Real.log 2) * satExponent F.1) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro F hF
    have h := formula_runtimeBound_le C A hC d board _ hb.1 (by omega) F hF
    apply h.trans
    dsimp [P]
    gcongr
    linarith
  dsimp only [familyRuntimeWeight, familySATMass]
  change 1 + _ ≤ P * (1 + _)
  nlinarith

theorem eventually_log_familyRuntimeWeight_le (C A : ℝ) (hC : 0 ≤ C) (d : ℕ) :
    ∀ᶠ b : ℕ in atTop, ∀ board : Board b,
      Real.log (familyRuntimeWeight C A d board) ≤
        Real.log (C + 1) + (d : ℝ) * Real.log 12800 +
        (12 * (d : ℝ)) * Real.log ((b : ℝ) + 1) +
        Real.log (familySATMass (A * Real.log 2) board) := by
  filter_upwards [eventually_familyRuntimeWeight_le C A hC d] with b hb board
  have hp : 0 < familyRuntimeWeight C A d board :=
    lt_of_lt_of_le zero_lt_one (one_le_familyRuntimeWeight C A hC d board)
  have hm : 0 < familySATMass (A * Real.log 2) board :=
    lt_of_lt_of_le zero_lt_one (one_le_familySATMass _ _)
  calc
    _ ≤ Real.log ((C + 1) * 12800 ^ d * ((b : ℝ) + 1) ^ (12 * d) *
        familySATMass (A * Real.log 2) board) := Real.log_le_log hp (hb board)
    _ = _ := by
      rw [Real.log_mul (by positivity) (ne_of_gt hm),
        Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
      push_cast
      ring

/-- The sum of the complete upstream runtime expressions for the actual
generated formulas is subexponential in the original number of cells.
This theorem has no unspecified solver or cost-bound premise. -/
theorem generated_upstream_runtime_sum_subexponential (C A : ℝ)
    (hC : 0 ≤ C) (hA : 0 ≤ A) (d : ℕ) (boards : (b : ℕ) → Board b) :
    (fun b => Real.log (familyRuntimeWeight C A d (boards b))) =o[atTop]
      (fun b : ℕ => (b : ℝ) ^ 4) := by
  let K : ℝ := Real.log (C + 1) + (d : ℝ) * Real.log 12800
  have ht : Tendsto (fun b : ℕ => (b : ℝ) ^ 4) atTop atTop := by
    simpa only [Function.comp_def, Nat.cast_pow] using
      (tendsto_natCast_atTop_atTop (R := ℝ)).comp
        (tendsto_pow_atTop (by decide : 4 ≠ 0))
  have hconst : (fun _b : ℕ => K) =o[atTop] (fun b : ℕ => (b : ℝ) ^ 4) := by
    simpa only [Function.comp_def, Function.id_def] using
      (isLittleO_const_id_atTop K).comp_tendsto ht
  have hmass := generated_family_log_isLittleO_cells (A * Real.log 2)
    (mul_nonneg hA (Real.log_nonneg (by norm_num))) boards
  have hsmall := (hconst.add
    (SparseSchedule.log_succ_isLittleO_cells.const_mul_left (12 * (d : ℝ)))).add hmass
  have hO : (fun b => Real.log (familyRuntimeWeight C A d (boards b))) =O[atTop]
      (fun b : ℕ => K + (12 * (d : ℝ)) * Real.log ((b : ℝ) + 1) +
        Real.log (familySATMass (A * Real.log 2) (boards b))) := by
    apply IsBigO.of_norm_eventuallyLE
    filter_upwards [eventually_log_familyRuntimeWeight_le C A hC d] with b hb
    rw [Real.norm_eq_abs,
      abs_of_nonneg (Real.log_nonneg (one_le_familyRuntimeWeight C A hC d (boards b)))]
    exact hb (boards b)
  exact hO.trans_isLittleO hsmall

/-- A polynomial number of search calls or polynomial common work preserves
the bound for the sum of actual upstream SAT runtime expressions. -/
theorem generated_upstream_runtime_with_polynomial_overhead (C A : ℝ)
    (hC : 0 ≤ C) (hA : 0 ≤ A) (d D : ℕ) (boards : (b : ℕ) → Board b) :
    (fun b : ℕ => Real.log (((b : ℝ) + 1) ^ D * familyRuntimeWeight C A d (boards b)))
      =o[atTop] (fun b : ℕ => (b : ℝ) ^ 4) := by
  have heq (b : ℕ) : Real.log (((b : ℝ) + 1) ^ D * familyRuntimeWeight C A d (boards b)) =
      (D : ℝ) * Real.log ((b : ℝ) + 1) + Real.log (familyRuntimeWeight C A d (boards b)) := by
    have hp : 0 < familyRuntimeWeight C A d (boards b) :=
      lt_of_lt_of_le zero_lt_one (one_le_familyRuntimeWeight C A hC d (boards b))
    rw [Real.log_mul (by positivity) (ne_of_gt hp), Real.log_pow]
  simpa only [heq] using
    (SparseSchedule.log_succ_isLittleO_cells.const_mul_left (D : ℝ)).add
      (generated_upstream_runtime_sum_subexponential C A hC hA d boards)

end

end Sudoku.SparsifiedSATRuntime
