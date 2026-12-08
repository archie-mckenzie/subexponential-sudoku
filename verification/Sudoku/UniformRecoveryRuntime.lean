import Sudoku.SparsifiedSATRuntime
import Sudoku.CostedCoverSearchApplication
import Sudoku.RestrictedSparsifiedSudoku

/-!
# Uniform SAT and recovery budgets for retained Sudoku subfamilies

The bound in this module depends only on the original block side and fixed
SAT constants. In particular it does not depend on which compatible sets a
deletion query has retained. Numerical SAT bounds are distinguished from a
machine's measured execution costs; the final transfer states that interface
explicitly rather than charging an unimplemented operation as free.
-/

namespace Sudoku.UniformRecoveryRuntime

open OAI.Algorithms.SubexponentialSAT
open Filter Asymptotics
open SparsifierRuntime SparseSchedule
open scoped Topology BigOperators

noncomputable section

abbrev Formula := SparsifiedSudoku.Formula

def universeSize (b : ℕ) : ℕ := 4 * b ^ 4

theorem universeSize_tendsto : Tendsto universeSize atTop atTop := by
  have hp : Tendsto (fun b : ℕ => b ^ 4) atTop atTop :=
    tendsto_pow_atTop (by decide : 4 ≠ 0)
  exact tendsto_atTop_mono (fun b => by dsimp [universeSize]; omega) hp

def branchBound (b : ℕ) : ℕ :=
  ComputableContainerSchedule.degree (universeSize b) ^
    ComputableContainerSchedule.fingerprintLimit (universeSize b)

theorem branchBound_pos (b : ℕ) : 0 < branchBound b :=
  pow_pos (ContainerEntropy.degree_pos _ _) _

def satBudget (b : ℕ) : ℝ :=
  644 * (universeSize b : ℝ) * composedRate (universeSize b)

theorem satBudget_nonneg (b : ℕ) : 0 ≤ satBudget b := by
  have hL : 0 < logSize (universeSize b) := by
    apply Real.log_pos
    have := Nat.cast_nonneg (α := ℝ) (universeSize b)
    linarith
  unfold satBudget composedRate
  exact mul_nonneg (by positivity)
    (div_nonneg (sq_nonneg _) (Real.rpow_nonneg hL.le _))

/-- A common bound for every retained family, using computable integer
container parameters and the exact upstream SAT polynomial factor. -/
def uniformBound (C A : ℝ) (d b : ℕ) : ℝ :=
  (C + 1) * 12800 ^ d * ((b : ℝ) + 1) ^ (12 * d) *
    (branchBound b : ℝ) * Real.exp ((A * Real.log 2) * satBudget b)

theorem one_le_uniformBound (C A : ℝ) (hC : 0 ≤ C) (hA : 0 ≤ A) (d b : ℕ) :
    1 ≤ uniformBound C A d b := by
  have hpow : (1 : ℝ) ≤ 12800 ^ d := one_le_pow₀ (by norm_num)
  have hb : (1 : ℝ) ≤ ((b : ℝ) + 1) ^ (12 * d) :=
    one_le_pow₀ (by have := Nat.cast_nonneg (α := ℝ) b; linarith)
  have hbranch : (1 : ℝ) ≤ branchBound b := by
    exact_mod_cast (show 1 ≤ branchBound b from branchBound_pos b)
  have hexp : 1 ≤ Real.exp ((A * Real.log 2) * satBudget b) :=
    Real.one_le_exp_iff.mpr (mul_nonneg
      (mul_nonneg hA (Real.log_nonneg (by norm_num))) (satBudget_nonneg b))
  unfold uniformBound
  exact one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le (by linarith) hpow) hb) hbranch) hexp

theorem variables_polynomial_bound (b : ℕ) (F : Formula)
    (hvars : F.1 ≤ 5 * b ^ 6 + 4 * b ^ 4) :
    (F.1 : ℝ) + 1 ≤ 10 * ((b : ℝ) + 1) ^ 6 := by
  have hb6 : (b : ℝ) ^ 6 ≤ ((b : ℝ) + 1) ^ 6 := by gcongr; linarith
  have hb4 : (b : ℝ) ^ 4 ≤ ((b : ℝ) + 1) ^ 6 := by
    calc
      _ ≤ ((b : ℝ) + 1) ^ 4 := by gcongr; linarith
      _ ≤ ((b : ℝ) + 1) ^ 6 := pow_le_pow_right₀
        (by have := Nat.cast_nonneg (α := ℝ) b; linarith) (by decide)
  have hone : (1 : ℝ) ≤ ((b : ℝ) + 1) ^ 6 :=
    one_le_pow₀ (by have := Nat.cast_nonneg (α := ℝ) b; linarith)
  have hv : (F.1 : ℝ) ≤ 5 * (b : ℝ) ^ 6 + 4 * (b : ℝ) ^ 4 := by
    exact_mod_cast hvars
  nlinarith

theorem formula_runtimeBound_le (C A : ℝ) (hC : 0 ≤ C) (d b : ℕ) (F : Formula)
    (hwidth : SAT.WidthAtMost 3 F.2) (hdensity : F.2.card ≤ 4 * F.1)
    (hvars : F.1 ≤ 5 * b ^ 6 + 4 * b ^ 4) :
    SqrtLog.Statement.runtimeBound C A d (Encoding.formulaBitLength F.2) F.1 ≤
      C * 12800 ^ d * ((b : ℝ) + 1) ^ (12 * d) *
        Real.exp ((A * Real.log 2) * satExponent F.1) := by
  have hbits : (Encoding.formulaBitLength F.2 : ℝ) + 1 ≤
      128 * ((F.1 : ℝ) + 1) ^ 2 := by
    exact_mod_cast SATRuntimeEnvelope.formulaBitLength_le F.1 F.2 hwidth hdensity
  have hv := variables_polynomial_bound b F hvars
  have hbound : (Encoding.formulaBitLength F.2 : ℝ) + 1 ≤
      12800 * ((b : ℝ) + 1) ^ 12 := by
    calc
      _ ≤ 128 * ((F.1 : ℝ) + 1) ^ 2 := hbits
      _ ≤ 128 * (10 * ((b : ℝ) + 1) ^ 6) ^ 2 := by gcongr
      _ = _ := by ring
  have hp := pow_le_pow_left₀
    (by positivity : (0 : ℝ) ≤ (Encoding.formulaBitLength F.2 : ℝ) + 1) hbound d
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

/-- Sum the exact upstream runtime expressions over a concrete formula
family. The extra unit also handles an empty family. -/
def familyRuntimeWeight (C A : ℝ) (d : ℕ) (family : Finset Formula) : ℝ :=
  1 + ∑ F ∈ family,
    SqrtLog.Statement.runtimeBound C A d (Encoding.formulaBitLength F.2) F.1

theorem one_le_familyRuntimeWeight (C A : ℝ) (hC : 0 ≤ C) (d : ℕ)
    (family : Finset Formula) : 1 ≤ familyRuntimeWeight C A d family := by
  unfold familyRuntimeWeight
  have hs : 0 ≤ ∑ F ∈ family,
      SqrtLog.Statement.runtimeBound C A d (Encoding.formulaBitLength F.2) F.1 := by
    apply Finset.sum_nonneg
    intro F _
    exact SqrtLog.Statement.runtimeBound_nonneg hC _ _ _ _
  linarith

theorem familyRuntimeWeight_le_uniformBound (C A : ℝ) (hC : 0 ≤ C) (hA : 0 ≤ A)
    (d b : ℕ) (family : Finset Formula)
    (hcount : family.card + 1 ≤ branchBound b)
    (hformula : ∀ F ∈ family, SAT.WidthAtMost 3 F.2 ∧ F.2.card ≤ 4 * F.1 ∧
      F.1 ≤ 5 * b ^ 6 + 4 * b ^ 4 ∧ satExponent F.1 ≤ satBudget b) :
    familyRuntimeWeight C A d family ≤ uniformBound C A d b := by
  let P : ℝ := (C + 1) * 12800 ^ d * ((b : ℝ) + 1) ^ (12 * d)
  have hP : 1 ≤ P := by
    dsimp [P]
    exact one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (by linarith) (one_le_pow₀ (by norm_num)))
      (one_le_pow₀ (by have := Nat.cast_nonneg (α := ℝ) b; linarith))
  let E := Real.exp ((A * Real.log 2) * satBudget b)
  have hE : 1 ≤ E := Real.one_le_exp_iff.mpr (mul_nonneg
    (mul_nonneg hA (Real.log_nonneg (by norm_num))) (satBudget_nonneg b))
  have hs : (∑ F ∈ family,
      SqrtLog.Statement.runtimeBound C A d (Encoding.formulaBitLength F.2) F.1) ≤
      (family.card : ℝ) * (P * E) := by
    calc
      _ ≤ ∑ _F ∈ family, P * E := by
        apply Finset.sum_le_sum
        intro F hF
        obtain ⟨hw, hd, hv, he⟩ := hformula F hF
        apply (formula_runtimeBound_le C A hC d b F hw hd hv).trans
        dsimp [P, E]
        gcongr
        · linarith
      _ = _ := by simp
  have hc : (family.card : ℝ) + 1 ≤ (branchBound b : ℝ) := by exact_mod_cast hcount
  have hPE : 1 ≤ P * E := one_le_mul_of_one_le_of_one_le hP hE
  have hsum : 1 + (family.card : ℝ) * (P * E) ≤
      (branchBound b : ℝ) * (P * E) := by nlinarith
  calc
    _ ≤ 1 + (family.card : ℝ) * (P * E) := by
      simpa only [familyRuntimeWeight, add_comm] using add_le_add_left hs 1
    _ ≤ (branchBound b : ℝ) * (P * E) := hsum
    _ = _ := by unfold uniformBound; dsimp [P, E]; ring

theorem log_uniformBound (C A : ℝ) (hC : 0 ≤ C) (d b : ℕ) :
    Real.log (uniformBound C A d b) =
      Real.log (C + 1) + (d : ℝ) * Real.log 12800 +
      (12 * (d : ℝ)) * Real.log ((b : ℝ) + 1) +
      Real.log (branchBound b : ℝ) + (A * Real.log 2) * satBudget b := by
  have hbranch : (0 : ℝ) < branchBound b := Nat.cast_pos.mpr (branchBound_pos b)
  unfold uniformBound
  rw [Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (ne_of_gt hbranch),
    Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity),
    Real.log_exp, Real.log_pow, Real.log_pow]
  push_cast
  ring

theorem branch_log_isLittleO_cells :
    (fun b => Real.log (branchBound b : ℝ)) =o[atTop]
      (fun b : ℕ => (b : ℝ) ^ 4) := by
  have h := ComputableContainerSchedule.fingerprint_log_isLittleO.comp_tendsto universeSize_tendsto
  apply IsLittleO.of_const_mul_right (c := (4 : ℝ))
  simpa only [branchBound, Function.comp_def, universeSize, Nat.cast_mul,
    Nat.cast_pow, Nat.cast_ofNat] using h

theorem satBudget_isLittleO_cells :
    satBudget =o[atTop] (fun b : ℕ => (b : ℝ) ^ 4) := by
  change (fun b => satBudget b) =o[atTop] (fun b : ℕ => (b : ℝ) ^ 4)
  have h := (composed_exponent_isLittleO.const_mul_left 644).comp_tendsto universeSize_tendsto
  apply IsLittleO.of_const_mul_right (c := (4 : ℝ))
  simpa only [satBudget, Function.comp_def, universeSize, Nat.cast_mul,
    Nat.cast_pow, Nat.cast_ofNat, mul_assoc] using h

theorem uniformBound_subexponential (C A : ℝ) (hC : 0 ≤ C) (d : ℕ) :
    (fun b => Real.log (uniformBound C A d b)) =o[atTop]
      (fun b : ℕ => (b : ℝ) ^ 4) := by
  have ht : Tendsto (fun b : ℕ => (b : ℝ) ^ 4) atTop atTop := by
    simpa only [Function.comp_def, Nat.cast_pow] using
      (tendsto_natCast_atTop_atTop (R := ℝ)).comp
        (tendsto_pow_atTop (by decide : 4 ≠ 0))
  have hc : (fun _b : ℕ => Real.log (C + 1) + (d : ℝ) * Real.log 12800) =o[atTop]
      (fun b : ℕ => (b : ℝ) ^ 4) := by
    simpa only [Function.comp_def, Function.id_def] using
      (isLittleO_const_id_atTop (Real.log (C + 1) + (d : ℝ) * Real.log 12800)).comp_tendsto ht
  have h := ((hc.add (log_succ_isLittleO_cells.const_mul_left (12 * (d : ℝ)))).add
    branch_log_isLittleO_cells).add (satBudget_isLittleO_cells.const_mul_left (A * Real.log 2))
  simpa only [log_uniformBound C A hC d] using h

/-- This integer bound is suitable for every deletion query, including the
initial feasibility call and the search's explicitly charged deletions. -/
def recoveryBound (C A : ℝ) (d b : ℕ) : ℕ :=
  (b ^ 6 + 1) * (Nat.ceil (uniformBound C A d b) + b ^ 6 + 1)

theorem recoveryBound_pos (C A : ℝ) (d b : ℕ) : 0 < recoveryBound C A d b := by
  unfold recoveryBound
  positivity

theorem recoveryBound_le (C A : ℝ) (hC : 0 ≤ C) (hA : 0 ≤ A) (d b : ℕ) :
    (recoveryBound C A d b : ℝ) ≤
      8 * ((b : ℝ) + 1) ^ 12 * uniformBound C A d b := by
  let U := uniformBound C A d b
  let P := ((b : ℝ) + 1) ^ 6
  have hU : 1 ≤ U := one_le_uniformBound C A hC hA d b
  have hP : 1 ≤ P := one_le_pow₀ (by have := Nat.cast_nonneg (α := ℝ) b; linarith)
  have hm : (b : ℝ) ^ 6 + 1 ≤ 2 * P := by
    have hp : (b : ℝ) ^ 6 ≤ P := by dsimp [P]; gcongr; linarith
    linarith
  have hceil : (Nat.ceil U : ℝ) ≤ 2 * U := by
    have h := Nat.ceil_lt_add_one (show 0 ≤ U by linarith)
    linarith
  have hsecond : (Nat.ceil U : ℝ) + (b : ℝ) ^ 6 + 1 ≤ 4 * P * U := by
    nlinarith [mul_le_mul_of_nonneg_right hP (show 0 ≤ U by linarith),
      mul_le_mul_of_nonneg_left hU (show 0 ≤ P by linarith)]
  have hmnn : 0 ≤ (b : ℝ) ^ 6 + 1 := by positivity
  calc
    _ = ((b : ℝ) ^ 6 + 1) * ((Nat.ceil U : ℝ) + (b : ℝ) ^ 6 + 1) := by
      simp only [recoveryBound, U, Nat.cast_mul, Nat.cast_add, Nat.cast_pow, Nat.cast_one]
    _ ≤ (2 * P) * (4 * P * U) :=
      mul_le_mul hm hsecond (by positivity) (by linarith)
    _ = _ := by dsimp [P, U]; ring

theorem recoveryBound_subexponential (C A : ℝ) (hC : 0 ≤ C) (hA : 0 ≤ A) (d : ℕ) :
    (fun b => Real.log (recoveryBound C A d b : ℝ)) =o[atTop]
      (fun b : ℕ => (b : ℝ) ^ 4) := by
  have ht : Tendsto (fun b : ℕ => (b : ℝ) ^ 4) atTop atTop := by
    simpa only [Function.comp_def, Nat.cast_pow] using
      (tendsto_natCast_atTop_atTop (R := ℝ)).comp
        (tendsto_pow_atTop (by decide : 4 ≠ 0))
  have hc : (fun _b : ℕ => Real.log 8) =o[atTop] (fun b : ℕ => (b : ℝ) ^ 4) := by
    simpa only [Function.comp_def, Function.id_def] using
      (isLittleO_const_id_atTop (Real.log 8)).comp_tendsto ht
  have hsmall := (hc.add (log_succ_isLittleO_cells.const_mul_left 12)).add
    (uniformBound_subexponential C A hC d)
  have hO : (fun b => Real.log (recoveryBound C A d b : ℝ)) =O[atTop]
      (fun b : ℕ => Real.log 8 + 12 * Real.log ((b : ℝ) + 1) +
        Real.log (uniformBound C A d b)) := by
    apply IsBigO.of_norm_eventuallyLE
    filter_upwards [] with b
    have hr : (0 : ℝ) < recoveryBound C A d b := Nat.cast_pos.mpr (recoveryBound_pos C A d b)
    have hu : 0 < uniformBound C A d b := lt_of_lt_of_le zero_lt_one (one_le_uniformBound C A hC hA d b)
    have hnonneg : 0 ≤ Real.log (recoveryBound C A d b : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (show 1 ≤ recoveryBound C A d b from recoveryBound_pos C A d b))
    rw [Real.norm_eq_abs, abs_of_nonneg hnonneg]
    calc
      _ ≤ Real.log (8 * ((b : ℝ) + 1) ^ 12 * uniformBound C A d b) :=
        Real.log_le_log hr (recoveryBound_le C A hC hA d b)
      _ = _ := by rw [Real.log_mul (by positivity) (ne_of_gt hu),
        Real.log_mul (by norm_num) (by positivity), Real.log_pow]; norm_num
  exact hO.trans_isLittleO hsmall

/-- A separately measured preprocessing allowance can be added to every
decision call. This definition includes every deletion and the initial test. -/
def recoveryWithPreprocessingBound (prep : ℕ → ℕ) (C A : ℝ) (d b : ℕ) : ℕ :=
  (b ^ 6 + 1) * (prep b + Nat.ceil (uniformBound C A d b) + b ^ 6 + 1)

theorem recoveryWithPreprocessingBound_pos (prep : ℕ → ℕ) (C A : ℝ) (d b : ℕ) :
    0 < recoveryWithPreprocessingBound prep C A d b := by
  unfold recoveryWithPreprocessingBound
  positivity

theorem recoveryWithPreprocessingBound_le (prep : ℕ → ℕ) (C A : ℝ) (d b : ℕ) :
    recoveryWithPreprocessingBound prep C A d b ≤
      (prep b + 1) * recoveryBound C A d b := by
  have hbase : 1 ≤ Nat.ceil (uniformBound C A d b) + b ^ 6 + 1 := by omega
  have hinner : prep b + Nat.ceil (uniformBound C A d b) + b ^ 6 + 1 ≤
      (prep b + 1) * (Nat.ceil (uniformBound C A d b) + b ^ 6 + 1) := by
    nlinarith
  have h := Nat.mul_le_mul_left (b ^ 6 + 1) hinner
  simpa only [recoveryWithPreprocessingBound, recoveryBound, Nat.mul_assoc,
    Nat.mul_left_comm] using h

/-- This is a composition theorem: the logarithmic preprocessing premise
must be discharged by its implementation's measured cost proof. -/
theorem recoveryWithPreprocessingBound_subexponential (prep : ℕ → ℕ)
    (hprep : (fun b => Real.log ((prep b : ℝ) + 1)) =o[atTop]
      (fun b : ℕ => (b : ℝ) ^ 4))
    (C A : ℝ) (hC : 0 ≤ C) (hA : 0 ≤ A) (d : ℕ) :
    (fun b => Real.log (recoveryWithPreprocessingBound prep C A d b : ℝ)) =o[atTop]
      (fun b : ℕ => (b : ℝ) ^ 4) := by
  have hsmall := hprep.add (recoveryBound_subexponential C A hC hA d)
  have hO : (fun b => Real.log (recoveryWithPreprocessingBound prep C A d b : ℝ)) =O[atTop]
      (fun b => Real.log ((prep b : ℝ) + 1) + Real.log (recoveryBound C A d b : ℝ)) := by
    apply IsBigO.of_norm_eventuallyLE
    filter_upwards [] with b
    have hp : (0 : ℝ) < recoveryWithPreprocessingBound prep C A d b :=
      Nat.cast_pos.mpr (recoveryWithPreprocessingBound_pos prep C A d b)
    have hr : (0 : ℝ) < recoveryBound C A d b := Nat.cast_pos.mpr (recoveryBound_pos C A d b)
    have hn : 0 ≤ Real.log (recoveryWithPreprocessingBound prep C A d b : ℝ) :=
      Real.log_nonneg (by exact_mod_cast
        (show 1 ≤ recoveryWithPreprocessingBound prep C A d b from
          recoveryWithPreprocessingBound_pos prep C A d b))
    rw [Real.norm_eq_abs, abs_of_nonneg hn]
    calc
      _ ≤ Real.log (((prep b : ℝ) + 1) * (recoveryBound C A d b : ℝ)) := by
        apply Real.log_le_log hp
        exact_mod_cast recoveryWithPreprocessingBound_le prep C A d b
      _ = _ := Real.log_mul (by positivity) (ne_of_gt hr)
  exact hO.trans_isLittleO hsmall

/-! ## Instantiation for every retained Sudoku subfamily -/

/-- The runtime expression is evaluated on the actual total reduction,
including its finite-size fallback. -/
def queryRuntimeWeight {b : ℕ} (C A : ℝ) (d : ℕ)
    (available : RestrictedSparsifiedSudoku.Family b) : ℝ :=
  familyRuntimeWeight C A d (RestrictedSparsifiedSudoku.totalFormulas available)

/-- A single board-independent upper bound controls every compatible
subfamily, including subfamilies created adaptively during deletion search. -/
theorem eventually_queryRuntimeWeight_le_uniformBound (C A : ℝ)
    (hC : 0 ≤ C) (hA : 0 ≤ A) (d : ℕ) :
    ∀ᶠ b : ℕ in atTop, ∀ board : Board b,
      ∀ available : RestrictedSparsifiedSudoku.Family b,
        available ⊆ SetCoverReduction.setFamily board →
          queryRuntimeWeight C A d available ≤ uniformBound C A d b := by
  filter_upwards [universeSize_tendsto.eventually
      ComputableContainerSchedule.eventually_fingerprint_parameters,
    RestrictedSparsifiedSudoku.eventually_totalFormulas_eq_scheduled,
    RestrictedSparsifiedSudoku.eventually_scheduled_satExponent_le]
    with b hp heq hsat board available havailable
  change 0 < ComputableContainerSchedule.fingerprintLimit (4 * b ^ 4) ∧
    4 * ComputableContainerSchedule.fingerprintLimit (4 * b ^ 4) ≤ 4 * b ^ 4 at hp
  have hsmall : ComputableContainerSchedule.fingerprintLimit (4 * b ^ 4) ≤ b ^ 4 := by omega
  unfold queryRuntimeWeight
  rw [heq available]
  apply familyRuntimeWeight_le_uniformBound C A hC hA d b
  · have h := RestrictedSparsifiedSudoku.formulas_card_lt board available havailable
      (ComputableContainerSchedule.fingerprintLimit (4 * b ^ 4)) hp.1 hsmall
    exact h
  · intro F hF
    refine ⟨RestrictedSparsifiedSudoku.formulas_width available _ F hF,
      RestrictedSparsifiedSudoku.formulas_density board available havailable _ hp.1
        hsmall F hF,
      RestrictedSparsifiedSudoku.formula_variable_count_global board available havailable _ hp.1
        hsmall F hF, ?_⟩
    exact hsat board available havailable F hF

/-- Uniformity applies to an arbitrary sequence of retained families, not
only to full candidate families represented by boards. -/
theorem queryRuntimeWeight_subexponential (C A : ℝ) (hC : 0 ≤ C) (hA : 0 ≤ A)
    (d : ℕ) (boards : (b : ℕ) → Board b)
    (available : (b : ℕ) → RestrictedSparsifiedSudoku.Family b)
    (havailable : ∀ b, available b ⊆ SetCoverReduction.setFamily (boards b)) :
    (fun b => Real.log (queryRuntimeWeight C A d (available b))) =o[atTop]
      (fun b : ℕ => (b : ℝ) ^ 4) := by
  have hO : (fun b => Real.log (queryRuntimeWeight C A d (available b))) =O[atTop]
      (fun b => Real.log (uniformBound C A d b)) := by
    apply IsBigO.of_norm_eventuallyLE
    filter_upwards [eventually_queryRuntimeWeight_le_uniformBound C A hC hA d] with b hb
    have hone : 1 ≤ queryRuntimeWeight C A d (available b) :=
      one_le_familyRuntimeWeight C A hC d _
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg hone)]
    exact Real.log_le_log (lt_of_lt_of_le zero_lt_one hone)
      (hb (boards b) (available b) (havailable b))
  exact hO.trans_isLittleO (uniformBound_subexponential C A hC d)

/-- Transfer a measured decision implementation into deletion search.
The per-call premise compares its actual charge with measured preprocessing
plus the concrete SAT runtime sum, not with an assumed uniform bound. -/
theorem eventually_recovery_charged_cost_le (prep : ℕ → ℕ)
    (C A : ℝ) (hC : 0 ≤ C) (hA : 0 ≤ A) (d : ℕ) :
    ∀ᶠ b : ℕ in atTop, ∀ board : Board b,
      ∀ backend : CostedCoverSearch.Backend (Finset (Requirement b)),
        (∀ available ⊆ SetCoverReduction.setFamily board,
          ((backend available).2 : ℝ) ≤ (prep b : ℝ) + queryRuntimeWeight C A d available) →
        (CostedCoverSearchApplication.solve board backend).2 ≤
          recoveryWithPreprocessingBound prep C A d b := by
  filter_upwards [eventually_queryRuntimeWeight_le_uniformBound C A hC hA d]
    with b hb board backend hbackend
  apply CostedCoverSearchApplication.solve_charged_cost_le board backend
    (prep b + Nat.ceil (uniformBound C A d b))
  intro available havailable
  have hquery : queryRuntimeWeight C A d available ≤
      (Nat.ceil (uniformBound C A d b) : ℝ) :=
    (hb board available havailable).trans (Nat.le_ceil _)
  have hactual := hbackend available havailable
  have hbound : ((backend available).2 : ℝ) ≤
      (prep b : ℝ) + (Nat.ceil (uniformBound C A d b) : ℝ) := by linarith
  exact_mod_cast hbound

end

end Sudoku.UniformRecoveryRuntime
