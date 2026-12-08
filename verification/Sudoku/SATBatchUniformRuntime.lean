import Sudoku.SATBatchPrimitive
import Sudoku.UniformRecoveryRuntime

/-!
# A uniform subexponential bound for actual batch-machine executions

The source instruction table is fixed. The premises on a list of `Run`
certificates describe its genuine SAT traces, encoded word lengths, and
number of records. No controller or cleanup execution is assumed here.
-/

namespace Sudoku.SATBatchUniformRuntime

open OAI.Algorithms.SubexponentialSAT
open BitProgram SATBatchController SATBatchPrimitive
open UniformRecoveryRuntime Filter Asymptotics
open scoped Topology

noncomputable section

variable {r s l : ℕ}

def inputBound (b : ℕ) : ℕ := 12800 * (b + 1) ^ 12

def runtime (p : Program r s l) (C A : ℝ) (d b : ℕ) : ℕ :=
  overhead p *
    ((3 * Nat.ceil (uniformBound C A d b) + 9 * inputBound b + 3 * s + r + 20) *
      branchBound b + 9)

theorem runtime_pos (p : Program r s l) (C A : ℝ) (d b : ℕ) :
    0 < runtime p C A d b := by
  unfold runtime
  exact Nat.mul_pos (overhead_pos p) (by omega)

/-- The same primitive machine and runtime allowance cover every retained
query whose actual source traces satisfy the original-board bounds. -/
theorem outputsInTime (p : Program r s l) (C A : ℝ) (d b : ℕ)
    (runs : List (Run p))
    (ht : ∀ run ∈ runs, (run.steps : ℝ) ≤ uniformBound C A d b)
    (hl : ∀ run ∈ runs, run.word.length ≤ inputBound b)
    (hc : runs.length ≤ branchBound b) :
    (machine p).OutputsInTime (wireWords (words runs)) (resultBit runs)
      (runtime p C A d b) := by
  have ht' : ∀ run ∈ runs, run.steps ≤ Nat.ceil (uniformBound C A d b) := by
    intro run hr
    exact_mod_cast (ht run hr).trans (Nat.le_ceil _)
  apply Computation.PrimitiveMachine.outputsInTime_mono
    (outputsInTime_uniform p runs _ _ ht' hl)
  exact Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.mul_le_mul_left _ hc) 9)

def envelope (p : Program r s l) (C A : ℝ) (d b : ℕ) : ℝ :=
  (overhead p : ℝ) * (200000 + 3 * (s : ℝ) + r) *
    ((b : ℝ) + 1) ^ 12 * (uniformBound C A d b) ^ 2

theorem branchBound_le_uniformBound (C A : ℝ) (hC : 0 ≤ C) (hA : 0 ≤ A)
    (d b : ℕ) : (branchBound b : ℝ) ≤ uniformBound C A d b := by
  have hP : (1 : ℝ) ≤ (C + 1) * 12800 ^ d * ((b : ℝ) + 1) ^ (12 * d) :=
    one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (by linarith) (one_le_pow₀ (by norm_num)))
      (one_le_pow₀ (by have := Nat.cast_nonneg (α := ℝ) b; linarith))
  have hE : 1 ≤ Real.exp ((A * Real.log 2) * satBudget b) :=
    Real.one_le_exp_iff.mpr (mul_nonneg
      (mul_nonneg hA (Real.log_nonneg (by norm_num))) (satBudget_nonneg b))
  have hb : 0 ≤ (branchBound b : ℝ) := Nat.cast_nonneg _
  unfold uniformBound
  nlinarith [mul_le_mul_of_nonneg_right hP hb,
    mul_le_mul_of_nonneg_left hE
      (mul_nonneg (show 0 ≤ (C + 1) * 12800 ^ d * ((b : ℝ) + 1) ^ (12 * d) by linarith) hb)]

theorem runtime_le_envelope (p : Program r s l) (C A : ℝ)
    (hC : 0 ≤ C) (hA : 0 ≤ A) (d b : ℕ) :
    (runtime p C A d b : ℝ) ≤ envelope p C A d b := by
  let U := uniformBound C A d b
  let P := ((b : ℝ) + 1) ^ 12
  let K : ℝ := 200000 + 3 * (s : ℝ) + r
  let X : ℝ := 3 * (Nat.ceil U : ℝ) + 9 * (inputBound b : ℝ) +
    3 * (s : ℝ) + r + 20
  have hU : 1 ≤ U := one_le_uniformBound C A hC hA d b
  have hP : 1 ≤ P := one_le_pow₀
    (by have := Nat.cast_nonneg (α := ℝ) b; linarith)
  have hPU : 1 ≤ P * U := one_le_mul_of_one_le_of_one_le hP hU
  have hB : (branchBound b : ℝ) ≤ U := branchBound_le_uniformBound C A hC hA d b
  have hB1 : (1 : ℝ) ≤ branchBound b := by
    exact_mod_cast (show 1 ≤ branchBound b from branchBound_pos b)
  have hceil : (Nat.ceil U : ℝ) ≤ 2 * U := by
    have := Nat.ceil_lt_add_one (show 0 ≤ U by linarith)
    linarith
  have hbits : (inputBound b : ℝ) = 12800 * P := by
    simp only [inputBound, P, Nat.cast_mul, Nat.cast_pow, Nat.cast_add,
      Nat.cast_one, Nat.cast_ofNat]
  have hX : X + 9 ≤ K * P * U := by
    have hterm1 : 3 * (Nat.ceil U : ℝ) ≤ 6 * (P * U) := by
      nlinarith [mul_le_mul_of_nonneg_right hP (show 0 ≤ U by linarith)]
    have hterm2 : 9 * (inputBound b : ℝ) ≤ 115200 * (P * U) := by
      rw [hbits]
      nlinarith [mul_le_mul_of_nonneg_left hU (show 0 ≤ P by linarith)]
    have hterm3 : 3 * (s : ℝ) + r + 29 ≤
        (3 * (s : ℝ) + r + 29) * (P * U) := by
      exact le_mul_of_one_le_right (by positivity) hPU
    have hs : 0 ≤ (s : ℝ) := Nat.cast_nonneg _
    have hr : 0 ≤ (r : ℝ) := Nat.cast_nonneg _
    dsimp [X, K]
    nlinarith
  have hK0 : 0 ≤ K := by dsimp [K]; positivity
  have hinner : X * (branchBound b : ℝ) + 9 ≤ K * P * U ^ 2 := by
    calc
      _ ≤ (X + 9) * (branchBound b : ℝ) := by nlinarith
      _ ≤ (K * P * U) * U := mul_le_mul hX hB (by positivity)
        (mul_nonneg (mul_nonneg hK0 (by linarith)) (by linarith))
      _ = _ := by ring
  have hκ : 0 ≤ (overhead p : ℝ) := Nat.cast_nonneg _
  have h := mul_le_mul_of_nonneg_left hinner hκ
  simpa only [runtime, envelope, U, P, K, X, Nat.cast_mul, Nat.cast_add,
    Nat.cast_ofNat, mul_assoc] using h

theorem runtime_subexponential (p : Program r s l) (C A : ℝ)
    (hC : 0 ≤ C) (hA : 0 ≤ A) (d : ℕ) :
    (fun b => Real.log (runtime p C A d b : ℝ)) =o[atTop]
      (fun b : ℕ => (b : ℝ) ^ 4) := by
  let K : ℝ := (overhead p : ℝ) * (200000 + 3 * (s : ℝ) + r)
  have hK : 0 < K := mul_pos (Nat.cast_pos.mpr (overhead_pos p)) (by positivity)
  have ht : Tendsto (fun b : ℕ => (b : ℝ) ^ 4) atTop atTop := by
    simpa only [Function.comp_def, Nat.cast_pow] using
      (tendsto_natCast_atTop_atTop (R := ℝ)).comp
        (tendsto_pow_atTop (by decide : 4 ≠ 0))
  have hc : (fun _b : ℕ => Real.log K) =o[atTop]
      (fun b : ℕ => (b : ℝ) ^ 4) := by
    simpa only [Function.comp_def, Function.id_def] using
      (isLittleO_const_id_atTop (Real.log K)).comp_tendsto ht
  have hsmall := (hc.add
    (SparseSchedule.log_succ_isLittleO_cells.const_mul_left 12)).add
      ((uniformBound_subexponential C A hC d).const_mul_left 2)
  have hO : (fun b => Real.log (runtime p C A d b : ℝ)) =O[atTop]
      (fun b : ℕ => Real.log K + 12 * Real.log ((b : ℝ) + 1) +
        2 * Real.log (uniformBound C A d b)) := by
    apply IsBigO.of_norm_eventuallyLE
    filter_upwards [] with b
    have hr : (0 : ℝ) < runtime p C A d b := Nat.cast_pos.mpr (runtime_pos p C A d b)
    have hu : 0 < uniformBound C A d b :=
      lt_of_lt_of_le zero_lt_one (one_le_uniformBound C A hC hA d b)
    have hn : 0 ≤ Real.log (runtime p C A d b : ℝ) := Real.log_nonneg (by
      exact_mod_cast (show 1 ≤ runtime p C A d b from runtime_pos p C A d b))
    rw [Real.norm_eq_abs, abs_of_nonneg hn]
    calc
      _ ≤ Real.log (envelope p C A d b) :=
        Real.log_le_log hr (runtime_le_envelope p C A hC hA d b)
      _ = _ := by
        change Real.log (K * ((b : ℝ) + 1) ^ 12 * (uniformBound C A d b) ^ 2) = _
        rw [Real.log_mul (by positivity) (by positivity),
          Real.log_mul (ne_of_gt hK) (by positivity), Real.log_pow, Real.log_pow]
        norm_num
  exact hO.trans_isLittleO hsmall

/-- A single finite primitive machine has one subexponential runtime
function, uniformly over all board sizes and all query lists with the
stated genuine source-execution bounds. -/
theorem fixed_subexponential_machine (p : Program r s l) (C A : ℝ)
    (hC : 0 ≤ C) (hA : 0 ≤ A) (d : ℕ) :
    ∃ M : Computation.PrimitiveMachine, ∃ time : ℕ → ℕ,
      (∀ b, 0 < time b) ∧
      (fun b => Real.log (time b : ℝ)) =o[atTop] (fun b : ℕ => (b : ℝ) ^ 4) ∧
      ∀ b (runs : List (Run p)),
        (∀ run ∈ runs, (run.steps : ℝ) ≤ uniformBound C A d b) →
        (∀ run ∈ runs, run.word.length ≤ inputBound b) →
        runs.length ≤ branchBound b →
        M.OutputsInTime (wireWords (words runs)) (resultBit runs) (time b) :=
  ⟨machine p, runtime p C A d, runtime_pos p C A d,
    runtime_subexponential p C A hC hA d, outputsInTime p C A d⟩

end

end Sudoku.SATBatchUniformRuntime
