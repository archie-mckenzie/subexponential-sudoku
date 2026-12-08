import Sudoku.SparseSchedule

/-!
# The bit recovery controller's numerical runtime bound

The controller performs at most `b ^ 6 + 1` decision calls. Its concrete
source bound also charges copying its context and retained-family word.
This file closes that bound under the primitive compiler's fixed overhead.
The decision execution and context-length bounds are the two explicit
inputs; no cost is assigned to an unverified implementation here.
-/

namespace Sudoku.RecoveryProgramRuntime

open Filter Asymptotics
open scoped Topology

/-- The logarithm of a natural cost, including zero, is negligible in the
number `b ^ 4` of Sudoku cells. -/
def LogSubexponential (f : ℕ → ℕ) : Prop :=
  (fun b => Real.log ((f b : ℝ) + 1)) =o[atTop]
    (fun b : ℕ => (b : ℝ) ^ 4)

theorem LogSubexponential.const (c : ℕ) :
    LogSubexponential (fun _ => c) := by
  have ht : Tendsto (fun b : ℕ => (b : ℝ) ^ 4) atTop atTop := by
    simpa only [Function.comp_def, Nat.cast_pow] using
      (tendsto_natCast_atTop_atTop (R := ℝ)).comp
        (tendsto_pow_atTop (by decide : 4 ≠ 0))
  simpa only [LogSubexponential, Function.comp_def, Function.id_def] using
    (isLittleO_const_id_atTop (Real.log ((c : ℝ) + 1))).comp_tendsto ht

theorem LogSubexponential.input : LogSubexponential id :=
  SparseSchedule.log_succ_isLittleO_cells

theorem log_add_le (a c : ℕ) :
    Real.log (((a + c : ℕ) : ℝ) + 1) ≤
      Real.log ((a : ℝ) + 1) + Real.log ((c : ℝ) + 1) := by
  calc
    _ ≤ Real.log (((a : ℝ) + 1) * ((c : ℝ) + 1)) := by
      apply Real.log_le_log (by positivity)
      push_cast
      nlinarith [Nat.cast_nonneg (α := ℝ) a, Nat.cast_nonneg (α := ℝ) c,
        mul_nonneg (Nat.cast_nonneg (α := ℝ) a) (Nat.cast_nonneg (α := ℝ) c)]
    _ = _ := Real.log_mul (by positivity) (by positivity)

theorem log_mul_le (a c : ℕ) :
    Real.log (((a * c : ℕ) : ℝ) + 1) ≤
      Real.log ((a : ℝ) + 1) + Real.log ((c : ℝ) + 1) := by
  calc
    _ ≤ Real.log (((a : ℝ) + 1) * ((c : ℝ) + 1)) := by
      apply Real.log_le_log (by positivity)
      push_cast
      nlinarith [Nat.cast_nonneg (α := ℝ) a, Nat.cast_nonneg (α := ℝ) c]
    _ = _ := Real.log_mul (by positivity) (by positivity)

theorem LogSubexponential.add {f g : ℕ → ℕ}
    (hf : LogSubexponential f) (hg : LogSubexponential g) :
    LogSubexponential (fun b => f b + g b) := by
  apply IsBigO.trans_isLittleO _ (Asymptotics.IsLittleO.add hf hg)
  apply IsBigO.of_norm_eventuallyLE
  filter_upwards [] with b
  have hnonneg : 0 ≤ Real.log (((f b + g b : ℕ) : ℝ) + 1) :=
    Real.log_nonneg (by have := Nat.cast_nonneg (α := ℝ) (f b + g b); linarith)
  rw [Real.norm_eq_abs, abs_of_nonneg hnonneg]
  exact log_add_le _ _

theorem LogSubexponential.mul {f g : ℕ → ℕ}
    (hf : LogSubexponential f) (hg : LogSubexponential g) :
    LogSubexponential (fun b => f b * g b) := by
  apply IsBigO.trans_isLittleO _ (Asymptotics.IsLittleO.add hf hg)
  apply IsBigO.of_norm_eventuallyLE
  filter_upwards [] with b
  have hnonneg : 0 ≤ Real.log (((f b * g b : ℕ) : ℝ) + 1) :=
    Real.log_nonneg (by have := Nat.cast_nonneg (α := ℝ) (f b * g b); linarith)
  rw [Real.norm_eq_abs, abs_of_nonneg hnonneg]
  exact log_mul_le _ _

theorem LogSubexponential.pow {f : ℕ → ℕ}
    (hf : LogSubexponential f) (n : ℕ) :
    LogSubexponential (fun b => f b ^ n) := by
  induction n with
  | zero => simpa using LogSubexponential.const 1
  | succ n ih => simpa only [pow_succ] using ih.mul hf

/-- Eventual upper bounds transfer to actual measured costs. -/
theorem LogSubexponential.mono {f g : ℕ → ℕ}
    (hg : LogSubexponential g) (hfg : ∀ᶠ b in atTop, f b ≤ g b) :
    LogSubexponential f := by
  apply IsBigO.trans_isLittleO _ hg
  apply IsBigO.of_norm_eventuallyLE
  filter_upwards [hfg] with b hb
  have hf : 0 ≤ Real.log ((f b : ℝ) + 1) :=
    Real.log_nonneg (by have := Nat.cast_nonneg (α := ℝ) (f b); linarith)
  rw [Real.norm_eq_abs, abs_of_nonneg hf]
  exact Real.log_le_log (by positivity) (by exact_mod_cast Nat.add_le_add_right hb 1)

/-- Primitive overhead times the concrete recovery source allowance, with
the entry instruction included. `s` and `r` are fixed decision-program sizes. -/
def runtime (κ s r : ℕ) (T L : ℕ → ℕ) (b : ℕ) : ℕ :=
  κ * ((b ^ 6 + 1) *
    (3 * T b + 30 * (L b + b ^ 6 + 1) + 3 * s + r + 80) + 1)

/-- Substitute the original board's candidate bound and uniform bounds for
the actual decision trace and serialized context. -/
theorem sourceBound_le_runtime (κ s r : ℕ) (T L : ℕ → ℕ)
    (b m t contextBits : ℕ) (hm : m ≤ b ^ 6)
    (ht : t ≤ T b) (hL : contextBits ≤ L b) :
    κ * ((m + 1) *
      (3 * t + 30 * (contextBits + m + 1) + 3 * s + r + 80) + 1) ≤
        runtime κ s r T L b := by
  unfold runtime
  apply Nat.mul_le_mul_left
  apply Nat.add_le_add_right
  apply Nat.mul_le_mul (Nat.add_le_add_right hm 1)
  omega

/-- Uniform subexponential decision and context bounds remain
subexponential after every recovery call and all controller work. -/
theorem runtime_subexponential (κ s r : ℕ) (T L : ℕ → ℕ)
    (hT : (fun b => Real.log ((T b : ℝ) + 1)) =o[atTop]
      (fun b : ℕ => (b : ℝ) ^ 4))
    (hL : (fun b => Real.log ((L b : ℝ) + 1)) =o[atTop]
      (fun b : ℕ => (b : ℝ) ^ 4)) :
    (fun b => Real.log ((runtime κ s r T L b : ℝ) + 1)) =o[atTop]
      (fun b : ℕ => (b : ℝ) ^ 4) := by
  have hT' : LogSubexponential T := hT
  have hL' : LogSubexponential L := hL
  have hb : LogSubexponential (fun b : ℕ => b ^ 6) :=
    LogSubexponential.input.pow 6
  have hc := LogSubexponential.const
  have hcontext := (hL'.add hb).add (hc 1)
  have hcall := (((((hc 3).mul hT').add ((hc 30).mul hcontext)).add
    (hc (3 * s))).add (hc r)).add (hc 80)
  exact (hc κ).mul (((hb.add (hc 1)).mul hcall).add (hc 1))

/-- Apply the numerical closure only after an execution proof supplies
the recovery controller's actual bound. -/
theorem steps_subexponential (κ s r : ℕ) (T L steps : ℕ → ℕ)
    (hT : LogSubexponential T) (hL : LogSubexponential L)
    (hsteps : ∀ᶠ b in atTop, steps b ≤ runtime κ s r T L b) :
    (fun b => Real.log ((steps b : ℝ) + 1)) =o[atTop]
      (fun b : ℕ => (b : ℝ) ^ 4) :=
  (show LogSubexponential (runtime κ s r T L) from
    runtime_subexponential κ s r T L hT hL).mono hsteps

end Sudoku.RecoveryProgramRuntime
