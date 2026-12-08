import Sudoku.SudokuSolverPipeline

/-!
Logarithmic cost bounds for the complete primitive pipeline. The comparison
function can be selected from a concrete sparsification schedule. Fixed sums,
products and powers preserve that same comparison function, including copying,
serialization and the polynomial number of recovery queries.
-/

namespace Sudoku.Frontier.NativeAlgebra

open Filter Asymptotics
open OAI.Algorithms.SubexponentialSAT

/-- A zero-safe bound on the logarithm of a natural instruction count. -/
def Budget (G : ℕ → ℝ) (T : ℕ → ℕ) : Prop :=
  (fun b => Real.log ((T b : ℝ) + 1)) =O[atTop] G

variable {G : ℕ → ℝ} {S T : ℕ → ℕ}

theorem Budget.const (hone : (fun _ : ℕ => (1 : ℝ)) =O[atTop] G) (c : ℕ) :
    Budget G (fun _ => c) := by
  simpa only [Budget, mul_one] using hone.const_mul_left (Real.log ((c : ℝ) + 1))

private theorem log_nonneg (n : ℕ) : 0 ≤ Real.log ((n : ℝ) + 1) := by
  apply Real.log_nonneg
  linarith [Nat.cast_nonneg (α := ℝ) n]

theorem Budget.add (hS : Budget G S) (hT : Budget G T) :
    Budget G (fun b => S b + T b) := by
  apply IsBigO.trans _ (Asymptotics.IsBigO.add hS hT)
  apply IsBigO.of_norm_eventuallyLE
  filter_upwards [] with b
  rw [Real.norm_eq_abs, abs_of_nonneg (log_nonneg _)]
  exact RecoveryProgramRuntime.log_add_le _ _

theorem Budget.mul (hS : Budget G S) (hT : Budget G T) :
    Budget G (fun b => S b * T b) := by
  apply IsBigO.trans _ (Asymptotics.IsBigO.add hS hT)
  apply IsBigO.of_norm_eventuallyLE
  filter_upwards [] with b
  rw [Real.norm_eq_abs, abs_of_nonneg (log_nonneg _)]
  exact RecoveryProgramRuntime.log_mul_le _ _

theorem Budget.pow (hT : Budget G T) (n : ℕ) (hn : n ≠ 0 := by decide) :
    Budget G (fun b => T b ^ n) := by
  cases n with
  | zero => exact (hn rfl).elim
  | succ n =>
    induction n with
    | zero => simpa using hT
    | succ n ih =>
      simpa only [pow_succ] using (ih (Nat.succ_ne_zero _)).mul hT

theorem Budget.pow_all (hT : Budget G T)
    (hone : (fun _ : ℕ => (1 : ℝ)) =O[atTop] G) (n : ℕ) :
    Budget G (fun b => T b ^ n) := by
  by_cases hn : n = 0
  · subst n
    simpa using Budget.const hone 1
  · exact hT.pow n hn

theorem Budget.mono (hT : Budget G T) (hle : ∀ᶠ b in atTop, S b ≤ T b) :
    Budget G S := by
  apply IsBigO.trans _ hT
  apply IsBigO.of_norm_eventuallyLE
  filter_upwards [hle] with b hb
  rw [Real.norm_eq_abs, abs_of_nonneg (log_nonneg _)]
  exact Real.log_le_log (by positivity) (by exact_mod_cast Nat.add_le_add_right hb 1)

open SudokuSolverPipeline

/-- The runtime of the board-input, solution-output machine inherits a decision
cost envelope which dominates constants and logarithmic input costs. -/
theorem pipeline {r s l : ℕ} (p : BitProgram.Program r s l)
    (hone : (fun _ : ℕ => (1 : ℝ)) =O[atTop] G) (hbase : Budget G id)
    (hT : Budget G T) : Budget G (SudokuSolverPipeline.runtime p T) := by
  have hc := Budget.const hone
  have hb := hbase.pow 6
  have hin : Budget G inputBound := (hbase.add (hc 2)).add
    ((((hc 2).mul (hbase.pow 2)).add (hc 4)).mul (hbase.pow 4))
  have hp : Budget G preparationBound :=
    (hc 2000000).mul ((hbase.add (hc 1)).pow 20)
  have hl : Budget G contextBound := by
    apply (((hc 2).mul hp).add (hc 3)).mono
    apply Filter.Eventually.of_forall
    intro b
    have h := SudokuRecoveryInputProgram.sourceBudget_le b
    dsimp [contextBound, preparationBound]
    unfold SudokuRecoveryInputProgram.sourceBudget at h
    omega
  have hctx := (hl.add hb).add (hc 1)
  have hcall := (((((hc 3).mul hT).add ((hc 30).mul hctx)).add
    (hc (3 * s))).add (hc r)).add (hc 80)
  have hrec : Budget G (recoveryBound p T) :=
    (hc 1).mul (((hb.add (hc 1)).mul hcall).add (hc 1))
  exact (hc 7).mul ((((((hc 10).mul hp).add ((hc 9).mul hin)).add
    (hc (3 * 43))).add (hc 8)).add hrec |>.add (hc 6))

end Sudoku.Frontier.NativeAlgebra
