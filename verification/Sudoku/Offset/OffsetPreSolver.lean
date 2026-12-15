import Sudoku.Offset.OffsetPreFast
import Sudoku.Offset.OffsetBackend

/-! Reduce the complete primitive-machine theorem to one uniform program
on bounded-degree masks. Below the explicit cutoff the forward tester
runs exhaustive search. The degree reduction prepares, tests and combines every
branch on a single finite program. -/
namespace Sudoku.Frontier.OffsetPre

open Filter Asymptotics NativeAlgebra OAI.Algorithms.SubexponentialSAT
open Offset SimplexSweep
open SimplexRate (target)
open NativeSudokuDecision (answer)

variable {good : ℕ → Prop} {T : ℕ → ℕ}

theorem side_budget : Budget target id := by
  apply IsBigO.of_norm_eventuallyLE
  filter_upwards [OffsetFinal.lower] with b h
  have hx : 0 ≤ Real.log ((b:ℝ)+1) := Real.log_nonneg (le_add_of_nonneg_left (Nat.cast_nonneg _))
  simpa only [id_eq,Real.norm_of_nonneg hx] using h.2

theorem tree_budget : Budget target treeCap := by
  have rate : Budget target work := SimplexSweepSharp.rate
  apply rate.mono
  exact Eventually.of_forall fun b =>
    (Nat.le_mul_of_pos_left _ (pow_pos (degree_pos _) _)).trans (count_le_work b)

def padded (T : ℕ → ℕ) (b : ℕ) := T b + b + treeCap b

theorem padded_budget (budget : Budget target T) : Budget target (padded T) :=
  (budget.add side_budget).add tree_budget

theorem padded_side (T : ℕ → ℕ) (b : ℕ) : b ≤ padded T b :=
  (Nat.le_add_left _ _).trans (Nat.le_add_right _ _)

theorem padded_tree (T : ℕ → ℕ) (b : ℕ) : treeCap b ≤ padded T b := Nat.le_add_left _ _

def large (good : ℕ → Prop) (b : ℕ) := good b ∧ scheduled b

theorem padded_leaf
    (leaf : Fast (fun r : Sparse good => T r.val.1) (fun r => r.val.2)
      (fun r => [answer r.val.1 r.val.2])) :
    Fast (fun r : Sparse (large good) => padded T r.val.1) (fun r => r.val.2)
      (fun r => [answer r.val.1 r.val.2]) := by
  let drop := fun r : Sparse (large good) => (⟨r.val,r.property.1.1,r.property.2⟩ : Sparse good)
  have small : Small (fun r : Sparse (large good) => padded T r.val.1)
      (fun r => T r.val.1) := (Small.base _).mono fun _ =>
    (Nat.le_add_right _ _).trans (Nat.le_add_right _ _)
  obtain ⟨h,p,n,hn,run⟩ := leaf.reindex drop
  exact ⟨small.trans h,p,n,small.trans hn,run⟩

/-- Only a program on bounded-degree masks remains. It receives the word
alone, with neither board metadata nor precomputed layout data. -/
theorem solver (fromCutoff : ∀ b, cutoff ≤ b → good b) (budget : Budget target T)
    (leaf : Fast (fun r : Sparse good => T r.val.1) (fun r => r.val.2)
      (fun r => [answer r.val.1 r.val.2])) : OffsetBackend.Verified :=
  OffsetBackend.solver (good := large good)
    (fun b h => ⟨fromCutoff b h, cutoff_scheduled b h⟩) (padded_budget budget)
    (branches (fun _ h => h.2) (padded_side T) (padded_tree T) (padded_leaf leaf))

end Sudoku.Frontier.OffsetPre
