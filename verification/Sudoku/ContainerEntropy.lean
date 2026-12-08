import Sudoku.WeightedBinomial
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# An explicit entropy budget for width-four containers

The generating-function estimate for a partial binomial sum gives a strict
container threshold with the integer degree `(n / ell + 1)^4`. This bound
depends on the universe size, not on the number of candidate sets.
-/

namespace Sudoku.ContainerEntropy

open scoped BigOperators

/-- A partial binomial sum has the usual entropy upper bound, with the
convenient rational constant `3` in place of Euler's number. -/
theorem binomial_sum_lt (n r : ℕ) (hr : 0 < r) (hrn : r ≤ n) :
    (∑ j ∈ Finset.range (r + 1), (n.choose j : ℝ)) <
      (3 * (n : ℝ) / (r : ℝ)) ^ r := by
  have hn : 0 < n := lt_of_lt_of_le hr hrn
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hrR : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  let t : ℝ := (r : ℝ) / n
  have ht : 0 < t := div_pos hrR hnR
  have ht1 : t ≤ 1 := (div_le_one hnR).mpr (Nat.cast_le.mpr hrn)
  have hgen := WeightedBinomial.weighted_partial_sum_le n r hrn t ht.le ht1
  have hexp : (1 + t) ^ n ≤ Real.exp (r : ℝ) := by
    calc
      _ ≤ (Real.exp t) ^ n := pow_le_pow_left₀ (by positivity)
        (by simpa only [add_comm] using Real.add_one_le_exp t) n
      _ = Real.exp ((n : ℝ) * t) := (Real.exp_nat_mul t n).symm
      _ = Real.exp (r : ℝ) := by congr 1; dsimp [t]; field_simp
  have hstrict : Real.exp (r : ℝ) < (3 : ℝ) ^ r := by
    rw [show (r : ℝ) = (r : ℝ) * 1 by ring, Real.exp_nat_mul]
    exact pow_lt_pow_left₀ Real.exp_one_lt_three (Real.exp_pos 1).le (Nat.ne_of_gt hr)
  have h := hgen.trans_lt (hexp.trans_lt hstrict)
  have hpow : 0 < t ^ r := pow_pos ht _
  have hdivide := (lt_div_iff₀ hpow).mpr h
  calc
    _ < (3 : ℝ) ^ r / t ^ r := hdivide
    _ = (3 * (n : ℝ) / (r : ℝ)) ^ r := by
      rw [← div_pow]
      congr 1
      dsimp [t]
      field_simp

/-- Integer parameter supplied to the greedy container algorithm. -/
def degree (n ell : ℕ) : ℕ := (n / ell + 1) ^ 4

theorem degree_pos (n ell : ℕ) : 0 < degree n ell := by
  unfold degree
  positivity

/-- The strict small-family hypothesis for the greedy container lemma is
discharged by a concrete degree with fourth-power ratio growth. -/
theorem four_uniform_budget (n ell : ℕ) (hell : 0 < ell) (hsize : 4 * ell ≤ n) :
    (∑ j ∈ Finset.range (4 * ell + 1), n.choose j) < degree n ell ^ ell := by
  have hn : 0 < n := by omega
  have hellR : (0 : ℝ) < ell := Nat.cast_pos.mpr hell
  have hdiv : n < ell * (n / ell + 1) := by
    have hm := Nat.mod_lt n hell
    have hdecomp := Nat.mod_add_div n ell
    nlinarith
  have hdivR : (n : ℝ) < (ell : ℝ) * (n / ell + 1 : ℕ) := by exact_mod_cast hdiv
  push_cast at hdivR
  have hbase : 3 * (n : ℝ) / (4 * ell : ℕ) ≤ (n / ell + 1 : ℕ) := by
    have hnp : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < (4 * ell : ℕ))]
    push_cast
    nlinarith
  have hreal := (binomial_sum_lt n (4 * ell) (by omega) hsize).trans_le
    (pow_le_pow_left₀ (by positivity) hbase (4 * ell))
  have hpow : ((n / ell + 1 : ℕ) : ℝ) ^ (4 * ell) =
      ((degree n ell ^ ell : ℕ) : ℝ) := by
    simp only [degree, Nat.cast_pow, pow_mul]
  rw [hpow] at hreal
  exact_mod_cast hreal

/-- The exact integer container size has the expected cubic ratio loss. -/
theorem container_size_le (n ell : ℕ) (hell : 0 < ell) (helln : ell ≤ n) :
    ((2 * ell * degree n ell : ℕ) : ℝ) ≤
      32 * (n : ℝ) * ((n : ℝ) / ell) ^ 3 := by
  have hellR : (0 : ℝ) < ell := Nat.cast_pos.mpr hell
  have hquot : ((n / ell : ℕ) : ℝ) ≤ (n : ℝ) / ell := by
    rw [le_div_iff₀ hellR]
    exact_mod_cast Nat.div_mul_le_self n ell
  have hratio : 1 ≤ (n : ℝ) / ell := (le_div_iff₀ hellR).mpr
    (by simpa only [one_mul] using (Nat.cast_le.mpr helln : (ell : ℝ) ≤ n))
  have hbase : ((n / ell + 1 : ℕ) : ℝ) ≤ 2 * ((n : ℝ) / ell) := by
    push_cast
    linarith
  have hdeg : ((degree n ell : ℕ) : ℝ) ≤ (2 * ((n : ℝ) / ell)) ^ 4 := by
    simpa only [degree, Nat.cast_pow] using pow_le_pow_left₀ (by positivity) hbase 4
  calc
    _ = 2 * (ell : ℝ) * (degree n ell : ℝ) := by push_cast; rfl
    _ ≤ 2 * (ell : ℝ) * (2 * ((n : ℝ) / ell)) ^ 4 :=
      mul_le_mul_of_nonneg_left hdeg (by positivity)
    _ = _ := by field_simp; ring

/-- The fingerprint count has logarithmic cost proportional to `ell`
times the logarithm of the universe-to-fingerprint ratio. -/
theorem fingerprint_log_le (n ell : ℕ) (hell : 0 < ell) :
    Real.log ((degree n ell ^ ell : ℕ) : ℝ) ≤
      4 * (ell : ℝ) * Real.log ((n : ℝ) / ell + 1) := by
  have hellR : (0 : ℝ) < ell := Nat.cast_pos.mpr hell
  have hquot : ((n / ell : ℕ) : ℝ) ≤ (n : ℝ) / ell := by
    rw [le_div_iff₀ hellR]
    exact_mod_cast Nat.div_mul_le_self n ell
  have hlog : Real.log ((n / ell + 1 : ℕ) : ℝ) ≤
      Real.log ((n : ℝ) / ell + 1) := by
    apply Real.log_le_log (by positivity)
    push_cast
    linarith
  simp only [degree, Nat.cast_pow, Real.log_pow]
  calc
    _ ≤ (ell : ℝ) * (4 * Real.log ((n : ℝ) / ell + 1)) := by
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg ell)
      exact mul_le_mul_of_nonneg_left hlog (by norm_num)
    _ = _ := by ring

end Sudoku.ContainerEntropy
