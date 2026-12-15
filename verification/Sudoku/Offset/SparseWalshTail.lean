import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Bound the sum of the signed degrees in a selected set of packet slots.
A packet contains every sign configuration once and the bound permits
any number of such packets with coordinate weights. -/
namespace Sudoku.Frontier.SparseWalshTail
open Finset Real
noncomputable section

variable {A I P : Type*} [Fintype A] [Fintype I] [Fintype P]

/-- The sharp subgaussian estimate for a subset, including variance zero. -/
theorem sparse (f : A → ℝ) (s : Finset A) (V : ℝ) (hv : 0 ≤ V)
    (mgf : ∀ t : ℝ, ∑ x, exp (t * f x) ≤ Fintype.card A * exp (t^2 * V / 2)) :
    ∑ x ∈ s, f x ≤ s.card * √(2 * V * log ((Fintype.card A : ℝ) / s.card)) := by
  rcases s.eq_empty_or_nonempty with h | h
  · simp [h]
  have hn : 0 < (s.card : ℝ) := by exact_mod_cast card_pos.mpr h
  have hm : 0 < (Fintype.card A : ℝ) := hn.trans_le (by exact_mod_cast card_le_univ s)
  let μ := (∑ x ∈ s, f x) / s.card
  have hsum : (∑ x ∈ s, f x) = s.card * μ := (mul_div_cancel₀ _ hn.ne').symm
  rw [hsum]
  refine mul_le_mul_of_nonneg_left ?_ hn.le
  by_cases hμ : μ ≤ 0
  · exact hμ.trans (sqrt_nonneg _)
  have hpos : 0 < μ := lt_of_not_ge hμ
  have ch (t : ℝ) : t * μ - t^2 * V / 2 ≤ log ((Fintype.card A : ℝ) / s.card) := by
    have hj : (s.card : ℝ) ≤ ∑ x ∈ s, exp (t * f x - t * μ) := by
      refine le_trans (b := ∑ x ∈ s, (t * f x - t * μ + 1)) ?_
        (sum_le_sum fun x _ => add_one_le_exp _)
      rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, hsum, sum_const, sum_const]
      simp only [nsmul_eq_mul]
      exact le_of_eq (by ring)
    have hj' : (s.card : ℝ) * exp (t * μ) ≤ Fintype.card A * exp (t^2 * V / 2) := by
      refine le_trans ?_ ((sum_le_univ_sum_of_nonneg (s := s)
        (f := fun x => exp (t * f x)) fun x => (exp_pos _).le).trans (mgf t))
      simp_rw [exp_sub, div_eq_mul_inv] at hj
      rw [← sum_mul, ← div_eq_mul_inv] at hj
      exact (le_div_iff₀ (exp_pos _)).mp hj
    apply (le_log_iff_exp_le (div_pos hm hn)).mpr
    rw [exp_sub, div_le_div_iff₀ (exp_pos _) hn, mul_comm]
    exact hj'
  rcases hv.eq_or_lt with h0 | hposV
  · have c := ch (log ((Fintype.card A : ℝ) / s.card) / μ + 1)
    rw [← h0, mul_zero, zero_div, sub_zero, add_mul, div_mul_cancel₀ _ hpos.ne'] at c
    linarith
  · apply le_sqrt_of_sq_le
    have c := ch (μ / V)
    rw [show μ / V * μ - (μ / V)^2 * V / 2 = μ^2 / (2*V) by field_simp; ring] at c
    rw [mul_comm (2 * V)]
    exact (div_le_iff₀ (by positivity : 0 < 2 * V)).mp c

variable [DecidableEq I]

def score (w : I → ℝ) (a : I → Bool) := ∑ i, if a i then w i else -(w i)

/-- A full packet of orientations has the expected exponential moments. -/
theorem cube (w : I → ℝ) (t : ℝ) :
    ∑ a, exp (t * score w a) ≤
      Fintype.card (I → Bool) * exp (t^2 * (∑ i, w i ^ 2) / 2) := by
  classical
  let g (i : I) (b : Bool) := exp (t * (if b then w i else -(w i)))
  have factor (i : I) : ∑ b, g i b ≤ 2 * exp ((t*w i)^2/2) := by
    rw [Fintype.sum_bool]
    simp only [g, Bool.false_eq_true, ↓reduceIte, mul_neg]
    have c := cosh_le_exp_half_sq (t*w i)
    rw [cosh_eq] at c
    linarith
  calc
    _ = ∑ a : I → Bool, ∏ i, g i (a i) := by
      apply sum_congr rfl
      intro a _
      rw [score, mul_sum, exp_sum]
    _ = ∏ i, ∑ b, g i b := (Fintype.prod_sum g).symm
    _ ≤ ∏ i, (2 * exp ((t*w i)^2/2)) :=
      prod_le_prod₀ (fun _ _ => sum_nonneg fun _ _ => (exp_pos _).le) (fun i _ => factor i)
    _ = _ := by
      rw [prod_mul_distrib, prod_const, card_univ, ← exp_sum, Fintype.card_fun,
        Fintype.card_bool, Nat.cast_pow, Nat.cast_ofNat]
      congr 2
      simp only [mul_pow, div_eq_mul_inv, ← sum_mul, ← mul_sum]

/-- The subset may cut across different copies of the sign cube. -/
theorem packets (w : I → ℝ) (s : Finset (P × (I → Bool))) :
    ∑ x ∈ s, score w x.2 ≤ s.card *
      √(2 * (∑ i, w i ^ 2) * log ((Fintype.card (P × (I → Bool)) : ℝ) / s.card)) := by
  apply sparse (fun x : P × (I → Bool) => score w x.2) s (∑ i, w i ^ 2) (sum_nonneg fun _ _ => sq_nonneg _)
  intro t
  rw [Fintype.sum_prod_type]
  dsimp only
  rw [sum_const, card_univ, nsmul_eq_mul, Fintype.card_prod,
    Nat.cast_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (cube w t) (by positivity)

theorem unweighted (s : Finset (P × (I → Bool))) :
    ∑ x ∈ s, (∑ i, if x.2 i then (1:ℝ) else -1) ≤ s.card *
      √(2 * Fintype.card I * log ((Fintype.card (P × (I → Bool)) : ℝ) / s.card)) := by
  simpa [score] using packets (fun _ : I => (1:ℝ)) s

end
end Sudoku.Frontier.SparseWalshTail
