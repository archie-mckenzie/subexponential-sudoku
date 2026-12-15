import Sudoku.Offset.SimplexRateStep
import Sudoku.Offset.SimplexRateTree
import Sudoku.Offset.SimplexRateAsymptotic
import Sudoku.Offset.SimplexSizeBoard

/-! The complete bound for the interpolation-tree recurrence, and its
little-o comparison using the integer schedule of the raw board. -/
namespace Sudoku.Frontier.SimplexRate
open Finset SimplexSize SplitInheritance Filter Asymptotics
noncomputable section

variable {C k N s b₀ : ℕ} {E L : ℕ → ℕ}

theorem half (a : ℕ) : 2 * H C k (a / 2) ≤ H C k a := by
  unfold H
  rw [← mul_assoc, mul_comm 2, mul_assoc, Nat.div_div_eq_div_mul, mul_comm 2 (2^k),
    ← Nat.div_div_eq_div_mul]
  exact Nat.mul_le_mul_left _ (Nat.mul_div_le _ _)

theorem order_partial (d : ℕ) (hd : d ≤ depth k) :
    (∑ i ∈ range d, order C k N i) ≤ 2 * H C k (N / 2^(depth k - d)) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [sum_range_succ]
    specialize ih (by omega)
    rw [show depth k - d = (depth k - (d+1))+1 by omega, pow_succ, ← Nat.div_div_eq_div_mul] at ih
    have h : (∑ i ∈ range d, order C k N i) ≤ order C k N d := ih.trans (half _)
    change _ ≤ 2 * order C k N d
    omega

theorem orders : (∑ i ∈ range (depth k), order C k N i) ≤ 2 * H C k N := by
  simpa using order_partial (N := N) (k := k) (C := C) (depth k) le_rfl

theorem depth_le : depth k + 1 ≤ 2^(k.log2+4) := by
  have hi : k < 2^(k.log2+1) := Nat.lt_log2_self
  rw [show k.log2+4 = k.log2+1+3 by omega, pow_add _ (k.log2+1)]
  unfold depth
  omega

theorem closed (hc : 1 ≤ C) (hk : 1 ≤ k) (hn : 2^(8*k) ≤ N)
    (he : ∀ s < depth k, E s ≤ order C k N s*k^C)
    (hl : ∀ s < depth k, L s ≤ 4*m k N s) :
    allowance C k N b₀ E L (depth k) 0 ≤ 2^bits C k N b₀ := by
  let f (s : ℕ) := nodeBits C k (order C k N s)
  have h : ∀ s < depth k, branch C k N E L s + 1 ≤ 2^f s :=
    fun s hs => choices_le hc hk (size_ge hn) (he s hs) (hl s hs)
  refine (binary (branch C k N E L) (slots C k N) f (depth k) 0 b₀ _ h depth_le).trans ?_
  refine Nat.pow_le_pow_right (by decide) ?_
  simp only [f, nodeBits, births, slots, ← mul_sum, bits, zero_add]
  rw [add_assoc b₀]
  apply Nat.add_le_add_left
  rw [← mul_assoc (k.log2+4), ← add_mul]
  refine le_trans (Nat.mul_le_mul_left _ orders) ?_
  rw [← mul_assoc]
  apply Nat.mul_le_mul_right
  nlinarith

theorem tree (T : ℕ → ℕ → ℕ)
    (hc : 1 ≤ C) (hk : 1 ≤ k) (hn : 2^(8*k) ≤ N)
    (he : ∀ s < depth k, E s ≤ order C k N s*k^C)
    (hl : ∀ s < depth k, L s ≤ 4*m k N s)
    (h₀ : ∀ n, T 0 n ≤ 2^b₀)
    (hs : ∀ s < depth k, ∀ n, T (s+1) n ≤
      branch C k N E L s * (∑ S ∈ (range (n + slots C k N s)).powerset,
        T s S.card) + 2^b₀) :
    T (depth k) 0 ≤ 2^bits C k N b₀ :=
  (recurrence T h₀ hs (depth k) le_rfl 0).trans (closed hc hk hn he hl)

theorem compare (C k N b₀ : ℕ) :
    (bits C k N b₀ : ℝ) ≤ (b₀ : ℝ) +
    (((4*C+320)*C : ℕ) : ℝ) * (N / (2:ℝ)^k * (k.sqrt+1) * (k.log2+1)) := by
  have h : ((N / 2^k : ℕ) : ℝ) ≤ (N : ℝ) / (2:ℝ)^k := by
    rw [le_div_iff₀ (by positivity)]
    exact_mod_cast Nat.div_mul_le_self N (2^k)
  unfold bits H
  push_cast
  exact add_le_add le_rfl ((mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left h (by positivity))
    (show 0 ≤ (4*(C:ℝ)+320)*(k.log2+1) by positivity)).trans (le_of_eq (by ring)))

theorem closed_rate (C : ℕ) (N b₀ : ℕ → ℕ) (D : ℕ)
    (hN : ∀ᶠ b in atTop, N b ≤ D*b^4)
    (h₀ : (fun b => (b₀ b : ℝ)) =o[atTop] (fun b => CSPRate.exponent (4*b^4))) :
    (fun b => (bits C (kOf b) (N b) (b₀ b) : ℝ)) =o[atTop]
    (fun b => CSPRate.exponent (4*b^4)) := by
  have hlog : ∀ᶠ b : ℕ in atTop, 16 ≤ b.log2 := by
    filter_upwards [eventually_ge_atTop (2^16 : ℕ)] with b hb
    exact (Nat.le_log2 (by omega)).mpr hb
  have h := SimplexRateAsymptotic.rate kOf N D
    (hlog.mono fun b hb => (log_bounds hb).1)
    (hlog.mono fun b hb => (log_bounds hb).2) hN
  refine IsBigO.trans_isLittleO ?_ (h₀.add (h.const_mul_left (((4*C+320)*C : ℕ) : ℝ)))
  apply IsBigO.of_bound 1
  filter_upwards with b
  simp only [Real.norm_eq_abs, one_mul]
  rw [abs_of_nonneg (Nat.cast_nonneg _)]
  exact (compare C (kOf b) (N b) (b₀ b)).trans (le_abs_self _)

end
end Sudoku.Frontier.SimplexRate
