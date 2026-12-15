import Sudoku.Offset.CSPRate

/-! Compare a dyadic interpolation depth and its budget to the set cover
bound for all sufficiently large raw board sides. -/
namespace Sudoku.Frontier.SimplexRateAsymptotic

open Filter Asymptotics SparseSchedule

theorem grows (k : ℕ → ℕ)
    (hhi : ∀ᶠ b in atTop, b.log2 < 64 * 2^(2*k b)) :
    Tendsto k atTop atTop := by
  refine tendsto_atTop.2 fun n => ?_
  filter_upwards [hhi, eventually_ge_atTop (2^(64 * 2^(2*n)) : ℕ)] with b hb h
  by_contra! bad
  have hpow := Nat.pow_le_pow_right (by decide : 0 < 2) (show 2*k b ≤ 2*n by omega)
  have hlog := Nat.le_log_of_pow_le (by decide : 1 < 2) h
  rw [Nat.log2_eq_log_two] at hb
  omega

private theorem one_log {k : ℕ} (hk : 0 < k) :
    (k.log2 : ℝ) ≤ 2 * Real.log k := by
  have h : (2:ℝ)^k.log2 ≤ k := by exact_mod_cast Nat.log2_self_le hk.ne'
  have h' := Real.log_le_log (by positivity) h
  rw [Real.log_pow] at h'
  linarith [mul_le_mul_of_nonneg_left
    (show 1 ≤ 2 * Real.log 2 by linarith [Real.log_two_gt_d9]) (Nat.cast_nonneg (α := ℝ) k.log2)]

theorem log_bounds {b k : ℕ} (hb : 0 < b)
    (lo : 16 * 2^(2*k) ≤ b.log2) (hi : b.log2 < 64 * 2^(2*k)) :
    (k:ℝ) ≤ Real.log (logSize (4*b^4)) ∧
      Real.sqrt (logSize (4*b^4)) ≤ 20 * 2^k := by
  have loR : 16 * (2:ℝ)^(2*k) ≤ b.log2 := by exact_mod_cast lo
  have hiR : (b.log2 : ℝ) + 1 ≤ 64 * 2^(2*k) := by exact_mod_cast hi
  have hbR : (1:ℝ) ≤ b := by exact_mod_cast hb
  have hb4 : (1:ℝ) ≤ (b:ℝ)^4 := one_le_pow₀ hbR
  have hs : (1:ℝ) ≤ 2^(2*k) := one_le_pow₀ (by norm_num)
  unfold logSize
  push_cast
  constructor
  · have h₁ : (2:ℝ)^(2*k) ≤ Real.log b := by linarith [one_log hb]
    have h₂ := Real.log_le_log (by positivity : 0 < (b:ℝ)^4)
      (show (b:ℝ)^4 ≤ 4 * (b:ℝ)^4 + 16 by linarith)
    rw [Real.log_pow] at h₂
    norm_num at h₂
    have h₃ := Real.log_le_log (by positivity : 0 < (2:ℝ)^(2*k))
      (show (2:ℝ)^(2*k) ≤ Real.log (4*(b:ℝ)^4+16) by linarith)
    rw [Real.log_pow] at h₃
    push_cast at h₃
    linarith [mul_le_mul_of_nonneg_left
      (show 1 ≤ 2 * Real.log 2 by linarith [Real.log_two_gt_d9]) (Nat.cast_nonneg (α := ℝ) k)]
  · have h₁ := Real.log_le_log (by positivity : 0 < (b:ℝ))
      (show (b:ℝ) ≤ (2:ℝ)^(b.log2+1) by exact_mod_cast (Nat.lt_log2_self (n := b)).le)
    rw [Real.log_pow] at h₁
    push_cast at h₁
    have h₂ : Real.log b ≤ (b.log2 : ℝ) + 1 := h₁.trans
      (mul_le_of_le_one_right (by positivity) (by linarith [Real.log_two_lt_d9]))
    have h₃ := Real.log_le_log (by positivity : 0 < 4*(b:ℝ)^4+16)
      (show 4*(b:ℝ)^4+16 ≤ 20*(b:ℝ)^4 by linarith)
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow] at h₃
    norm_num at h₃
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    rw [mul_pow, ← pow_mul, mul_comm k]
    linarith [Real.log_le_sub_one_of_pos (show 0 < (20:ℝ) by norm_num)]

theorem charge :
    (fun k : ℕ => ((k.sqrt:ℝ)+1) * ((k.log2:ℝ)+1)) =o[atTop] (fun k => (k:ℝ)) := by
  apply isLittleO_iff.2
  intro c hc
  have little := (isLittleO_log_rpow_atTop (r := 1/2) (by norm_num)).comp_tendsto
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have grows_log := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [little.def (show 0 < c / 6 by positivity), grows_log.eventually
    (eventually_ge_atTop (1:ℝ)), eventually_ge_atTop (1:ℕ)] with k tiny lg hk
  change (1:ℝ) ≤ Real.log k at lg
  change ‖Real.log k‖ ≤ c / 6 * ‖(k:ℝ)^(1/(2:ℝ))‖ at tiny
  rw [← Real.sqrt_eq_rpow, Real.norm_of_nonneg (by linarith),
    Real.norm_of_nonneg (by positivity)] at tiny
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  have hs : (k.sqrt:ℝ) ≤ Real.sqrt k := by
    rw [Real.le_sqrt (by positivity) (by positivity)]
    exact_mod_cast Nat.sqrt_le' k
  have hone : (1:ℝ) ≤ Real.sqrt k := by
    rw [Real.le_sqrt (by norm_num) (by positivity), one_pow]
    exact_mod_cast hk
  calc
    _ ≤ 2 * Real.sqrt k * (3 * (c/6 * Real.sqrt k)) :=
      mul_le_mul (by linarith) (by linarith [one_log hk]) (by positivity) (by positivity)
    _ = c * (Real.sqrt k)^2 := by ring
    _ = c * k := by rw [Real.sq_sqrt (by positivity)]


/-- A padded board with a bounded size multiplier pays
a strictly smaller exponent than the translated benchmark. -/
theorem rate (k M : ℕ → ℕ) (C : ℕ)
    (hlo : ∀ᶠ b in atTop, 16 * 2^(2*k b) ≤ b.log2)
    (hhi : ∀ᶠ b in atTop, b.log2 < 64 * 2^(2*k b))
    (hm : ∀ᶠ b in atTop, M b ≤ C * b^4) :
    (fun b => (M b : ℝ) / 2^(k b) * (((k b).sqrt : ℝ)+1) * (((k b).log2 : ℝ)+1))
      =o[atTop] (fun b => CSPRate.exponent (4*b^4)) := by
  apply isLittleO_iff.2
  intro c hc
  have little := charge.comp_tendsto (grows k hhi)
  filter_upwards [hlo, hhi, hm, eventually_gt_atTop (0:ℕ),
    little.def (show 0 < c / (5 * ((C:ℝ)+1)) by positivity)] with b lo hi m hb tiny
  simp only [Function.comp_apply, Real.norm_of_nonneg (Nat.cast_nonneg _)] at tiny
  rw [Real.norm_of_nonneg (by positivity)] at tiny
  obtain ⟨ha,hz⟩ := log_bounds hb lo hi
  have hn : 0 < logSize (4*b^4) := Real.log_pos
    (by have := Nat.cast_nonneg (α := ℝ) (4*b^4); linarith)
  have mm : (M b : ℝ) ≤ ((C:ℝ)+1)*(b:ℝ)^4 :=
    (show (M b : ℝ) ≤ C * (b:ℝ)^4 by exact_mod_cast m).trans
      (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
  rw [Real.norm_of_nonneg (by positivity), mul_assoc]
  apply le_trans _ (mul_le_mul_of_nonneg_left (le_abs_self _) hc.le)
  unfold CSPRate.exponent
  push_cast
  calc
    _ ≤ (((C:ℝ)+1)*(b:ℝ)^4 / 2^(k b)) * (c / (5 * ((C:ℝ)+1)) * (k b:ℝ)) :=
      mul_le_mul (div_le_div_of_nonneg_right mm (by positivity)) tiny
        (by positivity) (by positivity)
    _ = c * (4*(b:ℝ)^4 * ((k b:ℝ) / (20*2^(k b)))) := by field_simp; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (div_le_div₀ ((Nat.cast_nonneg (k b)).trans ha) ha (Real.sqrt_pos_of_pos hn) hz)
        (by positivity)) hc.le

end Sudoku.Frontier.SimplexRateAsymptotic
