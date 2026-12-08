import Sudoku.Digits.Bounds.NativeAlgebra
import Sudoku.Digits.LeafRateDigits
import Sudoku.UniformRecoveryRuntime

/-! Quantitative closure of polynomial work and the fixed-width digit SAT
charge at the chosen logarithmic saving. The universe has four requirements
per Sudoku cell. -/
namespace Sudoku.Frontier.DigitRecoveryRate

open Filter Asymptotics SparseSchedule UniformRecoveryRuntime NativeAlgebra
open scoped Topology

noncomputable def G (γ : ℝ) (b : ℕ) : ℝ :=
  (universeSize b : ℝ) / (logSize (universeSize b)) ^ γ

theorem G_nonneg (γ : ℝ) (b : ℕ) : 0 ≤ G γ b := by
  unfold G
  exact div_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg
    (OAI.Algorithms.SubexponentialSAT.SqrtLog.Statement.log_shift_pos _).le _)

private theorem eventually_log_le (γ : ℝ) (hγ : γ < 1/2) :
    ∀ᶠ n : ℕ in atTop, logSize n ≤ (n : ℝ) / (logSize n)^γ := by
  filter_upwards [(polylog_div_size_tendsto_zero 2).eventually_lt_const zero_lt_one,
    logSize_tendsto_atTop.eventually_ge_atTop 1, eventually_gt_atTop (0 : ℕ)]
    with n hn hL hp
  have hn' : 0 < (n:ℝ) := Nat.cast_pos.mpr hp
  have h2 := ((div_lt_one hn').mp hn).le
  have hpow : (logSize n)^γ ≤ logSize n := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le hL (show γ ≤ 1 by linarith)
  rw [le_div_iff₀ (Real.rpow_pos_of_pos (by linarith) _)]
  exact (mul_le_mul_of_nonneg_left hpow (by linarith)).trans (by simpa [pow_two] using h2)

theorem eventually_one_input (γ : ℝ) (hγ : γ < 1/2) :
    ∀ᶠ b : ℕ in atTop, 1 ≤ G γ b ∧ Real.log ((b:ℝ)+1) ≤ G γ b := by
  filter_upwards [universeSize_tendsto.eventually (eventually_log_le γ hγ),
    (logSize_tendsto_atTop.comp universeSize_tendsto).eventually_ge_atTop 1] with b hg hL
  have hb : b ≤ universeSize b := by
    have := Nat.le_self_pow (by decide : 4 ≠ 0) b
    unfold universeSize
    omega
  refine ⟨hL.trans hg, (Real.log_le_log (by positivity) ?_).trans hg⟩
  change (b : ℝ) + 1 ≤ (universeSize b : ℝ) + 16
  have := Nat.cast_le (α := ℝ) |>.mpr hb
  linarith

theorem one_bound (γ : ℝ) (hγ : γ < 1/2) :
    (fun _ : ℕ => (1:ℝ)) =O[atTop] G γ := by
  apply IsBigO.of_norm_eventuallyLE
  filter_upwards [eventually_one_input γ hγ] with b h
  simpa only [one_mul, norm_one] using h.1

theorem input_bound (γ : ℝ) (hγ : γ < 1/2) : Budget (G γ) id := by
  apply IsBigO.of_norm_eventuallyLE
  filter_upwards [eventually_one_input γ hγ] with b h
  have hx : 0 ≤ Real.log ((b:ℝ)+1) := Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) b])
  simpa only [id_eq, Real.norm_eq_abs, abs_of_nonneg hx] using h.2

theorem G_mono {γ η : ℝ} (h : γ ≤ η) : G η =O[atTop] G γ := by
  apply IsBigO.of_norm_eventuallyLE
  filter_upwards [(logSize_tendsto_atTop.comp universeSize_tendsto).eventually_ge_atTop 1]
    with b hL
  rw [Real.norm_eq_abs, abs_of_nonneg (G_nonneg η b)]
  change 1 ≤ logSize (universeSize b) at hL
  change (universeSize b : ℝ) / (logSize (universeSize b))^η ≤ _
  exact div_le_div_of_nonneg_left (Nat.cast_nonneg _)
    (Real.rpow_pos_of_pos (lt_of_lt_of_le zero_lt_one hL) γ)
    (Real.rpow_le_rpow_of_exponent_le hL h)

theorem G_sublinear {η : ℝ} (hη : 0 < η) :
    G η =o[atTop] (fun b : ℕ => (b : ℝ)^4) := by
  have hr := tendsto_inv_atTop_zero.comp ((tendsto_rpow_atTop hη).comp
    (logSize_tendsto_atTop.comp universeSize_tendsto))
  have h := ((isLittleO_one_iff ℝ).mpr hr).mul_isBigO
    (isBigO_refl (fun b : ℕ => (universeSize b : ℝ)) atTop)
  change (fun b => (universeSize b : ℝ) / (logSize (universeSize b))^η) =o[atTop] _
  apply IsLittleO.of_const_mul_right (c := (4:ℝ))
  simpa only [G, universeSize, div_eq_mul_inv, Function.comp_def, Pi.mul_apply,
    one_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, mul_comm] using h

/-- A polynomial multiplier and a fixed-digit SAT charge both fit the final
logarithmic budget. The outer natural instruction count is unrestricted on a
finite prefix. -/
theorem budget_of_bound {k d : ℕ} {γ C A : ℝ} (hγ : γ < 1/2)
    (hC : 0 ≤ C) (hA : 0 ≤ A)
    (hrate : LeafRateDigits.rate k =o[atTop] (fun n => ((logSize n)^γ)⁻¹))
    {T : ℕ → ℕ} (hT : ∀ᶠ b : ℕ in atTop, (T b : ℝ) ≤ C*((b:ℝ)+1)^d *
      Real.exp (A * (universeSize b : ℝ) * LeafRateDigits.rate k (universeSize b))) :
    Budget (G γ) T := by
  apply IsBigO.of_bound (Real.log (C+1) + d + A)
  filter_upwards [hT, eventually_one_input γ hγ,
    universeSize_tendsto.eventually (hrate.bound (show (0:ℝ) < 1 by norm_num))]
    with b ht hb hr
  let n := universeSize b
  let r := LeafRateDigits.rate k n
  have hL : 0 < logSize n := OAI.Algorithms.SubexponentialSAT.SqrtLog.Statement.log_shift_pos _
  have hr0 : 0 ≤ r := by
    dsimp [r, LeafRateDigits.rate]
    exact div_nonneg (sq_nonneg _) (Real.rpow_nonneg hL.le _)
  have hr1 : r ≤ ((logSize n)^γ)⁻¹ := by
    apply (le_abs_self r).trans
    change ‖r‖ ≤ 1 * ‖((logSize n)^γ)⁻¹‖ at hr
    simpa only [Real.norm_eq_abs, one_mul,
      abs_of_nonneg (inv_nonneg.mpr (Real.rpow_nonneg hL.le γ))] using hr
  have hpow : 1 ≤ ((b:ℝ)+1)^d :=
    one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) b])
  have hexp : 1 ≤ Real.exp (A*(n:ℝ)*r) :=
    Real.one_le_exp (mul_nonneg (mul_nonneg hA (Nat.cast_nonneg _)) hr0)
  have ht' : (T b : ℝ)+1 ≤ (C+1)*((b:ℝ)+1)^d * Real.exp (A*(n:ℝ)*r) := by
    calc
      _ ≤ C*((b:ℝ)+1)^d * Real.exp (A*(n:ℝ)*r) +
          ((b:ℝ)+1)^d * Real.exp (A*(n:ℝ)*r) := add_le_add ht (one_le_mul_of_one_le_of_one_le hpow hexp)
      _ = _ := by ring
  have hlog : 0 ≤ Real.log ((T b : ℝ)+1) := Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) (T b)])
  rw [Real.norm_eq_abs, abs_of_nonneg hlog, Real.norm_eq_abs, abs_of_nonneg (G_nonneg γ b)]
  calc
    _ ≤ Real.log ((C+1)*((b:ℝ)+1)^d * Real.exp (A*(n:ℝ)*r)) := Real.log_le_log (by positivity) ht'
    _ = Real.log (C+1) + (d:ℝ)*Real.log ((b:ℝ)+1) + A*((n:ℝ)*r) := by
      rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
        Real.log_pow, Real.log_exp, mul_assoc]
    _ ≤ Real.log (C+1) * G γ b + (d:ℝ) * G γ b + A * G γ b := by
      gcongr
      · exact le_mul_of_one_le_right (Real.log_nonneg (by linarith)) hb.1
      · exact hb.2
      · simpa only [G, div_eq_mul_inv, n] using mul_le_mul_of_nonneg_left hr1 (Nat.cast_nonneg (α := ℝ) n)
    _ = _ := by ring

end Sudoku.Frontier.DigitRecoveryRate
