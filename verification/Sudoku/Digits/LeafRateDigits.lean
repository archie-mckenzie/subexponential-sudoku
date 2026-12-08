import Sudoku.Digits.Bounds.LeafRate

/-! For a fixed positive number of digits, choosing the container scale to
grow like `L^(k/(2k+6))`, with `L = log(n+16)`, balances the powers of
`L` in the fingerprint and SAT exponents. Constants may depend on `k`. -/

namespace Sudoku.Frontier.LeafRateDigits

open Filter Asymptotics SparseSchedule SparsifierRuntime
open OAI.Algorithms.SubexponentialSAT
open scoped Topology

noncomputable def gain (k : ℕ) : ℝ := (k : ℝ) / (2 * (k : ℝ) + 6)
noncomputable def rate (k n : ℕ) : ℝ :=
  (Real.log (logSize n))^2 / (logSize n) ^ (gain k)

theorem balance (k : ℕ) :
    (3 / (2*(k:ℝ)+6)) + gain k = 1/2 := by
  unfold gain
  field_simp
  ring

theorem gain_pos (k : ℕ) (hk : 0 < k) : 0 < gain k := by unfold gain; positivity

theorem gain_lt_half (k : ℕ) : gain k < 1/2 := by
  linarith [balance k, (by positivity : 0 < 3 / (2*(k:ℝ)+6))]

theorem gain_strictMono : StrictMono gain := by
  intro i j h
  unfold gain
  apply (div_lt_div_iff₀ (by positivity) (by positivity)).mpr
  have h' : (i:ℝ) < j := by exact_mod_cast h
  nlinarith

/-- Every fixed improvement in the digit count strictly improves the power
in the SAT budget. The limiting half power is not attained by a finite width. -/
theorem gain_tendsto_half : Tendsto gain atTop (𝓝 (1/2 : ℝ)) := by
  have hlin : Tendsto (fun k : ℕ => 2*(k:ℝ)+6) atTop atTop :=
    tendsto_atTop_add_const_right atTop 6 (Tendsto.const_mul_atTop (by norm_num : (0:ℝ) < 2) tendsto_natCast_atTop_atTop)
  have h := (tendsto_inv_atTop_zero.comp hlin).const_mul (3 : ℝ)
  have hd := (tendsto_const_nhds (x := (1/2 : ℝ))).sub h
  simp only [mul_zero, sub_zero] at hd
  convert hd using 1
  ext k
  have he := balance k
  simp only [Function.comp_apply]
  rw [← div_eq_mul_inv]
  linarith

/-- A uniform, all-leaf instance of the upstream SAT exponent. -/
theorem eventually_digit_sat_le (k : ℕ) (hk : 0 < k) (C : ℝ) (hC : 1 ≤ C) :
    ∀ᶠ n : ℕ in atTop, ∀ m : ℕ,
      (m:ℝ) ≤ C*n*(logSize n) ^ (3/(2*(k:ℝ)+6)) →
      satExponent m ≤ 4*C*n*rate k n := by
  have hden : (0:ℝ) < 2*(k:ℝ)+6 := by positivity
  have hk' : 1 ≤ (k:ℝ) := by exact_mod_cast hk
  have hpow : 3/(2*(k:ℝ)+6) ≤ 3/8 := (div_le_div_iff₀ hden (by norm_num)).mpr (by linarith)
  filter_upwards [sparse_logSize_le C (by linarith),
    logSize_tendsto_atTop.eventually (eventually_ge_atTop 2)] with n hlog hn m hm
  have hL : 1 ≤ logSize n := by linarith
  have hL' : 0 < logSize n := by linarith
  let e := 3/(2*(k:ℝ)+6)
  have he : 1 ≤ (logSize n)^e := Real.one_le_rpow hL (by dsimp [e]; positivity)
  have hv : ((max n m : ℕ) : ℝ) ≤ C*n*(logSize n)^e := by
    rw [Nat.cast_max]
    apply max_le _ hm
    calc
      (n:ℝ) = 1 * n * 1 := by ring
      _ ≤ C*n*(logSize n)^e := by gcongr
  have hbig : (logSize n)^e ≤ (logSize n)^(3/8:ℝ) := Real.rpow_le_rpow_of_exponent_le hL hpow
  have hsize : ((max n m : ℕ):ℝ) ≤ sparseSizeBound C n := hv.trans (mul_le_mul_of_nonneg_left hbig (by have := hC.trans' zero_le_one; positivity))
  have hrate := LeafRate.runtimeRate_le hn (le_max_left n m) (hlog _ hsize)
  calc
    satExponent m ≤ satExponent (max n m) := by
      rw [← SATRuntimeEnvelope.runtimeScale_eq_satExponent, ← SATRuntimeEnvelope.runtimeScale_eq_satExponent]
      exact SqrtLog.Asymptotic.runtimeScale_mono (le_max_right n m)
    _ ≤ (C*n*(logSize n)^e)*(4*runtimeRate n) :=
      mul_le_mul hv hrate (by unfold runtimeRate; positivity) (by have := hC.trans' zero_le_one; positivity)
    _ = _ := by
      have hroot : Real.sqrt (logSize n) = (logSize n)^e * (logSize n)^(gain k) := by
        rw [← Real.rpow_add hL', Real.sqrt_eq_rpow, show e + gain k = 1/2 from balance k]
      unfold runtimeRate rate
      rw [hroot]
      field_simp

theorem rate_tendsto_zero (k : ℕ) (hk : 0 < k) : Tendsto (rate k) atTop (𝓝 0) := by
  change Tendsto (fun n => (Real.log (logSize n))^2 / (logSize n) ^ (gain k)) atTop (𝓝 0)
  simpa only [Function.comp_def, Real.rpow_two] using
    (isLittleO_log_rpow_rpow_atTop (s := gain k) 2 (gain_pos k hk)).tendsto_div_nhds_zero.comp
      logSize_tendsto_atTop

theorem rate_isLittleO_of_lt {i j : ℕ} (hij : i < j) :
    rate j =o[atTop] rate i := by
  have hg := gain_strictMono hij
  let δ := gain j - gain i
  have hp : 0 < δ := sub_pos.mpr hg
  have h := ((isLittleO_one_iff ℝ).mpr ((tendsto_rpow_neg_atTop hp).comp
    logSize_tendsto_atTop)).mul_isBigO (isBigO_refl (rate i) atTop)
  convert h using 1
  · ext n
    have hL : 0 < logSize n := SqrtLog.Statement.log_shift_pos n
    change (Real.log (logSize n)) ^ 2 / (logSize n) ^ (gain j) =
      (logSize n) ^ (-δ) * ((Real.log (logSize n))^2 / (logSize n)^(gain i))
    rw [show gain j = δ + gain i by dsimp [δ]; ring, Real.rpow_add hL, Real.rpow_neg hL.le]
    ring
  · ext n; simp

/-- Any fixed exponent strictly below one half can absorb the two logarithms
in the numerator by choosing a sufficiently large *fixed* digit count. -/
theorem exists_rate_isLittleO_inv_pow (γ : ℝ) (hγ : γ < 1/2) :
    ∃ k : ℕ, 0 < k ∧ rate k =o[atTop] (fun n => ((logSize n)^γ)⁻¹) := by
  obtain ⟨k, hk, hkγ⟩ := ((eventually_gt_atTop (0:ℕ)).and
    (gain_tendsto_half.eventually_const_lt hγ)).exists
  have hδ : 0 < gain k - γ := sub_pos.mpr hkγ
  have hz := (isLittleO_log_rpow_rpow_atTop (s := gain k - γ) 2 hδ).tendsto_div_nhds_zero.comp
    logSize_tendsto_atTop
  have hp := ((isLittleO_one_iff ℝ).mpr hz).mul_isBigO
    (isBigO_refl (fun n => ((logSize n)^γ)⁻¹) atTop)
  refine ⟨k, hk, ?_⟩
  convert hp using 1
  · ext n
    have hL : 0 < logSize n := SqrtLog.Statement.log_shift_pos n
    change _ = ((Real.log (logSize n))^(2:ℝ) / (logSize n)^(gain k - γ)) * _
    rw [Real.rpow_two]
    unfold rate
    rw [show gain k = (gain k - γ) + γ by ring, Real.rpow_add hL]
    ring
  · ext n; simp

end Sudoku.Frontier.LeafRateDigits
