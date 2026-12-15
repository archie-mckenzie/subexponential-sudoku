import Sudoku.Offset.SimplexSweep
import Sudoku.Offset.SimplexRateTarget

/-! An explicit logarithmic bound for sparsification at the natural
fingerprint scale, including multiplicities in the branching stage. -/

namespace Sudoku.Frontier.SimplexSweepSharp

open Filter Asymptotics SparseSchedule SimplexSweep
open PackedExceptionSchedule (ell degree enumeration admissible)
open private fingerprint_upper enumeration_pos from Sudoku.Offset.PackedExceptionSchedule
open private log_count_bound from Sudoku.Offset.SimplexSweepRate

noncomputable def core (n : ℕ) := n * Real.log (logSize n) / logSize n

private theorem ge : ∀ᶠ n : ℕ in atTop, 0 < logSize n ∧
    1 ≤ Real.log (logSize n) ∧ logSize n ≤ core n ∧ (n:ℝ) / logSize n ≤ core n := by
  filter_upwards [logSize_tendsto_atTop.eventually_ge_atTop 2,
    (Real.tendsto_log_atTop.comp logSize_tendsto_atTop).eventually_ge_atTop 1,
    (polylog_div_size_tendsto_zero 2).eventually_lt_const zero_lt_one,
    eventually_gt_atTop (0:ℕ)] with n hl hd hp hn
  have pos : 0 < logSize n := by linarith
  change 1 ≤ Real.log (logSize n) at hd
  have sq : logSize n ^ 2 ≤ n := ((div_lt_one (Nat.cast_pos.mpr hn)).mp hp).le
  have hn' : (n:ℝ)/logSize n ≤ core n :=
    div_le_div_of_nonneg_right (le_mul_of_one_le_right (Nat.cast_nonneg _) hd) pos.le
  refine ⟨pos,hd,?_,hn'⟩
  refine le_trans ((le_div_iff₀ pos).mpr ?_) hn'
  simpa only [pow_two] using sq

private theorem enumeration_bound : ∀ᶠ n : ℕ in atTop,
    Real.log ((enumeration n : ℕ) : ℝ) ≤ 192 * core n := by
  filter_upwards [admissible,fingerprint_upper] with n h hf
  have hratio : 1 ≤ n / ell n := (Nat.one_le_div_iff h.1).mpr (by omega)
  have hd : 2 ≤ degree n := by
    unfold degree ContainerEntropy.degree
    have := Nat.pow_le_pow_left (show 2 ≤ n / ell n + 1 by omega) 4
    omega
  have hu : enumeration n ≤ (degree n ^ ell n)^3 := by
    unfold enumeration
    calc
      _ ≤ degree n^ell n * degree n^(2*ell n) :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hd _)
      _ = _ := by rw [← pow_add, ← pow_mul]; congr 1; omega
  have hpos : (0 : ℝ) < enumeration n := by exact_mod_cast enumeration_pos n
  have hlog := Real.log_le_log hpos (Nat.cast_le (α:=ℝ).mpr hu)
  rw [Nat.cast_pow,Real.log_pow,Nat.cast_ofNat] at hlog
  refine hlog.trans ((mul_le_mul_of_nonneg_left hf (by norm_num : (0:ℝ) ≤ 3)).trans_eq ?_)
  unfold core
  ring

private theorem tends : Tendsto size atTop atTop :=
  tendsto_atTop_mono (fun b : ℕ => show b^4 ≤ 4*b^4 by omega)
    (tendsto_pow_atTop (by decide))

private theorem scale_bound : ∀ᶠ b : ℕ in atTop, Real.log (scale b : ℝ) ≤ 203 * core (size b) := by
  filter_upwards [tends.eventually ge, tends.eventually enumeration_bound,
    eventually_scheduled] with b g en h
  obtain ⟨p,_,gl,gn⟩ := g
  have t : Real.log (treeCap b : ℝ) ≤ 10 * core (size b) := by
    rw [treeCap,depth,ite_eq_left h]
    refine (log_count_bound b).trans ?_
    change 8 * (size b:ℝ) / logSize (size b) + 2 * logSize (size b) ≤ _
    rw [mul_div_assoc]
    linarith
  have q : Real.log ((b+1:ℕ):ℝ) ≤ core (size b) := by
    apply le_trans _ gl
    apply Real.log_le_log (by positivity)
    have hb : b ≤ size b := (Nat.le_self_pow (by decide : 4 ≠ 0) b).trans
      (Nat.le_mul_of_pos_left _ (by decide))
    exact_mod_cast (by omega : b+1 ≤ size b + 16)
  have enum : (0:ℝ) < enumeration (size b) := by exact_mod_cast enumeration_pos _
  have tree : (0:ℝ) < treeCap b := by
    exact_mod_cast (show 0 < treeCap b from pow_pos (Nat.succ_pos _) _)
  rw [scale,Nat.cast_mul,Nat.cast_mul,Real.log_mul (by positivity) tree.ne',
    Real.log_mul (by positivity) enum.ne']
  linarith

private theorem paid (a : ℕ) : ∀ᶠ b : ℕ in atTop,
    Real.log ((allowance a b : ℝ)+1) ≤ 29233 * core (size b) := by
  let c := (100+a)*2^24
  filter_upwards [scale_bound,tends.eventually ge,
    tends.eventually (logSize_tendsto_atTop.eventually_ge_atTop ((c:ℝ)+1))] with b h g hL
  have sp := (scale_bounds b).1
  have m : 1 ≤ scale b^144 := Nat.one_le_pow _ _ sp
  have cost : allowance a b + 1 ≤ (c+1)*scale b^144 := by
    rw [Nat.add_mul,Nat.one_mul]
    apply Nat.add_le_add _ m
    unfold allowance base c
    rw [mul_pow, ← pow_mul, ← Nat.mul_assoc]
  have hp : (0:ℝ) < scale b := by exact_mod_cast sp
  have low := Real.log_le_log (by positivity : (0:ℝ) < (allowance a b:ℝ)+1)
    (show (allowance a b:ℝ)+1 ≤ ((c:ℝ)+1) * (scale b:ℝ)^144 by exact_mod_cast cost)
  rw [Real.log_mul (by positivity) (by positivity),Real.log_pow,Nat.cast_ofNat] at low
  have hc := (Real.log_le_self (by positivity : (0:ℝ) ≤ (c:ℝ)+1)).trans (hL.trans g.2.2.1)
  linarith

theorem fingerprint_rate : ∀ᶠ b : ℕ in atTop,
    Real.log ((work b:ℝ)+1) ≤ 29233 * core (size b) :=
  paid SimplexSweepGreedy.coefficient

private theorem comparison : ∀ᶠ b : ℕ in atTop, core (size b) ≤ 4 * SimplexRate.target b := by
  filter_upwards [tends.eventually ge,
    tends.eventually ((Real.tendsto_log_atTop.comp logSize_tendsto_atTop).eventually_ge_atTop
      (Real.exp 1))] with b g h
  let L := logSize (size b)
  let D := Real.log L
  have p : 0 < L := g.1
  have q : 1 ≤ D := g.2.1
  change Real.exp 1 ≤ D at h
  have HD : 1 ≤ Real.log (2+D) := by
    calc
      _ = Real.log (Real.exp 1) := (Real.log_exp _).symm
      _ ≤ _ := Real.log_le_log (Real.exp_pos _) (by linarith)
  have low : 0 ≤ D / L := div_nonneg (by linarith) p.le
  have high : D / L ≤ 1 := (div_le_one p).mpr (Real.log_le_self p.le)
  have hs : D / L ≤ Real.sqrt (D / L) := Real.le_sqrt_of_sq_le
    (by rw [pow_two]; exact mul_le_of_le_one_right low high)
  calc
    _ = 4 * ((b:ℝ)^4 * (D/L)) := by
      change ((4*b^4:ℕ):ℝ) * D / L = _
      push_cast
      ring
    _ ≤ 4 * ((b:ℝ)^4 * Real.sqrt (D/L)) := by gcongr
    _ ≤ 4 * ((b:ℝ)^4 * Real.sqrt (D/L) * Real.log (2+D)) :=
      mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (by positivity) HD) (by norm_num)
    _ = _ := rfl

theorem bound : ∀ᶠ b : ℕ in atTop,
    Real.log ((work b:ℝ)+1) ≤ 116932 * SimplexRate.target b := by
  filter_upwards [fingerprint_rate,comparison] with b h c
  refine h.trans ((mul_le_mul_of_nonneg_left c (by norm_num : (0:ℝ) ≤ 29233)).trans_eq ?_)
  ring

theorem rate :
    (fun b : ℕ => Real.log ((work b:ℝ)+1)) =O[atTop] SimplexRate.target := by
  apply IsBigO.of_bound 116932
  filter_upwards [bound] with b h
  rw [Real.norm_of_nonneg (Real.log_nonneg (le_add_of_nonneg_left (Nat.cast_nonneg _)))]
  exact h.trans (mul_le_mul_of_nonneg_left (Real.le_norm_self _) (by norm_num))

end Sudoku.Frontier.SimplexSweepSharp
