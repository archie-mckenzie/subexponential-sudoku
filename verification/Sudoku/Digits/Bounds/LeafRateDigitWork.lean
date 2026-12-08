import Sudoku.Digits.Bounds.LeafRateDigitSchedule
import Sudoku.Digits.LeafRateDigits
import Sudoku.SubsetTargetProgram

/-! The preprocessing budget charges target enumeration, construction of the
canonical family, and the greedy scan. For the many-digit schedule the target
enumeration term fits in the same exponent as the SAT batch. -/

namespace Sudoku.Frontier.LeafRateDigitWork

open Filter SparseSchedule LeafRateDigitSchedule

def work (k m n W : ℕ) : ℕ := 10^160 *
  (m + n + W + SubsetTargetProgram.targetCount n (4 * ell k n) + ell k n * degree k n + 2)^48

private theorem degreeProduct_le (k n : ℕ) :
    ell k n * degree k n ≤ (n + 1)^5 := by
  have he : ell k n ≤ n + 1 := Nat.add_le_add_right (Nat.div_le_self _ _) 1
  have hd : degree k n ≤ (n + 1)^4 :=
    Nat.pow_le_pow_left (Nat.add_le_add_right (Nat.div_le_self _ _) 1) 4
  calc
    _ ≤ (n + 1) * (n + 1)^4 := Nat.mul_le_mul he hd
    _ = _ := by ring

set_option maxHeartbeats 600000 in
/-- The polynomial arguments `m` and `W` may be any edge count and word-width
bound of the prepared machine. The coefficient in the exponent depends only on
the fixed digit count. -/
theorem eventually_work_le (k : ℕ) (hk : 0 < k) : ∀ᶠ n : ℕ in atTop, ∀ m W : ℕ,
    (work k m n W : ℝ) ≤ 10^160 * ((m:ℝ)+n+W+((n:ℝ)+1)^5+3)^48 *
      Real.exp ((48*(16*8^k):ℝ)*n*LeafRateDigits.rate k n) := by
  filter_upwards [eventually_valid k hk, eventually_fingerprint_log_le k hk,
    (Real.tendsto_log_atTop.comp logSize_tendsto_atTop).eventually_ge_atTop 1]
    with n hv hf hlog m W
  let H := degree k n ^ ell k n
  let B := SubsetTargetProgram.targetCount n (4 * ell k n)
  have hB : B ≤ H := (ContainerEntropy.four_uniform_budget n _ hv.1 hv.2).le
  have hh : 0 < H := pow_pos (ContainerEntropy.degree_pos n _) _
  let P := m+n+W+(n+1)^5+2
  have hbase : m+n+W+B+ell k n*degree k n+2 ≤ (P+1)*H := by
    have h := degreeProduct_le k n
    have hP : P ≤ P * H := by simpa using (Nat.mul_le_mul_left P hh : P*1 ≤ P*H)
    rw [Nat.add_mul, one_mul]
    dsimp only [P] at *
    omega
  have hw : work k m n W ≤ 10^160 * (P+1)^48 * H^48 := by
    unfold work
    calc
      _ ≤ 10^160 * ((P+1)*H)^48 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hbase _)
      _ = _ := by rw [mul_pow, mul_assoc]
  have hp : (0:ℝ) < H := Nat.cast_pos.mpr hh
  change 1 ≤ Real.log (logSize n) at hlog
  have hLL : Real.log (logSize n) ≤ (Real.log (logSize n))^2 := le_self_pow₀ hlog (by decide)
  have hL : 0 ≤ logSize n := Real.log_nonneg (by linarith only [Nat.cast_nonneg (α:=ℝ) n])
  have hga : gain k = LeafRateDigits.gain k := by
    simp [gain, power, LeafRateDigits.gain]
  have hlogH : Real.log (H:ℝ) ≤ (16*8^k:ℝ)*n*LeafRateDigits.rate k n := by
    rw [hga] at hf
    unfold LeafRateDigits.rate
    calc
      _ ≤ _ := hf
      _ ≤ (16 * 8 ^ k * (n:ℝ) * Real.log (logSize n)^2) /
            (logSize n) ^ LeafRateDigits.gain k :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hLL (by positivity)) (Real.rpow_nonneg hL _)
      _ = _ := by ring
  have hpow : (H:ℝ)^48 ≤ Real.exp ((48*(16*8^k):ℝ)*n*LeafRateDigits.rate k n) := by
    calc
      _ = Real.exp ((48:ℝ) * Real.log (H:ℝ)) := by
        simpa only [Real.exp_log hp, Nat.cast_ofNat] using
          (Real.exp_nat_mul (Real.log (H:ℝ)) 48).symm
      _ ≤ _ := Real.exp_le_exp.mpr (by linarith only [hlogH])
  have hw' : (work k m n W:ℝ) ≤ 10^160 * ((P:ℝ)+1)^48 * (H:ℝ)^48 := by exact_mod_cast hw
  apply hw'.trans
  have hp' : (P:ℝ)+1 = (m:ℝ)+n+W+((n:ℝ)+1)^5+3 := by dsimp [P]; push_cast; ring
  rw [hp']
  exact mul_le_mul_of_nonneg_left hpow (by positivity)

end Sudoku.Frontier.LeafRateDigitWork
