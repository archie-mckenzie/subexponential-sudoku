import Sudoku.Offset.SparseWalshPacketGap
import Sudoku.Offset.SimplexSizeDefs

/-! A uniform estimate for the degree of any active minor, including
small minors of a very large stack. Only the ratio of packet slots to
output columns is bounded in the hypothesis. -/

namespace Sudoku.Frontier.SimplexSize

private theorem scaled_log {x m n : ℝ} {a : ℕ}
    (hx : 0 ≤ x) (hn : 0 ≤ n) (hm : n ≤ m) (hp : x ≤ m*2^a) :
    n^2 * Real.log (x/n) ≤ m^2 * (a+1) := by
  have mp := hn.trans hm
  rcases hn.eq_or_lt with e|n₀
  · subst n; simp; positivity
  rcases hx.eq_or_lt with e|x₀
  · subst x; simp; positivity
  have m₀ := n₀.trans_le hm
  have logs : Real.log (x/n) ≤ (a:ℝ) + m/n := by
    have e := Real.log_le_log (div_pos x₀ n₀) (div_le_div_of_nonneg_right hp n₀.le)
    rw [mul_comm m, mul_div_assoc, Real.log_mul (by positivity) (by positivity),
      Real.log_pow] at e
    have ht := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)
    have ht' : (a:ℝ) * Real.log 2 ≤ a := by
      simpa using mul_le_mul_of_nonneg_left (show Real.log 2 ≤ 1 by linarith)
        (Nat.cast_nonneg (α := ℝ) a)
    linarith only [e, ht', Real.log_le_sub_one_of_pos (div_pos m₀ n₀)]
  calc
    _ ≤ n^2 * ((a:ℝ) + m/n) := mul_le_mul_of_nonneg_left logs (sq_nonneg _)
    _ = n^2 * a + n*m := by field_simp
    _ ≤ m^2 * a + m*m := add_le_add
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ n₀.le hm _) (Nat.cast_nonneg _))
      (mul_le_mul_of_nonneg_right hm mp)
    _ = _ := by ring

private theorem integer_cap {C k : ℕ} (hc : 64 ≤ C) (_hk : 0 < k) :
    50*(C*k+1) ≤ (C*(Nat.sqrt k+1))^2 := by
  have hC : 50 ≤ C^2 := by nlinarith
  have hp : 50*C*k ≤ C^2*k :=
    Nat.mul_le_mul_right k (by nlinarith)
  calc
    _ ≤ C^2 * (k+1) := by nlinarith only [hC,hp]
    _ ≤ _ := by rw [mul_pow]; exact Nat.mul_le_mul_left _ (Nat.lt_succ_sqrt' k)

private theorem real_cap {C k : ℕ} {v n m x : ℝ} (hc : 64 ≤ C) (hk : 0 < k)
    (hv₀ : 0 ≤ v) (hv : v ≤ (2:ℝ)^(2*k))
    (hx : 0 ≤ x) (hn : 0 ≤ n) (hm : n ≤ m) (hp : x ≤ m*2^(C*k)) :
    5 * (n * Real.sqrt (2*v*Real.log (x/n))) ≤ m * 2^k * (C * ((Nat.sqrt k:ℝ)+1)) := by
  have hm₀ := hn.trans hm
  rcases le_total (2*v*Real.log (x/n)) 0 with ht|ht
  · rw [Real.sqrt_eq_zero_of_nonpos ht, mul_zero, mul_zero]
    positivity
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow, mul_pow n, Real.sq_sqrt ht]
  have c : 50 * (((C*k:ℕ):ℝ)+1) ≤ (C*((Nat.sqrt k:ℝ)+1))^2 := by
    exact_mod_cast integer_cap hc hk
  calc
    _ = 50 * v * (n^2 * Real.log (x/n)) := by ring
    _ ≤ 50 * v * (m^2 * (((C*k:ℕ):ℝ)+1)) :=
      mul_le_mul_of_nonneg_left (scaled_log hx hn hm hp) (by positivity)
    _ = v * m^2 * (50 * (((C*k:ℕ):ℝ)+1)) := by ring
    _ ≤ 2^(2*k) * m^2 * (C*((Nat.sqrt k:ℝ)+1))^2 := mul_le_mul
      (mul_le_mul_of_nonneg_right hv (sq_nonneg _)) c (by positivity) (by positivity)
    _ = _ := by rw [Nat.mul_comm 2 k, pow_mul]; ring

theorem packetCap {C k m n v : ℕ} (P : Type) [Fintype P] (hc : 64 ≤ C) (hk : 0 < k)
    (hv : v ≤ u k) (hn : n ≤ m) (hp : Fintype.card P * 2^v ≤ m*2^(C*k)) :
    5 * ⌊SparseWalshPacketGap.packetCap P (fun _ : Fin v => 1) n⌋₊ ≤
      m*2^k*(C*(Nat.sqrt k+1)) := by
  let x := Fintype.card P * 2^v
  have bound : 5 * SparseWalshPacketGap.packetCap P (fun _ : Fin v => 1) n ≤
      ((m*2^k*(C*(Nat.sqrt k+1)):ℕ):ℝ) := by
    have step := real_cap (n := (n:ℝ)) (m := (m:ℝ)) (x := (x:ℝ)) (v := (v:ℝ))
      hc hk (by positivity) (by unfold u at hv; exact_mod_cast hv)
      (by positivity) (by positivity) (by exact_mod_cast hn) (by exact_mod_cast hp)
    simpa [SparseWalshPacketGap.packetCap, Fintype.card_fun, x] using step
  apply Nat.cast_le (α := ℝ) |>.mp
  rw [Nat.cast_mul, Nat.cast_ofNat]
  refine le_trans (mul_le_mul_of_nonneg_left (Nat.floor_le ?_) (by norm_num : (0:ℝ) ≤ 5)) bound
  unfold SparseWalshPacketGap.packetCap
  positivity

end Sudoku.Frontier.SimplexSize
