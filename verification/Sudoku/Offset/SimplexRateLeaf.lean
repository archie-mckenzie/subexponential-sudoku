import Sudoku.Offset.SimplexRate
import Sudoku.Offset.SimplexSizeFinite

/-! Base work in the contraction tree. There is room separately for
the choices of a leaf and for polynomial or quasipolynomial arithmetic. -/
namespace Sudoku.Frontier.SimplexRate
open SimplexSize Filter Asymptotics
noncomputable section

def baseBits (k b : ℕ) := 2 * (b^4 / 2^k)

variable {C k b : ℕ}

theorem base_arith (lo : 16 * u k ≤ b.log2) : b^3 ≤ b^4/2^k := by
  have h : 2^k ≤ b := (dyadic_square k).trans <| (Nat.le_mul_of_pos_left _ (by decide : 0 < 16)).trans <|
    lo.trans (Nat.lt_two_pow_self.le.trans <| Nat.log2_self_le (by
      have : 0 < b := lt_of_lt_of_le (by positivity) (side_lower lo); omega))
  rw [Nat.le_div_iff_mul_le (by positivity), pow_succ b 3]
  exact Nat.mul_le_mul_left _ h

/-- The budget absorbs any fixed constant times a power of the board bit length. -/
theorem local_arithmetic (a c : ℕ) :
    ∀ᶠ b : ℕ in atTop, c * (b.log2 + 1)^a ≤ b^3 := by
  filter_upwards [eventually_ge_atTop (2^(2^(max a 64)) : ℕ), eventually_ge_atTop c]
    with b hl hc
  have hb : 0 < b := lt_of_lt_of_le (by positivity) hl
  have t : 2^(max a 64) ≤ b.log2 := (Nat.le_log2 hb.ne').mpr hl
  have hl' := lt_of_lt_of_le (by positivity : 0 < 2^(max a 64)) t
  let n := b.log2.log2
  have hn : max a 64 ≤ n := (Nat.le_log2 hl'.ne').mpr t
  have cst : (n+1)*a ≤ b.log2 := by
    refine le_trans ?_ ((dyadic (k := n) (by omega)).trans (Nat.log2_self_le hl'.ne'))
    have sq : n^2 ≤ n^4 := Nat.pow_le_pow_right (by omega) (by decide)
    nlinarith [Nat.mul_le_mul_left (n+1) (show a ≤ n by omega)]
  have h : (b.log2+1)^a ≤ b := by
    calc
      _ ≤ (2^(n+1))^a := Nat.pow_le_pow_left Nat.lt_log2_self _
      _ ≤ 2^b.log2 := by rw [← pow_mul]; exact Nat.pow_le_pow_right (by decide) cst
      _ ≤ _ := Nat.log2_self_le hb.ne'
  exact (Nat.mul_le_mul hc h).trans (by rw [← sq]; exact Nat.pow_le_pow_right hb (by decide))

theorem leaf_bits (a : Large C k) (lo : 16 * u k ≤ b.log2) (hi : b.log2 < 64 * u k)
    {w n : ℕ} (hw : w ≤ 2^(u k-depth k)) (hn : n ≤ b/2^(u k) + 1) :
    (b^2)^(w * (n * b^3)) ≤ 2^(b^4 / 2^k) := by
  have hu : 2^(u k) ≤ b :=
    (Nat.pow_le_pow_right (by decide : 0 < 2) (show u k ≤ 16*u k by omega)).trans (side_lower lo)
  have h2 : 2^(u k)*n ≤ 2*b := by
    have he := Nat.mul_le_mul_left (2^(u k)) hn
    rw [Nat.mul_add, mul_one] at he
    exact he.trans (by have := Nat.mul_div_le b (2^(u k)); omega)
  have h3 : w * 2^(depth k) * n ≤ 2*b := by
    refine le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hw)) ?_
    rw [← pow_add, Nat.sub_add_cancel (by have := a.depth_room; omega)]
    exact h2
  have h4 : (64*u k)*2*2^k*2 ≤ 2^(depth k) := by
    unfold u depth
    have : 64 = (2:ℕ)^6 := by decide
    rw [this, ← pow_add, ← pow_succ, ← pow_add, ← pow_succ]
    exact Nat.pow_le_pow_right (by decide) (by have := a.k64; omega)
  have hu' : b ≤ 2^(64*u k) := Nat.lt_log2_self.le.trans (Nat.pow_le_pow_right
    (by decide) hi)
  refine (Nat.pow_le_pow_left (Nat.pow_le_pow_left hu' 2) _).trans ?_
  rw [← pow_mul, ← pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  rw [Nat.le_div_iff_mul_le (by positivity)]
  apply Nat.le_of_mul_le_mul_right _ (show 0 < 2^(depth k) by positivity)
  calc
    _ = (64*u k)*2*2^k * (w * 2^(depth k) * n) * b^3 := by ring
    _ ≤ (64*u k)*2*2^k * (2*b) * b^3 := by gcongr
    _ = ((64*u k)*2*2^k*2)*b^4 := by ring
    _ ≤ _ := by rw [Nat.mul_comm (b^4)]; exact Nat.mul_le_mul_right _ h4

theorem leaf_work (a : Large C k) (lo : 16 * u k ≤ b.log2) (hi : b.log2 < 64 * u k)
    {w n : ℕ} (hw : w ≤ 2^(u k-depth k)) (hn : n ≤ b/2^(u k) + 1) :
    (b^2)^(w * (n * b^3)) * 2^(b^3) ≤ 2^(baseBits k b) := by
  unfold baseBits
  rw [two_mul, pow_add]
  exact Nat.mul_le_mul (leaf_bits a lo hi hw hn) (Nat.pow_le_pow_right (by decide) (base_arith lo))

theorem base_rate : (fun b => (baseBits (kOf b) b : ℝ)) =o[atTop]
    (fun b => CSPRate.exponent (4*b^4)) := by
  have hlog : ∀ᶠ b : ℕ in atTop, 16 ≤ b.log2 := by
    filter_upwards [eventually_ge_atTop (2^16 : ℕ)] with b hb
    exact (Nat.le_log2 (by omega)).mpr hb
  have h := SimplexRateAsymptotic.rate kOf (fun b => b^4) 1
    (hlog.mono fun _ hb => (log_bounds hb).1)
    (hlog.mono fun _ hb => (log_bounds hb).2) (by simp)
  refine IsBigO.trans_isLittleO ?_ h
  apply IsBigO.of_bound 2
  filter_upwards with b
  have h' : ((b^4 / 2^(kOf b) : ℕ) : ℝ) ≤ ((b^4 : ℕ) : ℝ) / (2:ℝ)^(kOf b) := by
    rw [le_div_iff₀ (by positivity)]
    exact_mod_cast Nat.div_mul_le_self (b^4) (2^(kOf b))
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  unfold baseBits
  rw [Nat.cast_mul, Nat.cast_ofNat]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  exact h'.trans ((le_mul_of_one_le_right (by positivity) (by simp)).trans
    (le_mul_of_one_le_right (by positivity) (by simp)))

end
end Sudoku.Frontier.SimplexRate
