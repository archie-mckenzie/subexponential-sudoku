import Sudoku.Offset.SimplexRateDefs
import Sudoku.Offset.SimplexRateChoices

/-! Numerical bounds per interpolation call. -/
namespace Sudoku.Frontier.SimplexRate
open Finset SimplexSize
noncomputable section

variable {C k N s n h e l : ℕ} {E L : ℕ → ℕ}

theorem size_ge (hn : 2^(8*k) ≤ N) : 2^(2*k) ≤ m k N s := by
  unfold m
  rw [Nat.le_div_iff_mul_le (by positivity), ← pow_add]
  apply le_trans _ hn
  exact Nat.pow_le_pow_right (by decide : 0 < 2) (by unfold depth; omega)

theorem order_ge (hc : 1 ≤ C) (hm : 2^(2*k) ≤ n) : 2^k ≤ H C k n := by
  unfold H
  refine le_trans ?_ (Nat.le_mul_of_pos_left _ (by positivity))
  rw [Nat.le_div_iff_mul_le (by positivity), ← pow_add, ← two_mul]
  exact hm

theorem order_cover (hc : 1 ≤ C) (hm : 2^(2*k) ≤ n) :
    n ≤ 2 * H C k n * 2^k := by
  have hn := order_ge hc hm
  have hx : n/2^k ≤ H C k n := Nat.le_mul_of_pos_left _ (by positivity)
  have t : n < (n/2^k+1)*2^k :=
    (Nat.div_lt_iff_lt_mul (by positivity)).mp (Nat.lt_succ_self _)
  have ho : 0 < H C k n := lt_of_lt_of_le (by positivity) hn
  exact t.le.trans (Nat.mul_le_mul_right _ (by omega))

theorem late_cover (hc : 1 ≤ C) (hk : 1 ≤ k) (hm : 2^(2*k) ≤ n)
    (hl : l ≤ 4*n) : l ≤ (H C k n/k) * 2^(2*k+4) := by
  let o := H C k n
  have kt : k ≤ 2^k := (Nat.lt_two_pow_self).le
  have t : o < (o/k+1)*k :=
    (Nat.div_lt_iff_lt_mul hk).mp (Nat.lt_succ_self _)
  have ha : 1 ≤ o/k := by
    rw [Nat.le_div_iff_mul_le hk, one_mul]; exact kt.trans (order_ge hc hm)
  have ho : o ≤ 2*(o/k)*2^k := t.le.trans (Nat.mul_le_mul (by omega) kt)
  calc
    l ≤ 4*(2 * o * 2^k) := hl.trans (Nat.mul_le_mul_left _ (order_cover hc hm))
    _ ≤ 4*(2 * (2*(o/k)*2^k) * 2^k) := by gcongr
    _ = o/k * 2^(2*k+4) := by rw [two_mul k, pow_add, pow_add]; ring

theorem early_cover (he : e ≤ h*k^C) : e ≤ h*2^(C*(k.log2+1)) := by
  rw [mul_comm C, pow_mul]
  exact he.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left Nat.lt_log2_self.le _))

def nodeBits (C k h : ℕ) := (2*C+48)*(k.log2+1)*h

theorem choices_le (hc : 1 ≤ C) (hk : 1 ≤ k) (hm : 2^(2*k) ≤ n)
    (he : e ≤ H C k n*k^C) (hl : l ≤ 4*n) :
    choices k e l (H C k n) + 1 ≤ 2^(nodeBits C k (H C k n)) := by
  let o := H C k n
  let q := C*(k.log2+1)
  let b := (4*k+10) + ((q+2)*o + (2*k+4+2)*(o/k))*2
  have eb : count e o ≤ 2^((q+2)*o) := SimplexRateChoices.count_le (early_cover he)
  have lb : count l (o/k) ≤ 2^((2*k+4+2)*(o/k)) :=
    SimplexRateChoices.count_le (late_cover hc hk hm hl)
  have hb : choices k e l o ≤ 2^b := by
    unfold choices b
    rw [pow_add _ (4*k+10), pow_mul _ (_+_) 2, pow_add _ ((q+2)*o)]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.mul_le_mul eb lb) _)
  have ko : k ≤ o := Nat.lt_two_pow_self.le.trans (order_ge hc hm)
  have ho : 0 < o := lt_of_lt_of_le hk ko
  have ba : (2*k+4+2)*(o/k) ≤ 8*o := by
    calc
      _ ≤ (8*k)*(o/k) := Nat.mul_le_mul_right _ (by omega)
      _ ≤ _ := by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ (Nat.mul_div_le o k)
  have bb : b+1 ≤ nodeBits C k o := by
    calc
      _ ≤ (2*q+48)*o := by
        unfold b
        nlinarith only [ba, ko, ho]
      _ ≤ _ := by
        unfold nodeBits q
        apply Nat.mul_le_mul_right
        nlinarith
  calc
    choices k e l o + 1 ≤ 2^b+2^b := Nat.add_le_add hb (Nat.one_le_two_pow)
    _ = 2^(b+1) := by rw [pow_succ]; ring
    _ ≤ _ := Nat.pow_le_pow_right (by decide) bb

end
end Sudoku.Frontier.SimplexRate
