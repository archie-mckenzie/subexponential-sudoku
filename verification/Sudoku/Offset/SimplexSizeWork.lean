import Sudoku.Offset.SimplexSizeFinite
import Sudoku.Offset.SimplexSizeBoard

/-! One uniform arithmetic allowance for active dimensions, inherited
auxiliary dimensions and temporary directions in the contraction. -/

namespace Sudoku.Frontier.SimplexSize

def width (k C N : ℕ) : ℕ := 4*N*2^(C*k)

variable {C k N b i j l x : ℕ}

theorem Large.width_le (a : Large C k) (lo : 16*u k ≤ b.log2) (hn : N ≤ 9*b^4) :
    width k C N ≤ 36*b^5 := by
  have ck : C*k ≤ 16*u k := by
    have h₁ : C*k ≤ k^2 := by
      rw [sq]
      exact Nat.mul_le_mul_right _ (by have := a.scale; omega)
    have h₂ := Nat.pow_le_pow_right a.kpos (by decide : 2 ≤ 4)
    have h₃ := a.enough
    omega
  have pp := (Nat.pow_le_pow_right (by decide : 0 < 2) ck).trans (side_lower lo)
  calc
    _ ≤ 4*(9*b^4)*b := Nat.mul_le_mul (Nat.mul_le_mul_left _ hn) pp
    _ = _ := by ring

theorem Large.depth_width_le (a : Large C k) (lo : 16*u k ≤ b.log2) (hn : N ≤ 9*b^4) :
    depth k * width k C N ≤ 36*b^6 := by
  have dl : depth k ≤ 16*u k := by have := a.depth_room; omega
  have db := (dl.trans Nat.lt_two_pow_self.le).trans (side_lower lo)
  calc
    _ ≤ b*(36*b^5) := Nat.mul_le_mul db (a.width_le lo hn)
    _ = _ := by ring

theorem Large.work (a : Large C k) (lo : 16*u k ≤ b.log2) (hn : N ≤ 9*b^4)
    (hi : i ≤ N) (hj : j ≤ depth k*width k C N) (hl : l ≤ depth k*width k C N)
    (hx : x ≤ N) :
    80*(i+j+l+x+1)^5 ≤ 2^(b^3) := by
  have hb : 8 ≤ b := by
    have up : 0 < u k := by unfold u; positivity
    have lt := Nat.lt_two_pow_self.trans_le (side_lower lo)
    omega
  have bp : 0 < b := by omega
  have total : i+j+l+x+1 ≤ 128*b^6 := by
    have h₁ := a.depth_width_le lo hn
    have h₂ := Nat.pow_le_pow_right bp (by decide : 4 ≤ 6)
    have h₃ : 0 < b^6 := by positivity
    omega
  have budget : 42+30*b ≤ b^3 := by
    have sqb : 8^2 ≤ b^2 := Nat.pow_le_pow_left hb _
    have mb := Nat.mul_le_mul_right b sqb
    rw [pow_succ b 2]
    omega
  calc
    _ ≤ 80*(128*b^6)^5 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left total _)
    _ = (80*128^5)*b^30 := by rw [mul_pow, ← pow_mul]; ring
    _ ≤ 2^42*(2^b)^30 := Nat.mul_le_mul (by decide) (Nat.pow_le_pow_left Nat.lt_two_pow_self.le _)
    _ = 2^(42+30*b) := by rw [← pow_mul, ← pow_add, Nat.mul_comm b 30]
    _ ≤ 2^(b^3) := Nat.pow_le_pow_right (by decide) budget

end Sudoku.Frontier.SimplexSize
