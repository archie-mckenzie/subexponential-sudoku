import Sudoku.Offset.SimplexSizeDefs
import Sudoku.Offset.SimplexTaperShellPoly

/-! Size and boundary of the monomial shell for every sufficiently large integer parameter. -/
namespace Sudoku.Frontier.SimplexSize
open SimplexTaperShellPoly
noncomputable section

variable {C k v : ℕ}

/-- The two finite requirements on the common growth constant and the integer scale. -/
structure Large (C k : ℕ) : Prop where
  const : 64 ≤ C
  scale : C + 3 ≤ k

theorem Large.k64 (a : Large C k) : 64 ≤ k := a.const.trans ((Nat.le_add_right C 3).trans a.scale)

theorem Large.kpos (a : Large C k) : 0 < k := lt_of_lt_of_le (by decide) a.k64

theorem Large.qpos (a : Large C k) : 0 < q C k := by
  unfold q
  exact Nat.mul_pos (by omega) a.kpos

theorem Large.qle (a : Large C k) : q C k ≤ k^2 := by
  rw [sq]
  exact Nat.mul_le_mul_right k a.scale

theorem dyadic (hk : 64 ≤ k) : 8*k^4 ≤ 2^k := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    have hx := Nat.pow_le_pow_left (show 8*(k+1) ≤ 9*k by omega) 4
    rw [pow_succ 2 k]
    nlinarith only [hx, ih, Nat.zero_le (k^4)]

theorem dyadic_square (k : ℕ) : 2^k ≤ u k := Nat.pow_le_pow_right (by decide) (by omega)

theorem Large.enough (a : Large C k) : 8*k^4 ≤ u k :=
  (dyadic a.k64).trans (dyadic_square k)

theorem Large.budget (a : Large C k) : 12*k ≤ u k := by
  have h1 : 2*k ≤ k*k := Nat.mul_le_mul_right k (by have := a.k64; omega)
  have h2 : k^2 ≤ k^4 := Nat.pow_le_pow_right a.kpos (by decide)
  exact le_trans (by rw [sq] at h2; omega) a.enough

theorem Large.axes (a : Large C k) (hv : u k ≤ 2*v) : k ≤ v := by
  have := a.budget
  omega

theorem Large.depth_room (a : Large C k) : 2*depth k ≤ u k := by
  unfold depth
  have := a.budget
  omega

theorem Large.Jle (a : Large C k) : q C k ≤ J k := by
  have hk := a.kpos
  refine (Nat.le_div_iff_mul_le (show 0 < 4*k*k by positivity)).mpr ?_
  calc
    _ ≤ k^2 * (4*k*k) := Nat.mul_le_mul_right _ a.qle
    _ = 4*k^4 := by ring
    _ ≤ 8*k^4 := Nat.mul_le_mul_right _ (by decide)
    _ ≤ 2^k := dyadic a.k64

theorem Large.Jlower (a : Large C k) : 2^k ≤ 8*k*k*J k := by
  have hk := a.kpos
  have hp := a.qpos.trans_le a.Jle
  have hJ : 2^k < 4*k*k*(J k + 1) := Nat.lt_mul_div_succ _ (by positivity)
  calc
    _ ≤ _ := hJ.le
    _ ≤ 4*k*k*(2*J k) := Nat.mul_le_mul_left _ (by omega)
    _ = _ := by ring

theorem Jupper (k : ℕ) : R k * r k * J k ≤ 2^k := by
  rw [R, r, show k*(4*k) = 4*k*k by ring]
  exact Nat.mul_div_le _ _

theorem Large.qsmall (a : Large C k) : 2*q C k ≤ h k := by
  have hk := a.kpos
  refine le_trans ((Nat.le_div_iff_mul_le (show 0 < r k by unfold r; positivity)).mpr ?_)
    (Nat.le_succ _)
  calc
    _ ≤ 2*k^2*r k := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ a.qle)
    _ = 8*k^3 := by unfold r; ring
    _ ≤ 8*k^4 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hk (by decide))
    _ ≤ u k := a.enough

theorem Large.ratio (a : Large C k) : (k+2)*h k ≤ u k := by
  have hh : 2*(k+2) ≤ r k := by unfold r; have := a.k64; omega
  have h1 : 2*((k+2)*(u k / r k)) ≤ u k := by
    rw [← mul_assoc]
    exact (Nat.mul_le_mul_right _ hh).trans (Nat.mul_div_le _ _)
  unfold h
  rw [mul_add, mul_one]
  have := a.budget
  have := a.k64
  omega

theorem Large.volume (a : Large C k) : V C k ≤ 2^(u k) := by
  obtain ⟨_, _, vol⟩ := rates a.qpos a.qsmall a.Jle
  rw [Fintype.card_coe] at vol
  have hh : J k / q C k ≤ 2^k :=
    (Nat.div_le_self _ _).trans (Nat.div_le_self _ _)
  refine vol.trans ?_
  calc
    _ ≤ (4*2^k)^(h k) := Nat.pow_le_pow_left (Nat.mul_le_mul_left _ hh) _
    _ = 2^((k+2)*h k) := by rw [pow_mul, pow_add]; congr 1; ring
    _ ≤ _ := Nat.pow_le_pow_right (by decide) a.ratio

theorem Large.volume_pos (a : Large C k) : 0 < V C k := by
  have b := (SimplexTaperShell.taper a.qpos a.qsmall a.Jle).1
  have hm : 0 < SimplexTaperRatio.mass (h k) (S C k) := Nat.choose_pos (by omega)
  have hl : SimplexTaperRatio.mass (h k) (S C k) ≤ 2 * V C k := b
  omega

theorem Large.Kpos (a : Large C k) : 0 < K C k := Nat.mul_pos (by positivity) a.volume_pos

theorem Large.Kle (a : Large C k) : K C k ≤ 2^(2*u k) := by
  rw [two_mul, pow_add]
  exact Nat.mul_le_mul_left _ a.volume

end
end Sudoku.Frontier.SimplexSize
