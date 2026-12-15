import Sudoku.Offset.SimplexTaperPacketMerge
import Sudoku.Offset.SimplexSizeRatio

/-! Concrete counts of all early directions at a recursive contraction. -/
namespace Sudoku.Frontier.SimplexSize
open SimplexTaperPacket SimplexTaperShellPoly

noncomputable section

variable {C k v m n b : ℕ}

theorem slot_card (C k v : ℕ) :
    Fintype.card (Slot v (h k) (S C k) (J k)) = 2^v * V C k := by
  simp [Slot, Word, Key, V]

theorem tag_card (b C k : ℕ) :
    K C k * B C k b * Fintype.card (Slot (u k) (h k) (S C k) (J k)) = M C k b := by
  rw [slot_card]
  change K C k * B C k b * K C k = (K C k)^2 * B C k b
  ring

theorem Large.total_lower (a : Large C k) (b : ℕ) :
    2^(8*k) ≤ M C k b := by
  have ha := a.budget
  exact (Nat.pow_le_pow_right (by decide) (show 8*k ≤ u k by omega)).trans
    ((Nat.le_mul_of_pos_right _ (show 0 < B C k b from Nat.succ_pos _)).trans
    (stripe_le b a.volume_pos))

theorem Large.multiple (a : Large C k) (hv : u k ≤ 2*v) (F : Type) [Fintype F] :
    2^k ∣ Fintype.card (F × Slot v (h k) (S C k) (J k)) := by
  rw [Fintype.card_prod, slot_card]
  exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (pow_dvd_pow 2 (a.axes hv)) _) _

theorem H_exact (hd : 2^k ∣ m) : H C k m * 2^k = C * (Nat.sqrt k + 1) * m := by
  rw [H, Nat.mul_assoc,Nat.div_mul_cancel hd]

theorem Large.H_lower (a : Large C k) (hd : 2^k ∣ m) : m ≤ H C k m * 2^k := by
  rw [H_exact hd]
  have := a.const
  have hc : 0 < C := by omega
  exact Nat.le_mul_of_pos_left _ (by positivity)

theorem Large.H_pos (a : Large C k) (hd : 2^k ∣ m) (hm : 0 < m) : 0 < H C k m :=
  Nat.pos_of_mul_pos_right (hm.trans_le (a.H_lower hd))

theorem Large.shell_ratio (a : Large C k)
    (hp : n ≤ m * 2^(C*k)) : n * J k ≤ m * 2^(q C k-1) := by
  have hk := a.kpos
  calc
    _ ≤ m * 2^(C*k) * 2^k := Nat.mul_le_mul hp (Nat.div_le_self _ _)
    _ = m * 2^(C*k+k) := by rw [mul_assoc,pow_add]
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide)
      (show C*k+k ≤ q C k-1 by unfold q; rw [add_mul]; omega))

theorem Large.early_bound (a : Large C k) (hd : 2^k ∣ m)
    (he : n*J k ≤ (2*q C k+1)*m) : 4*n ≤ H C k m * k^C := by
  have hk := a.kpos
  have hh : 2*q C k+1 ≤ 3*k^2 := by
    have := a.qle
    have hp : 0 < k^2 := by positivity
    omega
  have big : 96 ≤ k^2 := by have := a.k64; nlinarith
  have rat : 4 * (8*k*k) * (2*q C k+1) ≤ k^C := by
    calc
      _ ≤ 4 * (8*k*k) * (3*k^2) := Nat.mul_le_mul_left _ hh
      _ = 96*k^4 := by ring
      _ ≤ k^2*k^4 := Nat.mul_le_mul_right _ big
      _ = k^6 := (pow_add _ 2 4).symm
      _ ≤ _ := Nat.pow_le_pow_right hk ((by decide : 6 ≤ 64).trans a.const)
  apply Nat.le_of_mul_le_mul_right _ (show 0 < 2^k by positivity)
  calc
    _ ≤ (4*n) * (8*k*k*J k) := Nat.mul_le_mul_left _ a.Jlower
    _ = 4 * (8*k*k) * (n*J k) := by ring
    _ ≤ 4 * (8*k*k) * ((2*q C k+1)*m) := Nat.mul_le_mul_left _ he
    _ ≤ k^C * (H C k m * 2^k) := by rw [← mul_assoc]; exact Nat.mul_le_mul rat (a.H_lower hd)
    _ = _ := by ring

theorem Large.early (a : Large C k) (hv : u k ≤ 2*v)
    {P F : Type} [Fintype P] [Fintype F]
    (hp : Fintype.card P ≤ Fintype.card F * 2^(C*k)) :
    4*Fintype.card (EarlyDir P F v (h k) (S C k) (J k)) ≤
    H C k (Fintype.card (F × Slot v (h k) (S C k) (J k))) * k^C := by
  exact a.early_bound (a.multiple hv F)
    (early_rate P F v a.qpos a.qsmall a.Jle (a.shell_ratio hp))

end
end Sudoku.Frontier.SimplexSize
