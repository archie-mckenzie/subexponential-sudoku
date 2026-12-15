import Sudoku.Offset.SimplexSizeDirections
import Sudoku.Offset.SimplexSizeCap
import Sudoku.Offset.SimplexTaperPacketDegree

/-! A uniform budget for all minors of a packet at each recursive
node and a strict inequality for the degree of two determinants. -/
namespace Sudoku.Frontier.SimplexSize
open SimplexTaperPacket SimplexTaperShellPoly
noncomputable section

variable {C k v m n b : ℕ}

def D (C k m : ℕ) : ℕ :=
  m * (R k*r k*(3*J k)) + (m*2^k*(C*(k.sqrt+1)))/5

theorem Large.order (a : Large C k) (hv : u k ≤ 2*v) (hm : 0 < m) (hd : 2^k ∣ m) :
    2*D C k m < v*H C k m := by
  have hsh : m*(R k*r k*(3*J k)) ≤ 3*(m*2^k) := by
    calc
      _ = 3*m*(R k*r k*J k) := by ring
      _ ≤ 3*m*2^k := Nat.mul_le_mul_left _ (Jupper k)
      _ = _ := by ring
  have hs : 60 < C*(k.sqrt+1) :=
    lt_of_lt_of_le ((show 60 < 64 by decide).trans_le a.const)
      (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
  have hsm := Nat.mul_lt_mul_of_pos_left hs (show 0 < m*2^k by positivity)
  have htt : 4*D C k m < m*2^k*(C*(k.sqrt+1)) := by
    unfold D
    omega
  have he : m*2^k*(C*(k.sqrt+1)) = u k*H C k m := by
    rw [u, two_mul, pow_add]
    calc
      _ = 2^k * (C * (k.sqrt+1) * m) := by ring
      _ = _ := by rw [← H_exact hd]; ring
  rw [he] at htt
  have upper := htt.trans_le (Nat.mul_le_mul_right _ hv)
  rw [mul_assoc] at upper
  omega

theorem Large.degree (a : Large C k)
    {P F : Type} [Fintype P] [Fintype F] (hv : v ≤ u k)
    (hp : Fintype.card P ≤ Fintype.card F*2^(C*k))
    (hm : m = Fintype.card (F × Slot v (h k) (S C k) (J k))) (hn : n ≤ m) :
    n * (R k*r k*(3*J k)) +
      SimplexTaperPacketDegree.price P v (h k) (S C k) (J k) n ≤ D C k m := by
  have h1 : Fintype.card (P × Key (h k) (S C k) (J k)) * 2^v ≤ m*2^(C*k) := by
    rw [hm, Fintype.card_prod, Fintype.card_prod F, slot_card, Fintype.card_coe]
    change Fintype.card P * V C k * 2^v ≤ _
    calc
      _ ≤ Fintype.card F * 2^(C*k) * V C k * 2^v :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hp)
      _ = _ := by ring
  refine Nat.add_le_add (Nat.mul_le_mul_right _ hn) ?_
  rw [Nat.le_div_iff_mul_le (by decide : 0 < 5), Nat.mul_comm _ 5]
  exact packetCap _ a.const a.kpos hv hn h1

end
end Sudoku.Frontier.SimplexSize
