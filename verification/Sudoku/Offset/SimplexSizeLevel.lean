import Sudoku.Offset.SimplexRateDefs
import Sudoku.Offset.SimplexCallDirections
import Sudoku.Offset.SimplexSizeDegree
import Sudoku.Offset.SimplexSizePackets

/-! Integer bounds at each nonterminal contraction call. The number s
is the remaining depth after performing the next split. -/
namespace Sudoku.Frontier.SimplexSize
open SimplexTaperPacket
open SimplexRate (m order)
noncomputable section

structure Level (C k N s v : ℕ) (P F : Type) [Fintype P] [Fintype F] : Prop extends
    Large C k where
  level : s < depth k
  axes_eq : v = u k - depth k + (s+1)
  total : N = Fintype.card (F × Slot (u k) (h k) (S C k) (J k))
  pos : 0 < N
  pack : Fintype.card P ≤ Fintype.card F*2^(C*k)

namespace Level

variable {C k N s v n : ℕ} {P F : Type} [Fintype P] [Fintype F]
variable (a : Level C k N s v P F)

include a

theorem hv : v ≤ u k := by
  have := a.toLarge.depth_room
  have := a.level
  have := a.axes_eq
  omega

theorem hv' : u k ≤ 2*v := by
  have := a.toLarge.depth_room
  have := a.axes_eq
  omega

theorem full :
    N = Fintype.card (F × Slot v (h k) (S C k) (J k)) * 2^(depth k - (s+1)) := by
  have hu : u k = v + (depth k - (s+1)) := by
    have := a.toLarge.depth_room
    have := a.level
    have := a.axes_eq
    omega
  rw [a.total, Fintype.card_prod, Fintype.card_prod F, slot_card, slot_card, hu, pow_add]
  ring

theorem size : m k N s = Fintype.card (F × Slot v (h k) (S C k) (J k)) := by
  rw [m, a.full, Nat.mul_div_cancel _ (by positivity)]

theorem mpos : 0 < m k N s := by
  rw [a.size]
  exact Nat.pos_of_mul_pos_right (a.full ▸ a.pos)

theorem multiple : 2^k ∣ m k N s := by
  rw [a.size]
  exact a.toLarge.multiple a.hv' F

theorem order_pos : 0 < order C k N s := a.toLarge.H_pos a.multiple a.mpos

theorem order_lt : 2*D C k (m k N s) < v*order C k N s :=
  a.toLarge.order a.hv' a.mpos a.multiple

theorem minor (hn : n ≤ m k N s) :
    n * (R k*r k*(3*J k)) +
      SimplexTaperPacketDegree.price P v (h k) (S C k) (J k) n ≤ D C k (m k N s) :=
  a.toLarge.degree a.hv a.pack a.size hn

theorem first :
    4*Fintype.card (EarlyDir P F v (h k) (S C k) (J k)) ≤ order C k N s*k^C := by
  rw [order, a.size]
  exact a.toLarge.early a.hv' a.pack

open SimplexCall (Directions cost)
open Finset

theorem hpos (d : Directions P F v (h k) (S C k) (J k)) :
    0 < cost k d := SimplexCall.cost_pos a.toLarge.kpos d

theorem he :
    (univ.filter fun d : Directions P F v (h k) (S C k) (J k) =>
      cost k d < k).card ≤ order C k N s*k^C := by
  have hk : 1 < k := lt_of_lt_of_le (by decide) a.toLarge.k64
  have he : Fintype.card (EarlyDir P F v (h k) (S C k) (J k)) ≤ order C k N s*k^C :=
    (Nat.le_mul_of_pos_left _ (show 0 < 4 by decide)).trans a.first
  rw [card_filter, Fintype.sum_sum_type]
  simpa [cost, hk] using he

theorem hl :
    (univ.filter fun d : Directions P F v (h k) (S C k) (J k) =>
      k ≤ cost k d).card ≤ 4*m k N s := by
  have hk : ¬ k ≤ 1 := by have := a.toLarge.k64; omega
  have hl : Fintype.card (F × Slot v (h k) (S C k) (J k)) ≤ 4*m k N s :=
    a.size.symm.le.trans (Nat.le_mul_of_pos_left _ (by decide))
  rw [card_filter, Fintype.sum_sum_type]
  simpa [cost, hk] using hl

end Level
end
end Sudoku.Frontier.SimplexSize
