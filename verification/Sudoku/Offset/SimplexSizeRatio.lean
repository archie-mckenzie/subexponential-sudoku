import Sudoku.Offset.SimplexSizeFinite
import Sudoku.Offset.SimplexSizeBoard

/-! Packet multiplicities for the raw degree guard and a partition of
the interpolation nodes whose fibre sizes survive restrictions. -/
namespace Sudoku.Frontier.SimplexSize
noncomputable section

variable {C k b c d : ℕ}

theorem board_log (hb : b.log2 < 64 * u k) :
    Nat.log 2 (4*b^4+16) + 1 ≤ 256 * u k + 5 := by
  have side : b < 2^(64*u k) := Nat.lt_log2_self.trans_le
    (Nat.pow_le_pow_right (by decide) hb)
  have pu : b^4 ≤ 2^(256*u k) := by
    rw [show 256*u k = 64*u k*4 by ring, pow_mul]
    exact Nat.pow_le_pow_left side.le _
  apply Nat.log_lt_of_lt_pow (by omega : 4*b^4+16 ≠ 0)
  rw [pow_add]
  have : 0 < 2^(256*u k) := by positivity
  omega

theorem Large.polylog (a : Large C k) (hb : b.log2 < 64*u k) :
    Nat.log 2 (4*b^4+16) + 1 ≤ 2^(3*k) := by
  have hu : 0 < u k := by unfold u; positivity
  have h1 := a.k64
  calc
    _ ≤ 256*u k+5 := board_log hb
    _ ≤ 512*u k := by omega
    _ = 2^(9+2*k) := by rw [pow_add]; rfl
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)

theorem Large.packet_ratio (a : Large C k) (hb : b.log2 < 64*u k)
    (hc : 6*c+4 ≤ C) (hd : d ≤ (Nat.log 2 (4*b^4+16)+1)^c) :
    4*(d^2+2) ≤ 2^(C*k) := by
  have hk := a.kpos
  have dd : d ≤ 2^(3*c*k) := by
    rw [show 3*c*k = 3*k*c by ring, pow_mul]
    exact hd.trans (Nat.pow_le_pow_left (a.polylog hb) _)
  have d2 : d^2 ≤ 2^(6*c*k) := by
    rw [show 6*c*k = 3*c*k*2 by ring, pow_mul]
    exact Nat.pow_le_pow_left dd _
  have pc : 6*c*k+4 ≤ C*k := by nlinarith only [Nat.mul_le_mul_right k hc,hk]
  refine le_trans ?_ (Nat.pow_le_pow_right (by decide : 0 < 2) pc)
  rw [pow_add]
  have : 0 < 2^(6*c*k) := by positivity
  omega

theorem Large.sweep_ratio (a : Large C k) (hb : b.log2 < 64*u k) :
    4*(((Nat.log 2 (4*b^4+16)+1)^8)^2+2) ≤ 2^(C*k) :=
  a.packet_ratio hb (le_trans (by decide) a.const) le_rfl

def group (k : ℕ) (i : Fin (u k)) : Fin (h k) :=
  ⟨i.val / r k, Nat.lt_succ_of_le (Nat.div_le_div_right i.isLt.le)⟩

theorem group_card {I : Type} [Fintype I] (hk : 0 < k)
    (e : I ↪ Fin (u k)) (j : Fin (h k)) :
    Fintype.card {i : I // group k (e i) = j} ≤ r k := by
  have hr : 0 < r k := by unfold r; positivity
  let f : {i : I // group k (e i) = j} → Fin (r k) :=
    fun i => ⟨(e i.val).val % r k, Nat.mod_lt _ hr⟩
  have inj : Function.Injective f := by
    intro i i' eq
    have same : (e i.val).val / r k = (e i'.val).val / r k :=
      congrArg Fin.val (i.property.trans i'.property.symm)
    have rest : (e i.val).val % r k = (e i'.val).val % r k := congrArg Fin.val eq
    apply Subtype.ext
    apply e.injective
    apply Fin.ext
    rw [← Nat.mod_add_div (e i.val).val (r k),same,rest,Nat.mod_add_div]
  simpa using Fintype.card_le_of_injective f inj

end
end Sudoku.Frontier.SimplexSize
