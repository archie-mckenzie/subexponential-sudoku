import Sudoku.Offset.SimplexJetArrays
import Sudoku.Offset.SimplexRateDefs
import Sudoku.Offset.SimplexSizeBoard
import Sudoku.Offset.SimplexSizeFinite
import Mathlib.Data.Nat.Sqrt

/-! A uniform bound on the cost of nested Taylor arithmetic.
The two marker variables may be kept alongside the local precision
at every ancestor of a contraction call. -/

namespace Sudoku.Frontier.SimplexSize
open SimplexJetArrays

variable {C k N b d : ℕ} {hs : List ℕ}

private theorem room (lo : 16*u k ≤ b.log2) : 128*u k ≤ b := by
  have hu : 0 < u k := by unfold u; positivity
  calc
    _ ≤ 128*2^(u k) := Nat.mul_le_mul_left _ Nat.lt_two_pow_self.le
    _ = 2^(7+u k) := by rw [pow_add]; rfl
    _ ≤ 2^(16*u k) := Nat.pow_le_pow_right (by decide) (by omega)
    _ ≤ b := side_lower lo

private theorem lower (lo : 16*u k ≤ b.log2) : 128 ≤ b := by
  have hu : 0 < u k := by unfold u; positivity
  have := room lo
  omega

theorem Large.tower (a : Large C k) (lo : 16*u k ≤ b.log2)
    (len : hs.length ≤ depth k + 2) (bd : ∀ h ∈ hs, h ≤ b^16) :
    towerOps hs ≤ 2^(b^2) := by
  have hb : 2 ≤ b := by have := lower lo; omega
  have bp : 0 < b := by omega
  have hl : 34 * hs.length ≤ b := by
    have := room lo
    have := a.depth_room
    have := lower lo
    omega
  have base : b^16 + 2 * (b^16)^2 ≤ (2^b)^34 := by
    calc
      _ ≤ 3*b^32 := by
        rw [← pow_mul]
        have := Nat.pow_le_pow_right bp (show 16 ≤ 32 by decide)
        norm_num
        omega
      _ ≤ b^2*b^32 := Nat.mul_le_mul_right _ (le_trans (by decide) (Nat.pow_le_pow_left hb 2))
      _ = b^34 := by rw [← pow_add]
      _ ≤ (2^b)^34 := Nat.pow_le_pow_left Nat.lt_two_pow_self.le _
  refine (tower_bound hs (b^16) bd).trans ((Nat.pow_le_pow_left base _).trans ?_)
  rw [← pow_mul, ← pow_mul, sq]
  exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ hl)

theorem Large.tower_work (a : Large C k) (lo : 16*u k ≤ b.log2)
    (len : hs.length ≤ depth k + 2) (bd : ∀ h ∈ hs, h ≤ b^16) (hd : d ≤ b) :
    b^d * towerOps hs ≤ 2^(b^3) := by
  have hb : 2 ≤ b := by have := lower lo; omega
  calc
    _ ≤ (2^b)^b * 2^(b^2) := Nat.mul_le_mul
      ((Nat.pow_le_pow_left Nat.lt_two_pow_self.le d).trans
        (Nat.pow_le_pow_right (by positivity) hd)) (a.tower lo len bd)
    _ = 2^(2*b^2) := by rw [← pow_mul, ← pow_add, two_mul, sq]
    _ ≤ 2^(b^3) := Nat.pow_le_pow_right (by decide)
      (by rw [pow_succ' b 2]; exact Nat.mul_le_mul_right _ hb)

theorem Large.H_le (a : Large C k) (m : ℕ) : H C k m ≤ m := by
  have hC := a.scale
  have hk := a.k64
  have c : C*(Nat.sqrt k+1) ≤ 2^k := by
    calc
      _ ≤ k*(2*k) := Nat.mul_le_mul (by omega) (by have := Nat.sqrt_le_self k; omega)
      _ = 2*k^2 := by ring
      _ ≤ 8*k^4 := Nat.mul_le_mul (by decide) (Nat.pow_le_pow_right a.kpos (by decide))
      _ ≤ 2^k := dyadic hk
  exact (Nat.mul_le_mul_right _ c).trans (Nat.mul_div_le _ _)

private theorem marker (lo : 16*u k ≤ b.log2) : 162*b^5+1 ≤ b^16 := by
  have hb := lower lo
  have bp : 0 < b := by omega
  have hp : 0 < b^5 := by positivity
  calc
    _ ≤ 163*b^5 := by omega
    _ ≤ b^2*b^5 := Nat.mul_le_mul_right _ (le_trans (by decide) (Nat.pow_le_pow_left hb 2))
    _ ≤ b^16 := by rw [← pow_add]; exact Nat.pow_le_pow_right bp (by decide)

theorem Large.order_width (a : Large C k) (lo : 16*u k ≤ b.log2)
    (hn : N ≤ 9*b^4) (s : ℕ) : SimplexRate.order C k N s ≤ b^16 := by
  have bp : 0 < b := by have := lower lo; omega
  refine (a.H_le (SimplexRate.m k N s)).trans ((Nat.div_le_self N _).trans
    (hn.trans (le_trans ?_ (marker lo))))
  have := Nat.pow_le_pow_right bp (show 4 ≤ 5 by decide)
  omega

theorem primary_width (lo : 16*u k ≤ b.log2) (hn : N ≤ 9*b^4) :
    N*u k+1 ≤ b^16 := by
  have hu : u k ≤ b := by have := room lo; omega
  have ht := Nat.mul_le_mul hn hu
  rw [show 9*b^4*b = 9*b^5 by ring] at ht
  exact le_trans (by omega) (marker lo)

theorem Large.secondary_width (a : Large C k) (lo : 16*u k ≤ b.log2)
    (hn : N ≤ 9*b^4) : 2*(N*(9*(K C k)^2))+1 ≤ b^16 := by
  calc
    _ ≤ 2*(9*b^4*(9*b))+1 := Nat.add_le_add_right (Nat.mul_le_mul_left _
      (Nat.mul_le_mul hn (Nat.mul_le_mul_left _ (pair_fit lo a.volume)))) _
    _ = 162*b^5+1 := by ring
    _ ≤ b^16 := marker lo

theorem Large.packed_tower (a : Large C k) (lo : 16*u k ≤ b.log2) (hn : N ≤ 9*b^4)
    {l : List ℕ} (len : l.length ≤ depth k) (hd : d ≤ b) :
    b^d * towerOps ((N*u k+1)::(2*(N*(9*(K C k)^2))+1)::
      l.map (SimplexRate.order C k N)) ≤ 2^(b^3) := by
  refine a.tower_work lo ?_ ?_ hd
  · simp only [List.length_cons, List.length_map]
    omega
  · intro x hx
    simp only [List.mem_cons, List.mem_map] at hx
    rcases hx with rfl|rfl|⟨s,_,rfl⟩
    · exact primary_width lo hn
    · exact a.secondary_width lo hn
    · exact a.order_width lo hn s

end Sudoku.Frontier.SimplexSize
