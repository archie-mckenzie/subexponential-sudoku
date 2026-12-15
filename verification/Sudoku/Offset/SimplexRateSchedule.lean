import Sudoku.Offset.SimplexRateLive
import Sudoku.Offset.SimplexSizeWork
import Sudoku.Offset.SimplexCallPay

/-! The leaf clause of the determinant schedule for the actual
cyclic assignment of bands to words. -/
namespace Sudoku.Frontier.SimplexRate
open Finset SimplexSize SimplexCall SimplexCallRoot
open SimplexTaperPacket (Slot Word)
open scoped Classical
noncomputable section

variable {C b k : ℕ} {board : Board b} {r u' e m' : Finset (Candidate b)}

theorem schedule (a : Large C k)
    (lo : 16 * u k ≤ b.log2) (hi : b.log2 < 64 * u k)
    (z : Catalog board r u' e m' (u k))
    {P F : Type} [Fintype P] [Fintype F] {n : ℕ}
    (total : n = Fintype.card (F × Slot (u k) (h k) (S C k) (J k)))
    (pos : 0 < n)
    (pack : Fintype.card P ≤ Fintype.card F * 2^(C*k))
    (bound : n ≤ 9*b^4) :
    Schedule (pool z) P F C k n (baseBits k b) where
  toLarge := a
  total := total
  pos := pos
  pack := pack
  leaf s hs := by
    have hx : Fintype.card (pool z).X ≤ n := by
      apply Nat.le_of_dvd pos
      rw [total, Fintype.card_prod, Fintype.card_prod]
      exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _
    refine le_trans (Nat.mul_le_mul_left _ ?_) (live_work a lo hi z s hs)
    exact a.work lo bound le_rfl le_rfl le_rfl hx

theorem full_size (a : Large C k) (lo : 16 * u k ≤ b.log2)
    {n : ℕ} (room : 8*b^4 < n) : 2^(8*k) ≤ n :=
  calc
    _ ≤ 2^(16*u k) := Nat.pow_le_pow_right (by decide) (by have := a.budget; omega)
    _ ≤ b := side_lower lo
    _ ≤ b^4 := Nat.le_self_pow (by decide) _
    _ ≤ n := by omega

theorem at_root (a : Large C k) (lo : 16 * u k ≤ b.log2)
    {n : ℕ} (room : 8*b^4 < n) :
    allowance C k n (baseBits k b) (SimplexCall.early C k n)
      (SimplexCall.late k n) (depth k) 0 ≤ 2^bits C k n (baseBits k b) :=
  closed (by have := a.const; omega) a.kpos (full_size a lo room)
    (fun _ _ => le_rfl) (fun _ _ => le_rfl)

end
end Sudoku.Frontier.SimplexRate
