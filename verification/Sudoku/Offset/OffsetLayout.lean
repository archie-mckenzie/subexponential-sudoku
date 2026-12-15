import Sudoku.Offset.OffsetLayoutAssemble
import Sudoku.Offset.OffsetKernelSlot
import Sudoku.Offset.OffsetSize

/-! A fixed family of bit programs builds the full layout on any legal
sparse mask, including masks that have no completions. -/
namespace Sudoku.Frontier.Offset.Layout
open SimplexSize SimplexSearch OffsetPre
noncomputable section
variable {ι : Type} {T b : ι → ℕ} {x : ι → Bits}

private theorem box {n : ℕ} (ok : ready n) :
    let k := kOf n
    (S 64 k + 1)^(h k) ≤ 2^(n^3) := by
  intro k
  have hu : u k + 1 ≤ n := Nat.lt_two_pow_self.trans_le
    ((Nat.pow_le_pow_right (by decide : 0 < 2) (show u k ≤ 16*u k by omega)).trans
      (side_lower (log_bounds ok.1).1))
  have hh : h k ≤ n := Nat.succ_le_succ (Nat.div_le_self _ _) |>.trans hu
  have hj : J k / q 64 k ≤ n :=
    (Nat.div_le_self _ _).trans <| (Nat.div_le_self _ _).trans <|
      (dyadic_square k).trans <| (Nat.le_succ _).trans hu
  have ha : S 64 k ≤ n^2 := by rw [sq]; exact Nat.mul_le_mul hh hj
  calc
    _ ≤ (2^(n^2))^(h k) := Nat.pow_le_pow_left ((Nat.succ_le_succ ha).trans Nat.lt_two_pow_self) _
    _ ≤ (2^(n^2))^n := Nat.pow_le_pow_right (by positivity) hh
    _ = 2^(n^3) := by rw [← pow_mul,pow_succ n 2]

set_option maxHeartbeats 800000 in
theorem arrange
    (hb : Fast T x (fun i => unary (b i)))
    (hl : ∀ i, (x i).length = b i^6)
    (ok : ∀ i, ready (b i))
    (deg : ∀ i r, ((start (b i) (x i)).filter fun a => r ∈ candidateEdge a).card ≤
      SimplexRateRoot.cap (b i))
    (ht : Small T (fun i => 2^((b i)^3))) :
    ∃ data : ∀ i, SimplexRateRoot.Layout 64 (kOf (b i)) (b i),
      (∀ i, (data i).Prepared (start (b i) (x i))) ∧ Extended T x data := by
  let k := fun i => kOf (b i)
  have dim := Size.words hb ok
  have sh : Small T (fun i => (S 64 (k i)+1)^h (k i)) :=
    ht.mono (fun i => box (ok i))
  let dom := Kernel.slots (Size.u hb ok) (Size.h hb ok) (Size.S hb ok) (Size.J hb ok)
    dim.small sh
  have fit (i : ι) := slot_fit (log_bounds (ok i).1).1 (large (ok i)).volume
  have room (i : ι) := M_lower (b i) (large (ok i)).volume_pos
  have size (i : ι) : b i^4 + (M 64 (k i) (b i) - b i^4) = M 64 (k i) (b i) := by
    have h : 8*b i^4 < M 64 (k i) (b i) := room i
    omega
  exact assemble hb (Size.pad hb ok ht) dim (Size.K hb ok ht) (Size.B hb ok ht)
    (Size.cap hb) hl deg (fun i => by unfold SimplexRateRoot.cap; positivity)
    fit room size dom (fun _ _ => rfl) (fun i => slot_card 64 (k i) (u (k i)))

end
end Sudoku.Frontier.Offset.Layout
