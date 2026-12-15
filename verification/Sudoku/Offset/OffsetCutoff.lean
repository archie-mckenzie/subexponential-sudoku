import Sudoku.Offset.SimplexSweepCore
import Sudoku.Offset.SimplexSmall
import Sudoku.Offset.SimplexSizeBoard
import Sudoku.Offset.SimplexSweepRate

/-! The first side length at which the fast branch is used. The actual
guard computes two integer logarithms. There is no need to construct the
threshold, even in unary arithmetic. The same guard guarantees both
inequalities needed by the sparse sweep. -/
namespace Sudoku.Frontier.Offset

open SimplexSize SimplexSearch SimplexSweep SparseSchedule
open PackedExceptionSchedule (ell degree)
open LeafRateDigitSchedule (halfLog halfLog_pos)
open private log_bounds from Sudoku.Digits.Bounds.LeafRateDigitSchedule
open private valid_of_scale ratio_le_scale from Sudoku.Offset.RefinedContainer
open private cap from Sudoku.Offset.SimplexSweepRate

/-- Keep the outer exponent symbolic even in kernel conversion. -/
def doubleExp (m : ℕ) : ℕ := 2^(2^m)

/-- The block side 2^(2^138), as opposed to a board or mask length. -/
def cutoff : ℕ := doubleExp 138

private theorem threshold (b k : ℕ) :
    2^(16 * u k) ≤ b ↔ 16 ≤ b.log2 ∧ k ≤ kOf b := by
  constructor
  · intro h
    have bp : 0 < b := lt_of_lt_of_le (by positivity) h
    have ha := (Nat.le_log2 bp.ne').mpr h
    have up : 0 < u k := by unfold u; positivity
    have hc : u k ≤ b.log2 / 16 := by omega
    have hd := (Nat.le_log2 (by omega : b.log2 / 16 ≠ 0)).mpr hc
    unfold kOf
    omega
  · rintro ⟨h,hk⟩
    exact side_lower ((Nat.mul_le_mul_left 16
      (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.mul_le_mul_left 2 hk))).trans
        (SimplexSize.log_bounds h).1)

private theorem threshold_unfold (b k m : ℕ) (hm : m = 4 + 2*k) :
    doubleExp m ≤ b ↔ 16 ≤ b.log2 ∧ k ≤ kOf b := by
  rw [doubleExp, hm, pow_add]
  exact threshold b k

theorem cutoff_iff (b : ℕ) : cutoff ≤ b ↔ ready b :=
  threshold_unfold b 67 138 rfl

theorem cutoff_ready (b : ℕ) (h : cutoff ≤ b) : ready b :=
  (cutoff_iff b).mp h

/-- At 16 bits of side length the two sweep inequalities already hold. -/
theorem scheduled_of_log (b : ℕ) (h : 16 ≤ b.log2) : scheduled b := by
  have bp : b ≠ 0 := by
    rintro rfl
    rw [Nat.log2_zero] at h
    omega
  have hb := (Nat.le_log2 bp).mp h
  let n := size b
  have hn : 2 ^ 32 ≤ n := by
    calc
      (2:ℕ)^32 = (2^16)^2 := by rw [← pow_mul]
      _ ≤ b^2 := Nat.pow_le_pow_left hb 2
      _ ≤ b^4 := Nat.pow_le_pow_right (Nat.pos_of_ne_zero bp) (by decide)
      _ ≤ n := Nat.le_mul_of_pos_left _ (by decide : 0 < 4)
  have hlog : 32 ≤ Nat.log 2 (n + 16) :=
    Nat.le_log_of_pow_le (by decide) (hn.trans (Nat.le_add_right _ _))
  have hi : 16 ≤ halfLog n := by unfold halfLog; omega
  have hl := (show (16:ℝ) ≤ halfLog n by exact_mod_cast hi).trans (log_bounds n).1
  have valid : 4 * ell n ≤ n := valid_of_scale (by omega : 8 ≤ n) (by omega : 8 ≤ halfLog n)
  refine ⟨valid,cap hl ?_⟩
  have hr := (ratio_le_scale n _ (halfLog_pos n)).trans (log_bounds n).1
  exact (ContainerEntropy.container_size_le n (ell n) (Nat.succ_pos _) (by omega)).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hr 3) (by positivity))

theorem cutoff_scheduled (b : ℕ) (h : cutoff ≤ b) : scheduled b :=
  scheduled_of_log b (cutoff_ready b h).1

end Sudoku.Frontier.Offset
