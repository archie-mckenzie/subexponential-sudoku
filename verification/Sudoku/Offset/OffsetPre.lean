import Sudoku.Offset.OffsetPreBank
import Sudoku.Offset.RefinedRaw
import Sudoku.Offset.SimplexSweepSharp

/-! Uniform raw-query preprocessing for the offset algorithm. This is a
finite source program on exactly the header and mask supplied by the
recovery controller. The estimate counts all emitted records. -/
namespace Sudoku.Frontier.OffsetPre

open Filter PackedExceptionSchedule SimplexRate
open private fingerprint_upper from Sudoku.Offset.PackedExceptionSchedule
open private comparison tends from Sudoku.Offset.SimplexSweepSharp

theorem ell_pos (n : ℕ) : 0 < ell n := Nat.succ_pos _

theorem eventually_valid : ∀ᶠ b : ℕ in atTop, 4 * ell (4*b^4) ≤ 4*b^4 :=
  (tends.eventually admissible).mono fun _ h => h.2

theorem eventually_nonneg : ∀ᶠ b : ℕ in atTop, 0 ≤ target b := by
  filter_upwards [SimplexSweepSharp.bound] with b hb
  have low := Real.log_nonneg (le_add_of_nonneg_left
    (Nat.cast_nonneg (SimplexSweep.work b) : (0:ℝ) ≤ SimplexSweep.work b))
  linarith

theorem eventually_count_le : ∀ᶠ b : ℕ in atTop,
    (SubsetTargetProgram.targetCount (4*b^4) (4*ell (4*b^4)) : ℝ) ≤
      Real.exp (256 * target b) := by
  filter_upwards [eventually_valid, tends.eventually fingerprint_upper, comparison] with b hv hf hc
  let n := 4*b^4
  have cap : SubsetTargetProgram.targetCount n (4*ell n) ≤ degree n ^ ell n :=
    (ContainerEntropy.four_uniform_budget n (ell n) (ell_pos _) hv).le
  have hp : 0 < ((degree n ^ ell n : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (pow_pos (ContainerEntropy.degree_pos _ _) _)
  refine (Nat.cast_le (α := ℝ).mpr cap).trans ((Real.log_le_iff_le_exp hp).mp ?_)
  refine hf.trans ?_
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left hc (by norm_num : (0:ℝ) ≤ 64)).trans_eq (by ring))
  unfold SimplexSweepSharp.core
  exact le_of_eq (by ring)

theorem count_majorized : DigitBatchRate.Majorized target (fun b =>
    (SubsetTargetProgram.targetCount (4*b^4) (4*ell (4*b^4)) : ℝ)) :=
  ⟨1,256,0,zero_lt_one,by norm_num,by simpa using eventually_count_le⟩

noncomputable def generator : RefinedRaw.Generator ell target :=
  RefinedRaw.ofBank ell target (fun n => Nat.succ_le_succ (Nat.div_le_self n _))
    bank bankTime bank_spec bank_poly eventually_nonneg count_majorized

theorem generator_program : generator.program = RawProgram.program bank := rfl

end Sudoku.Frontier.OffsetPre
