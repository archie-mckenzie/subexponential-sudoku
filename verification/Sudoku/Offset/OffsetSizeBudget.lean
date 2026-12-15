import Sudoku.Offset.OffsetSizeStage
import Sudoku.Digits.Bounds.NativeAlgebra
import Sudoku.Offset.SimplexRateSharp

/-! One common numerical bound for the fixed bit programs. The
asymptotics concern the envelope only. Each program must separately
supply a Fast proof, with one polynomial degree uniform across indices. -/
namespace Sudoku.Frontier.Offset.Size
open SimplexSearch SimplexRate

noncomputable def T (b : ℕ) : ℕ := expanded 64 1 0 b

theorem budget : NativeAlgebra.Budget target T :=
  expanded_sharp 64 le_rfl 1 0

theorem factor (b : ℕ) :
    T b = 2^(b^3) * (SimplexSweep.work b * (1 + (1+b^6)*2^SimplexSearch.queryBits b)) := by
  simp only [T, expanded, one_mul, pow_zero]
  rfl

theorem cubic_le (b : ℕ) : 2^(b^3) ≤ T b := by
  rw [factor]
  exact Nat.le_mul_of_pos_right _ (Nat.mul_pos (SimplexSweep.work_pos b) (by positivity))

theorem side_le (b : ℕ) : b ≤ T b :=
  (Nat.le_self_pow (by decide : 3 ≠ 0) b).trans (Nat.lt_two_pow_self.le.trans (cubic_le b))

theorem work_le (b : ℕ) : SimplexSweep.work b ≤ T b := by
  rw [factor]
  exact (Nat.le_mul_of_pos_right _ (by positivity : 0 < 1 + (1+b^6)*2^SimplexSearch.queryBits b)).trans
    (Nat.le_mul_of_pos_left _ (by positivity))

theorem tree_le (b : ℕ) : SimplexSweep.treeCap b ≤ T b := by
  have h := (SimplexSweep.base_bounds b).2.2.2.2.1
  exact ((h.trans (Nat.le_self_pow (by decide : 24 ≠ 0) _)).trans
    (Nat.le_mul_of_pos_left _ (by positivity : 0 < 100 + SimplexSweepGreedy.coefficient))).trans
    (work_le b)

theorem query_le (b : ℕ) : 2^SimplexSearch.queryBits b ≤ T b := by
  rw [factor]
  refine le_trans ?_ (Nat.le_mul_of_pos_left _ (by positivity))
  exact ((Nat.le_mul_of_pos_left _ (by positivity : 0 < 1+b^6)).trans
    (Nat.le_add_left _ 1)).trans (Nat.le_mul_of_pos_left _ (SimplexSweep.work_pos b))

theorem base_le (b : ℕ) : 2^(SimplexRate.baseBits (SimplexSize.kOf b) b) ≤ T b :=
  (Nat.pow_le_pow_right (by decide : 0 < 2) (show
    SimplexRate.baseBits (SimplexSize.kOf b) b ≤ SimplexSearch.queryBits b from
    Nat.le_add_right _ _)).trans (query_le b)

variable {b : ℕ}
local notation "κ" => SimplexSize.kOf b
local notation "U" => SimplexSize.u κ
local notation "A" => SimplexSize.S 64 κ

theorem leaf_le (ok : ready b) {w n : ℕ}
    (hw : w ≤ 2^(U - SimplexSize.depth κ)) (hn : n ≤ b/2^U + 1) :
    (b^2)^(w*(n*b^3)) ≤ T b := by
  have lo := SimplexSize.log_bounds ok.1
  exact (leaf_bits (large ok) lo.1 lo.2 hw hn).trans
    ((Nat.pow_le_pow_right (by decide : 0 < 2)
      (Nat.le_mul_of_pos_left _ (by decide : 0 < 2))).trans (base_le b))

theorem site_le (ok : ready b) : (b^2)^((b/2^U + 1)*b^3) ≤ T b := by
  simpa only [one_mul] using leaf_le ok
    (show 1 ≤ 2^(U - SimplexSize.depth κ) from Nat.one_le_pow _ _ (by decide))
    (le_refl (b/2^U + 1))

theorem shell_le (ok : ready b) : 2^A ≤ T b :=
  (Nat.pow_le_pow_right (by decide : 0 < 2)
    ((Nat.le_add_right A _).trans (shell_bound ok))).trans (cubic_le b)

theorem box_le (ok : ready b) : (A+1)^(SimplexSize.h κ) ≤ T b := by
  have hu : U + 1 ≤ b := Nat.lt_two_pow_self.trans_le
    ((Nat.pow_le_pow_right (by decide : 0 < 2) (show U ≤ 16*U by omega)).trans
      (SimplexSize.side_lower (SimplexSize.log_bounds ok.1).1))
  have hh : SimplexSize.h κ ≤ b := Nat.succ_le_succ (Nat.div_le_self _ _) |>.trans hu
  have hj : SimplexSize.J κ / SimplexSize.q 64 κ ≤ b :=
    (Nat.div_le_self _ _).trans <| (Nat.div_le_self _ _).trans <|
      (SimplexSize.dyadic_square κ).trans <| (Nat.le_succ _).trans hu
  have ha : A ≤ b^2 := by rw [sq]; exact Nat.mul_le_mul hh hj
  calc
    _ ≤ (2^(b^2))^(SimplexSize.h κ) :=
      Nat.pow_le_pow_left ((Nat.succ_le_succ ha).trans Nat.lt_two_pow_self) _
    _ ≤ (2^(b^2))^b := Nat.pow_le_pow_right (by positivity) hh
    _ = 2^(b^3) := by rw [← pow_mul,pow_succ b 2]
    _ ≤ _ := cubic_le b

theorem factorial_le (ok : ready b) : Nat.factorial U ≤ T b :=
  (factorial_bound ok).trans (cubic_le b)

section Families
variable {ι : Type} (b : ι → ℕ)

theorem small_side : Small (fun i => T (b i)) b := (Small.base _).mono fun _ => side_le _

theorem small_cubic : Small (fun i => T (b i)) (fun i => 2^(b i ^ 3)) :=
  (Small.base _).mono fun _ => cubic_le _

theorem small_query : Small (fun i => T (b i)) (fun i => 2^(SimplexSearch.queryBits (b i))) :=
  (Small.base _).mono fun _ => query_le _

variable (good : ∀ i, ready (b i))
include good

theorem small_site : Small (fun i => T (b i))
    (fun i => (b i ^ 2)^((b i/2^(SimplexSize.u (SimplexSize.kOf (b i)))+1)*(b i)^3)) :=
  (Small.base _).mono fun i => site_le (good i)

theorem small_box : Small (fun i => T (b i))
    (fun i => (SimplexSize.S 64 (SimplexSize.kOf (b i))+1)^(SimplexSize.h (SimplexSize.kOf (b i)))) :=
  (Small.base _).mono fun i => box_le (good i)

end Families
end Sudoku.Frontier.Offset.Size
