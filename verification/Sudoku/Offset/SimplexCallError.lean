import Sudoku.Offset.SimplexCallLocal
import Sudoku.Offset.SimplexCallDirections
import Sudoku.Offset.SimplexTaperPacketSplit
import Mathlib.Data.Matrix.ColumnRowPartitioned

/-! Directional corrections for the original positions. Added rows
and columns receive no new error. In every site assignment the right
factor of the correction is the same. -/
namespace Sudoku.Frontier.SimplexCall
open Finset Matrix SimplexTaperPacket
noncomputable section

variable {W : Pool} {K I A P F : Type} [CommRing K] {u h S J R : ℕ}

variable [Fintype P] [Fintype F]

theorem Data.error (d : Data K P F (u+1) h) (S J : ℕ)
    (hr : 0 < R) (i : Fin (u+1)) (ε : K) (ha : ε ∣ d.a i)
    (hw : ∀ z, ε^R ∣ d.v z i - d.w z (d.g i)) :
    ∃ (U : Matrix (P × Slot (u+1) h S J) (Directions P F (u+1) h S J) K)
      (V : Matrix (Directions P F (u+1) h S J) (F × Slot (u+1) h S J) K),
      d.mat S J R = d.rest S J R i + U * V ∧ ∀ x j, ε ^ cost R j ∣ U x j := by
  classical
  let p (t : Fin (u+1)) := d.a t - (d.a t)^R
  have hb : ε^R ∣ (d.a i)^R := pow_dvd_pow_of_dvd ha R
  have hp : ε ∣ p i := dvd_sub ha ((dvd_pow_self ε (Nat.ne_of_gt hr)).trans hb)
  obtain ⟨L,Z,C,he⟩ := merge_split S J i d.U d.g d.a p d.v d.w R rfl (ε^R) hb hw
  refine ⟨fromCols (p i • L) (ε^R • C), fromRows Z 1, ?_, ?_⟩
  · rw [fromCols_mul_fromRows,Matrix.mul_one,Matrix.smul_mul,← add_assoc]
    exact he
  · intro x j
    cases j with
    | inl k =>
      change ε^1 ∣ (p i • L) x k
      rw [pow_one,Matrix.smul_apply,smul_eq_mul]
      exact dvd_mul_of_dvd_left hp _
    | inr k =>
      change ε^R ∣ (ε^R • C) x k
      exact dvd_mul_right _ _

variable {r : Route W I P F (u+1) h S J} {d : Data K P F (u+1) h}
  {M : Pick W → Matrix (I ⊕ A) (I ⊕ A) K}

theorem Fits.error (hm : Fits r d R M) (hr : 0 < R) (i : Fin (u+1)) (ε : K)
    (ha : ε ∣ d.a i) (hw : ∀ z, ε^R ∣ d.v z i - d.w z (d.g i)) :
    ∃ (U : Pick W → Matrix (I ⊕ A) (Directions P F (u+1) h S J) K)
      (V : Matrix (Directions P F (u+1) h S J) (I ⊕ A) K),
      (∀ a, M a = localM r d R i M a + U a * V) ∧
      Reads r.site U ∧ ∀ a x j, ε ^ cost R j ∣ U a x j := by
  obtain ⟨L,Z,he,hd⟩ := d.error S J hr i ε ha hw
  refine ⟨fun a => fromRows (L.submatrix (r.addr a) id) 0,
    fromCols (Z.submatrix id r.col) 0, ?_, ?_, ?_⟩
  · intro a
    ext x y
    rcases x with x|x <;> rcases y with y|y
    · rw [hm.main,he,Matrix.add_apply,Matrix.add_apply]
      rfl
    · rw [Matrix.add_apply,Matrix.mul_apply]
      simp only [fromCols_apply_inr,Matrix.zero_apply,mul_zero,sum_const_zero,add_zero]
      rfl
    · rw [Matrix.add_apply,Matrix.mul_apply]
      simp only [fromRows_apply_inr,Matrix.zero_apply,zero_mul,sum_const_zero,add_zero]
      rfl
    · rw [Matrix.add_apply,Matrix.mul_apply]
      simp only [fromRows_apply_inr,Matrix.zero_apply,zero_mul,sum_const_zero,add_zero]
      rfl
  · constructor
    · intro a b x h
      funext j
      change L (r.addr a x) j = L (r.addr b x) j
      rw [r.read a b x h]
    · intro a b x
      rfl
  · intro a x j
    cases x with
    | inl x => exact hd (r.addr a x) j
    | inr x => exact dvd_zero _

end
end Sudoku.Frontier.SimplexCall
