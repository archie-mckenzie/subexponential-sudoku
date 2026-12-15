import Sudoku.Offset.SimplexTaperShellPoly

/-! Commuting square-zero bit operators for the simplex taper. -/
namespace Sudoku.Frontier.SimplexTaperPacket

open Finset Function
noncomputable section

abbrev Word (u : ℕ) := Fin u → Bool
abbrev Slot (u h S J : ℕ) := Word u × SimplexTaperShellPoly.Key h S J

variable {u : ℕ}

/-- Tensor the rank-one signed bit difference with the identity
on all the remaining positions. -/
def bit (K : Type) [CommRing K] (i : Fin u) : Matrix (Word u) (Word u) K :=
  Matrix.of fun x y =>
    (if update x i false = y then 1 else 0) - (if update x i true = y then 1 else 0)

theorem bit_mul (K : Type) [CommRing K] (i : Fin u)
    (M : Matrix (Word u) (Word u) K) (x y : Word u) :
    (bit K i * M) x y = M (update x i false) y - M (update x i true) y := by
  simp [Matrix.mul_apply, bit, sub_mul, ite_mul, sum_sub_distrib]

theorem bit_sq (K : Type) [CommRing K] (i : Fin u) : bit K i * bit K i = 0 := by
  ext x y
  rw [bit_mul]
  simp [bit]

theorem bit_commute (K : Type) [CommRing K] (i j : Fin u) :
    bit K i * bit K j = bit K j * bit K i := by
  by_cases ne : i = j
  · rw [ne]
  ext x y
  rw [bit_mul, bit_mul]
  simp only [bit, Matrix.of_apply, Function.update_comm ne]
  abel

theorem bit_local (K : Type) [CommRing K] {i j : Fin u} (ne : i ≠ j)
    {x y : Word u} (diff : x j ≠ y j) : bit K i x y = 0 := by
  have no (b : Bool) : update x i b ≠ y := by
    intro e
    exact diff (by simpa [Function.update_of_ne ne.symm] using congrFun e j)
  simp [bit, no]

end
end Sudoku.Frontier.SimplexTaperPacket
