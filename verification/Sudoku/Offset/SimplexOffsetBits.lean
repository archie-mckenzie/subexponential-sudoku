import Mathlib

/-! At the root of the simplex taper, a product of square-zero bit shears
has a unique maximum-weight column in each row. -/

namespace Sudoku.Frontier.SimplexOffsetBits

open Finset

abbrev Word (u : ℕ) := Fin u → Bool

variable {u : ℕ}

def wt (x : Word u) : ℕ := (univ.filter fun i => x i = true).card

def xor (x w : Word u) : Word u := fun i => Bool.xor (x i) (w i)

theorem xor_left (w x x' : Word u) : xor x w = xor x' w → x = x' := by
  intro h
  funext i
  have hi := congrFun h i
  cases hw : w i <;> simpa [xor, hw] using hi

theorem xor_cancel (x w : Word u) : xor x (xor x w) = w := by
  funext i
  cases hx : x i <;> simp [xor, hx]

theorem xor_zero (x : Word u) : xor x (fun _ => false) = x := by
  funext i
  simp [xor]

/-- In the order false, true the two rows are both (1, -1). -/
def N : Matrix Bool Bool ℚ := Matrix.of fun _ y => if y then -1 else 1

theorem N_sq : N * N = 0 := by
  ext x y
  simp [Matrix.mul_apply, N]

def shear (w : Bool) : Matrix Bool Bool ℚ := 1 + (if w then (1 : ℚ) else 0) • N

/-- Entry of the tensor product, with the request word as row index. -/
def bitKernel (x W y : Word u) : ℚ := ∏ i, shear (W i) (x i) (y i)

private theorem shear_diag (x w : Bool) : shear w x (Bool.xor x w) ^ 2 = 1 := by
  cases x <;> cases w <;> norm_num [shear, N, Matrix.one_apply]

theorem diag (x W : Word u) : bitKernel x W (xor x W) ^ 2 = 1 := by
  rw [bitKernel, ← prod_pow]
  exact prod_eq_one fun i _ => shear_diag (x i) (W i)

private theorem shear_support (x w : Bool) : shear w x true ≠ 0 → Bool.xor x w = true := by
  cases x <;> cases w <;> norm_num [shear, N, Matrix.one_apply]

theorem support (x W y : Word u) (h : bitKernel x W y ≠ 0) :
    (univ.filter fun i => y i = true) ⊆ (univ.filter fun i => xor x W i = true) := by
  intro i hi
  obtain ⟨hi, hy⟩ := mem_filter.mp hi
  refine mem_filter.mpr ⟨hi, shear_support (x i) (W i) ?_⟩
  rw [← hy]
  exact prod_ne_zero_iff.mp h i hi

theorem below (x W y : Word u) : bitKernel x W y ≠ 0 → wt y ≤ wt (xor x W) :=
  fun h => card_le_card (support x W y h)

theorem strict (x W y : Word u) : bitKernel x W y ≠ 0 → wt y = wt (xor x W) → y = xor x W := by
  intro h hw
  have he := eq_of_subset_of_card_le (support x W y h) hw.ge
  funext i
  apply Bool.eq_iff_iff.mpr
  simpa using Finset.ext_iff.mp he i

end Sudoku.Frontier.SimplexOffsetBits
