import Sudoku.Offset.SparseWalshRotation

/-! One node of the conjugated translation on a finite polynomial space.
The other bits survive in L and U. Only U must be independent of the
displacement for the collection of boundary rows to be shared. -/
namespace Sudoku.Frontier.SimplexTaperKernel
open Matrix Finset
variable {K I : Type*} [CommRing K] [Fintype I] [DecidableEq I]
local notation "Mat" => Matrix I I K

def defect (X T : Mat) (w : K) := X * T - T * X + w • T

/-- The middle factor, including its exact higher-order remainder.
This identity also works over the truncated ancestor coefficient ring. -/
theorem node (N X T : Mat) (a w : K) (r : ℕ)
    (sq : N * N = 0) (nx : N * X = X * N) (nt : N * T = T * N) :
    let p := a - a^r
    (1 + (a*w) • N) * (1 + p • (N*X)) * T * (1 - p • (N*X)) =
      T + p • (N * defect X T w) + (a^r*w) • (N*T) := by
  dsimp only
  have hn : N * (N * X) = 0 := by rw [← mul_assoc, sq, zero_mul]
  have h1 : N * (T * (N * X)) = 0 := by rw [← mul_assoc, nt, mul_assoc, hn, mul_zero]
  have h2 : N * (X * (T * (N * X))) = 0 := by
    rw [← mul_assoc, show N * X = X * N from nx, mul_assoc, ← nx, h1, mul_zero]
  simp only [defect, add_mul, mul_add, sub_mul, mul_sub, Matrix.smul_mul,
    Matrix.mul_smul, one_mul, mul_one, mul_assoc, h2, h1, hn, smul_zero,
    zero_mul, smul_sub, sub_smul, smul_add, mul_smul]
  rw [← mul_assoc T N X, ← nt, mul_assoc]
  abel

omit [DecidableEq I] in
/-- A projected multiplication X has zero defect on a column v whenever
multiplication there stays inside the finite space.  Translation B
preserves the entire finite space. -/
theorem interior {V : Type*} [AddCommGroup V] [Module K V]
    (e : (I → K) →ₗ[K] V) (π : V →ₗ[K] (I → K)) (pe : ∀ y, π (e y) = y)
    (A B : V →ₗ[K] V) (X T : Mat) (w : K)
    (proj : ∀ y, X *ᵥ y = π (A (e y)))
    (stable : ∀ y, e (T *ᵥ y) = B (e y))
    (law : ∀ z, B (A z) = A (B z) + w • B z)
    (v : I → K) (inside : e (X *ᵥ v) = A (e v)) :
    defect X T w *ᵥ v = 0 := by
  have t : ∀ y, T *ᵥ y = π (B (e y)) := fun y => by rw [← stable, pe]
  rw [defect, add_mulVec, sub_mulVec, smul_mulVec, ← mulVec_mulVec, ← mulVec_mulVec,
    proj (T *ᵥ v), stable, t (X *ᵥ v), inside, law, map_add, map_smul, ← t]
  abel

/-- The exceptional set is fixed before choosing a translation. The rows
of U on that set serve all translations simultaneously. -/
theorem boundary (E : Finset I) (L X T U : Mat) (w : K)
    (good : ∀ j ∉ E, defect X T w *ᵥ Pi.single j 1 = 0)
    (i k : I) :
    (L * defect X T w * U) i k =
      ∑ j ∈ E, (L * defect X T w) i j * U j k := by
  rw [Matrix.mul_apply]
  symm
  refine sum_subset (subset_univ _) fun j _ hj => ?_
  have zeroCol : ∀ l, defect X T w l j = 0 := fun l => by
    simpa [mulVec, dotProduct, Pi.single_apply] using congrFun (good j hj) l
  simp [Matrix.mul_apply, zeroCol]

end Sudoku.Frontier.SimplexTaperKernel
