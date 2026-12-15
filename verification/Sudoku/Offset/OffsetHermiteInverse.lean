import Sudoku.Offset.OffsetHermiteDefs
import Mathlib.Algebra.Ring.GeomSum

/-! A scalar inverse of a difference of nodes gives a finite geometric
inverse in the truncated Taylor ring, including over composite moduli. -/
namespace Sudoku.Frontier.Offset.Hermite
open Polynomial SimplexJets Finset
noncomputable section

variable {K : Type} [CommRing K] {v : ℕ}

theorem factor_spec (H : ℕ) (x y a : K) (h : (x - y) * a = 1) :
    jet H x (X - C y) * factor H a = 1 := by
  let c := algebraMap K (Jet K H) a
  let z := 0 - eps K H * c
  have hz : z ^ H = 0 := by
    rw [show z = (-1) * (eps K H * c) by simp [z], mul_pow, mul_pow, eps_pow,
      zero_mul, mul_zero]
  have he : jet H x (X - C y) * c = 1 - z := by
    have hmap := congrArg (algebraMap K (Jet K H)) h
    rw [map_mul, map_sub, map_one] at hmap
    rw [map_sub, jet_X, jet_C]
    unfold z c
    linear_combination hmap
  change jet H x (X - C y) * (c * ∑ j : Fin H, z ^ j.val) = 1
  rw [← mul_assoc, he, mul_comm, Fin.sum_univ_eq_sum_range,
    geom_sum_mul_neg, hz, sub_zero]

theorem inverse (t : Fin v → K) (H : ℕ) (inv : Fin v → Fin v → K)
    (hu : ∀ i j, j ≠ i → (t i - t j) * inv i j = 1)
    (i : Fin v) (z : Jet K H) :
    jet H (t i) (block t H i) * weight t H inv i z = z := by
  rw [block, weight, map_prod, mul_left_comm, ← prod_mul_distrib]
  refine (congrArg (z * ·) (prod_eq_one ?_)).trans (mul_one z)
  intro j _
  by_cases hji : j = i
  · simp only [hji, ↓reduceIte, map_one, mul_one]
  · rw [ite_eq_right hji, ite_eq_right hji, map_pow, ← mul_pow,
      factor_spec H _ _ _ (hu i j hji), one_pow]

end
end Sudoku.Frontier.Offset.Hermite
