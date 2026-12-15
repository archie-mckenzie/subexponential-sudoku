import Sudoku.Offset.WalshHermite

/-!
# Hermite interpolation with explicit reciprocal labels

Indexing the nodes before changing coefficients keeps all products and sums
over the same finite sets. The construction needs only ring operations and
remainder by a monic polynomial once the labels are supplied.
-/

namespace Sudoku.Frontier.SimplexModPolynomial

open Finset Polynomial
open scoped Classical
noncomputable section

variable {I R S : Type} [Fintype I] [CommRing R] [CommRing S]

/-- The diagonal labels never enter this product. -/
def basis (t : I → R) (inv : I → I → R) (i : I) : R[X] :=
  ∏ j ∈ univ.erase i, C (inv i j) * (X - C (t j))

def indicator (t : I → R) (inv : I → I → R) (h : ℕ) (i : I) : R[X] :=
  1 - (1 - (basis t inv i) ^ h) ^ h

def vanish (t : I → R) (h : ℕ) : R[X] :=
  ∏ i, (X - C (t i)) ^ h

theorem monic_vanish (t : I → R) (h : ℕ) : (vanish t h).Monic :=
  monic_prod_of_monic _ _ fun i _ => (monic_X_sub_C (t i)).pow h

/-- The supplied labels stand for reciprocals of differences of nodes. -/
def interp (t : I → R) (inv : I → I → R) (h : ℕ) (a : I → R[X]) : R[X] :=
  (∑ i, indicator t inv h i * a i) %ₘ vanish t h

/-- Ring maps preserve the construction, even if some nodes have equal images. -/
theorem map_interp (f : R →+* S) (t : I → R) (inv : I → I → R) (h : ℕ) (a : I → R[X]) :
    (interp t inv h a).map f =
      interp (fun i => f (t i)) (fun i j => f (inv i j)) h (fun i => (a i).map f) := by
  unfold interp
  rw [map_modByMonic f (monic_vanish t h)]
  simp only [indicator, basis, vanish, Polynomial.map_sum, Polynomial.map_prod,
    Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_one,
    Polynomial.map_X, Polynomial.map_C]

theorem basis_rational (t : I → ℚ) (ht : Function.Injective t) (i : I) :
    basis t (fun i j => (t i - t j)⁻¹) i = Lagrange.basis (univ.image t) id (t i) := by
  rw [Lagrange.basis, ← image_erase ht, prod_image ht.injOn]
  rfl

/-- Specializing the labels at distinct rational nodes recovers the original formula. -/
theorem rational (t : I → ℚ) (h : ℕ) (a : ℚ → ℚ[X]) (ht : Function.Injective t) :
    interp t (fun i j => (t i - t j)⁻¹) h (fun i => a (t i)) =
      WalshHermite.interp (univ.image t) h a := by
  rw [interp, modByMonic_eq_mod _ (monic_vanish t h), WalshHermite.interp,
    sum_image ht.injOn, prod_image ht.injOn]
  simp only [indicator, basis_rational t ht, WalshHermite.indicator, vanish,
    WalshHermite.pointPower]

end
end Sudoku.Frontier.SimplexModPolynomial
