import Sudoku.Offset.SparseWalshGap
import Sudoku.Offset.SharedColumnModes
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.Matrix.Polynomial

/-! Degree of a minor under simultaneous polynomial translations.
A degree bound on the individual entries would lose the cancellation
from repeated input or output monomials in a determinant. -/

namespace Sudoku.Frontier.SparseWalshMinor
open Finset Matrix Polynomial SparseWalshGap
noncomputable section

variable {I J K A : Type} [Fintype I] [Fintype J] [DecidableEq J] [Fintype A] [Field K]

/-- Expand a constant linear combination in each column and retain
only the terms using distinct columns. -/
private theorem combine (U : J → A → K[X]) (C₀ : J → A → K) (D : ℕ)
    (h : ∀ p : J → A, Function.Injective p →
       (Matrix.of fun x y => U x (p y)).det.natDegree ≤ D) :
    (Matrix.of fun x y => ∑ a, C (C₀ y a) * U x a).det.natDegree ≤ D := by
  classical
  rw [SharedColumnJoin.expand (fun x y a => C (C₀ y a) * U x a)]
  refine natDegree_sum_le_of_forall_le _ _ fun p _ => ?_
  let M : Matrix J J K[X] := Matrix.of fun x y => U x (p y)
  change (Matrix.of fun x y => C (C₀ y (p y)) * M x y).det.natDegree ≤ D
  rw [det_mul_row (fun y => C (C₀ y (p y))) M, ← map_prod]
  refine (natDegree_C_mul_le _ _).trans ?_
  by_cases hp : Function.Injective p
  · exact h p hp
  · unfold Function.Injective at hp
    push Not at hp
    obtain ⟨a,b,e,ne⟩ := hp
    have hz : M.det = 0 := det_zero_of_column_eq ne (by
      intro i
      simp only [M, Matrix.of_apply, e])
    simp [hz]

/-- Factor of the coefficient of output monomial b in translated input a. -/
def factor (z : K[X]) (a b : Bool) : K[X] :=
  if b then if a then 1 else 0 else if a then -z else 1

def translate (z : I → K[X]) (a b : I → Bool) : K[X] :=
  ∏ i, factor (z i) (a i) (b i)

/-- Each nonzero coefficient has degree at most the weight lost. -/
theorem drop (z : I → K[X]) (d : I → ℕ)
    (hz : ∀ i, (z i).natDegree ≤ d i) (a b : I → Bool) (h : translate z a b ≠ 0) :
    (translate z a b).natDegree + weight d b ≤ weight d a := by
  unfold translate at h ⊢
  refine (Nat.add_le_add_right (natDegree_prod_le _ _) _).trans ?_
  unfold weight
  rw [← sum_add_distrib]
  refine sum_le_sum fun i hi => ?_
  have hi' := (prod_ne_zero_iff.mp h) i hi
  cases ha : a i <;> cases hb : b i <;>
    simp [factor, ha, hb, hz i] at hi' ⊢

variable [DecidableEq I]

/-- The degree bound for arbitrary unshifted sets of rows and columns
in the translation matrix. -/
theorem translationMinor (z : I → K[X]) (d : I → ℕ) (hz : ∀ i, (z i).natDegree ≤ d i)
    (p q : J → (I → Bool)) (hp : Function.Injective p) (hq : Function.Injective q) :
    (Matrix.of fun x y => translate z (p x) (q y)).det.natDegree ≤
      ⌊cap d (Fintype.card J)⌋₊ := by
  rw [det_apply]
  refine natDegree_sum_le_of_forall_le _ _ fun σ _ => (natDegree_smul_le _ _).trans ?_
  simp only [Matrix.of_apply]
  by_cases hh : ∏ j, translate z (p (σ j)) (q j) = 0
  · simp [hh]
  have loss := sum_le_sum (s := univ) fun j hj =>
    drop z d hz (p (σ j)) (q j) (prod_ne_zero_iff.mp hh j hj)
  rw [sum_add_distrib, Equiv.sum_comp σ (fun j => weight d (p j))] at loss
  refine (natDegree_prod_le _ _).trans (Nat.le_floor ?_)
  apply le_trans _ (gap d p q hp hq)
  rw [le_sub_iff_add_le, ← Nat.cast_add]
  exact_mod_cast loss

def monomialValue (x : I → K) (b : I → Bool) : K := ∏ i, if b i then x i else 1

def shifted (x : I → K) (z : I → K[X]) (a : I → Bool) : K[X] :=
  ∏ i, if a i then C (x i) - z i else 1

theorem expandShift (x : I → K) (z : I → K[X]) (a : I → Bool) :
    shifted x z a =
      ∑ b, C (monomialValue x b) * translate z a b := by
  let g (i : I) (b : Bool) := C (if b then x i else 1) * factor (z i) (a i) b
  calc
    _ = ∏ i, ∑ b, g i b := by
      refine prod_congr rfl fun i _ => ?_
      rw [Fintype.sum_bool]
      cases h : a i <;> simp [g, h, factor, sub_eq_add_neg]
    _ = _ := by
      rw [Fintype.prod_sum g]
      refine sum_congr rfl fun b _ => ?_
      simp only [g, monomialValue, translate, map_prod, prod_mul_distrib]

/-- The output of a table of multilinear polynomials evaluated at
points translated along a single polynomial curve. -/
def kernel (x : J → I → K) (z : I → K[X]) (c : J → (I → Bool) → K) : Matrix J J K[X] :=
  Matrix.of fun r y => ∑ a, C (c y a) * shifted (x r) z a

/-- The degree depends on the size of the minor and the weighted
logarithmic ratio of slot count to minor size. -/
theorem shiftedMinor (x : J → I → K) (z : I → K[X]) (d : I → ℕ)
    (hz : ∀ i, (z i).natDegree ≤ d i) (c : J → (I → Bool) → K) :
    ((kernel x z c).det.natDegree : ℝ) ≤ cap d (Fintype.card J) := by
  have hc : 0 ≤ cap d (Fintype.card J) := by unfold cap; positivity
  refine le_trans ?_ (Nat.floor_le hc)
  apply Nat.cast_le.mpr
  refine combine (fun r a => shifted (x r) z a) c _ fun p hp => ?_
  rw [← Matrix.det_transpose]
  have h := combine (fun y b => translate z (p y) b) (fun r b => monomialValue (x r) b) _
    (fun q hq => translationMinor z d hz p q hp hq)
  have e : (Matrix.of fun r y => shifted (x r) z (p y))ᵀ =
      Matrix.of fun y r => shifted (x r) z (p y) := by ext; rfl
  rw [e]
  simpa only [← expandShift] using h

theorem powers (x : J → I → K) (d : I → ℕ) (c : J → (I → Bool) → K) :
    ((kernel x (fun i => X ^ d i) c).det.natDegree : ℝ) ≤ cap d (Fintype.card J) :=
  shiftedMinor x _ d (fun i => (natDegree_X_pow (d i)).le) c

end
end Sudoku.Frontier.SparseWalshMinor
