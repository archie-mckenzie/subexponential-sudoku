import Sudoku.Offset.SimplexModConstants
import Sudoku.Offset.SimplexModInverse
import Sudoku.Offset.SimplexModPolynomial

/-!
Explicit modular interpolation constants. All products and quotients
in invNat use natural numbers. The interpolation itself uses only
commutative ring operations and monic remainder in the residue ring.
-/
namespace Sudoku.Frontier.SimplexModDirect

open Finset Polynomial SimplexModInverse SimplexModulus SimplexModReduce SimplexModPolynomial
open scoped Classical
noncomputable section

variable (u b : ℕ) {I : Type} [Fintype I]

local notation "D" => domain (modulus u b)
local notation "Z" => ZMod (modulus u b)

def Corresponds (p : ℚ[X]) (q : Polynomial Z) : Prop :=
  ∃ a : Polynomial D, a.map (D).subtype = p ∧ a.map (reduce _) = q

theorem Corresponds.coeff {p : ℚ[X]} {q : Polynomial Z}
    (h : Corresponds u b p q) (n : ℕ) : Represents (p.coeff n) (q.coeff n) := by
  obtain ⟨a,rfl,rfl⟩ := h
  rw [coeff_map,coeff_map]
  exact reduced (a.coeff n)

def rationalNodes (t : I → ℕ) : I → ℚ := fun i => t i

def interpolate (t : I → ℕ) (H : ℕ) (a : I → Polynomial Z) : Polynomial Z :=
  interp (fun i => (t i : Z)) (fun i j => invDiff u b (t i) (t j)) H a

def basisMod (t : I → ℕ) (R : ℕ) (i : I) : Polynomial Z :=
  interpolate u b t R fun j => if j = i then 1 else 0

def kernelMod (t : I → ℕ) (H : ℕ) (i : I) (j : ℕ) : Polynomial Z :=
  interpolate u b t H fun k => if k = i then (X - C (t i : Z)) ^ j else 0

def resetMod (t : I → ℕ) (R : ℕ) : Polynomial Z :=
  (∏ i, (X - C (t i : Z)) ^ R) * C (∏ i, (-invNat u b (t i)) ^ R)

variable {u} {t : I → ℕ}
    (ht : Function.Injective t) (le : ∀ i, t i ≤ u)

omit [Fintype I] in
private theorem inj (ht : Function.Injective t) : Function.Injective (rationalNodes t) :=
  fun _ _ h => ht (Nat.cast_injective (R := ℚ) h)

include ht le in
theorem interpolation (H : ℕ) (a : I → Polynomial D) (f : ℚ → ℚ[X])
    (ha : ∀ i, (a i).map (D).subtype = f (rationalNodes t i)) :
    Corresponds u b (WalshHermite.interp (univ.image (rationalNodes t)) H f)
      (interpolate u b t H fun i => (a i).map (reduce _)) := by
  let z (i j : I) : D := scalar u b _ _ (invDiff_rep u b (le i) (le j))
  refine ⟨interp (fun i => (t i : D)) z H a,?_,?_⟩
  · rw [map_interp,← rational (rationalNodes t) H f (inj ht)]
    simp only [map_natCast,ha]
    rfl
  · have rz (i j : I) : reduce _ (z i j) = invDiff u b (t i) (t j) :=
      reduce_scalar _ _ _ _ _
    rw [map_interp]
    simp only [map_natCast,rz,interpolate]

include ht le in
theorem basis (R : ℕ) (i : I) :
    Corresponds u b (SimplexTaperHermite.basis (rationalNodes t) R i)
      (basisMod u b t R i) := by
  let a : I → Polynomial D := fun j => if j = i then 1 else 0
  have eq : (fun j => (a j).map (reduce _)) =
      (fun j => if j = i then (1 : Polynomial Z) else 0) := by
    funext j
    by_cases h : j = i <;> simp [a,h]
  unfold SimplexTaperHermite.basis basisMod
  rw [← eq]
  refine interpolation b ht le R a _ fun j => ?_
  by_cases h : j = i <;> simp [a,(inj ht).eq_iff,h]

include ht le in
theorem kernel (H : ℕ) (i : I) (j : ℕ) :
    Corresponds u b (SimplexJets.kernel (rationalNodes t) H i j)
      (kernelMod u b t H i j) := by
  let a : I → Polynomial D := fun k => if k = i then (X - C (t i : D)) ^ j else 0
  have eq : (fun k => (a k).map (reduce _)) =
      (fun k => if k = i then (X - C (t i : Z)) ^ j else 0) := by
    funext k
    by_cases h : k = i <;> simp [a,h]
  unfold SimplexJets.kernel kernelMod
  rw [← eq]
  refine interpolation b ht le H a _ fun k => ?_
  by_cases h : k = i <;> simp [a,(inj ht).eq_iff,h]
  rfl

include le in
theorem reset (R : ℕ) :
    Corresponds u b (SimplexTaperHermite.reset (rationalNodes t) R)
      (resetMod u b t R) := by
  let z (i : I) : D := scalar u b _ _ (invNat_rep u b (le i))
  refine ⟨(∏ i, (X - C (t i : D)) ^ R) * C (∏ i, (-z i) ^ R),?_,?_⟩
  · have rz (i : I) : (D).subtype (z i) = (rationalNodes t i)⁻¹ := rfl
    simp only [Polynomial.map_mul, Polynomial.map_prod, Polynomial.map_pow,
      Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
    simp only [map_prod, map_pow,
      map_neg,map_natCast,rz, SimplexTaperHermite.reset, SimplexTaperHermite.vanish,
      WalshHermite.pointPower, eval_prod, eval_pow, eval_sub, eval_X, eval_C, zero_sub,
      ← prod_inv_distrib, ← inv_pow,inv_neg]
    rfl
  · have rz (i : I) : reduce _ (z i) = invNat u b (t i) := reduce_scalar _ _ _ _ _
    simp only [Polynomial.map_mul, Polynomial.map_prod, Polynomial.map_pow,
      Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
    simp only [map_prod, map_pow,
      map_neg,map_natCast,rz,resetMod]

include ht le in
theorem weight (H : ℕ) (i : I) (j : ℕ) :
    Represents (eval 0 (SimplexJets.kernel (rationalNodes t) H i j))
      (eval 0 (kernelMod u b t H i j)) := by
  rw [← coeff_zero_eq_eval_zero,← coeff_zero_eq_eval_zero]
  exact Corresponds.coeff u b (kernel b ht le H i j) 0

end
end Sudoku.Frontier.SimplexModDirect
