import Sudoku.Offset.SimplexModDirect

/-!
# Modular reconstruction from Taylor jets

First lift the rational identity on powers of the variable into the subring
of rationals with invertible denominators. Then map it into the coefficient
ring and use linearity to handle arbitrary polynomials of the required degree.
-/

namespace Sudoku.Frontier.SimplexModReconstruct

open Finset Polynomial SimplexModulus SimplexModReduce SimplexModDirect SimplexModInverse
noncomputable section

variable {u b : ℕ} {I : Type} [Fintype I] {K : Type*} [CommRing K]

local notation "D" => domain (modulus u b)

/-- Read the constant term using the modular weights in the given coefficient ring. -/
def reconstruct (φ : ZMod (modulus u b) →+* K) (t : I → ℕ) (H : ℕ)
    (z : I → SimplexJets.Jet K H) : K :=
  ∑ i, ∑ j ∈ range H, SimplexJets.coeff (z i) j * φ (eval 0 (kernelMod u b t H i j))

private theorem power_eq (φ : ZMod (modulus u b) →+* K) (t : I → ℕ)
    (ht : Function.Injective t) (le : ∀ i, t i ≤ u) (H n : ℕ)
    (hn : n < Fintype.card I * H) :
    (∑ i, ∑ j ∈ range H,
      (taylor (t i : K) (X ^ n)).coeff j * φ (eval 0 (kernelMod u b t H i j))) = (0 : K) ^ n := by
  let w (i : I) (j : ℕ) : D := scalar u b _ _ (weight b ht le H i j)
  have hw (i : I) (j : ℕ) :
      (D).subtype (w i j) = eval 0 (SimplexJets.kernel (rationalNodes t) H i j) := rfl
  have hd : (∑ i, ∑ j ∈ range H, (taylor (t i : D) (X ^ n)).coeff j * w i j) =
      (0 : D) ^ n := by
    apply (D).subtype_injective
    simp only [map_sum, map_mul, ← coeff_map, map_taylor, Polynomial.map_pow,
      Polynomial.map_X, map_natCast, map_pow, map_zero, hw]
    have hinj : Function.Injective (rationalNodes t) :=
      fun _ _ e => ht (Nat.cast_injective (R := ℚ) e)
    have q := congrArg (fun p : ℚ[X] => p.eval 0)
      (SimplexJets.rational_formula (rationalNodes t) hinj H (X ^ n)
        (by rwa [natDegree_X_pow]))
    simp only [eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X] at q
    refine Eq.trans ?_ q
    refine sum_congr rfl fun i _ => sum_congr rfl fun j hj => ?_
    rw [SimplexJets.coeff_jet _ _ (mem_range.mp hj)]
    rfl
  let ψ := φ.comp (reduce (modulus u b))
  have hψ (i : I) (j : ℕ) :
      ψ (w i j) = φ (eval 0 (kernelMod u b t H i j)) :=
    congrArg φ (reduce_scalar u b _ _ (weight b ht le H i j))
  simpa only [map_sum, map_mul, ← coeff_map, map_taylor, Polynomial.map_pow,
    Polynomial.map_X, map_natCast, map_pow, map_zero, hψ] using congrArg ψ hd

/-- The modular weights reconstruct over any commutative ring receiving the residues. -/
theorem reconstruct_eq (φ : ZMod (modulus u b) →+* K) (t : I → ℕ)
    (ht : Function.Injective t) (le : ∀ i, t i ≤ u) (H : ℕ) (f : K[X])
    (hf : f.natDegree < Fintype.card I * H) :
    reconstruct φ t H (fun i => SimplexJets.jet H (t i : K) f) = f.eval 0 := by
  refine induction_with_natDegree_le
    (fun p : K[X] => reconstruct φ t H (fun i => SimplexJets.jet H (t i : K) p) = p.eval 0)
    f.natDegree ?_ ?_ ?_ f le_rfl
  · simp [reconstruct, SimplexJets.coeff]
  · intro n r _ hn
    rw [eval_mul, eval_C, eval_pow, eval_X, ← power_eq φ t ht le H n (lt_of_le_of_lt hn hf)]
    unfold reconstruct
    rw [Finset.mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine sum_congr rfl fun j hj => ?_
    rw [SimplexJets.coeff_jet _ _ (mem_range.mp hj), taylor_mul, taylor_C,
      Polynomial.coeff_C_mul, mul_assoc]
  · intro p q _ _ hp hq
    simp only [reconstruct, map_add, SimplexJets.coeff_add, add_mul, sum_add_distrib, eval_add] at *
    rw [hp, hq]

end
end Sudoku.Frontier.SimplexModReconstruct
