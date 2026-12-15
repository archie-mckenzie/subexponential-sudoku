import Sudoku.Offset.SimplexModTransport
import Sudoku.Offset.SimplexModReconstruct

/-! The varying translation and the motion over an arbitrary algebra
receiving the composite residues. This includes every further stage
of the jet tower. -/
namespace Sudoku.Frontier.SimplexModVary

open Finset Polynomial SimplexModulus SimplexModInverse SimplexModDirect SimplexJets
open scoped Classical
noncomputable section

variable {u b : ℕ} {K : Type*} [CommRing K]
local notation "Z" => ZMod (modulus u b)

def extend (φ : Z →+* K) (H : ℕ) : Z →+* Jet K H :=
  (algebraMap K (Jet K H)).comp φ

theorem reciprocal (φ : Z →+* K) {n : ℕ} (hn : 0 < n) (le : n ≤ u) :
    (n : K) * φ (invNat u b n) = 1 := by
  have h : (n : Z) * invNat u b n = 1 := by
    let x := scalar u b _ _ (invNat_rep u b le)
    have e : (n : SimplexModReduce.domain (modulus u b)) * x = 1 := by
      apply Subtype.ext
      change (n : ℚ) * (n : ℚ)⁻¹ = 1
      exact mul_inv_cancel₀ (by positivity)
    have hr := congrArg (SimplexModReduce.reduce _) e
    simpa only [map_mul,map_natCast,map_one,x,reduce_scalar] using hr
  simpa only [map_mul,map_natCast,map_one] using congrArg φ h

def motion (φ : Z →+* K) (n : ℕ) (a : K) : K[X] :=
  C a * (1 - X * C (φ (invNat u b n)))

theorem first (φ : Z →+* K) {n : ℕ} (hn : 0 < n) (le : n ≤ u) (a : K) (H : ℕ) :
    eps K H ∣ jet H (n : K) (motion φ n a) := by
  let z := φ (invNat u b n)
  have hx : (n : K) * z = 1 := reciprocal φ hn le
  have eq : motion φ n a = C a * (-(X-C (n : K)) * C z) := by
    change C a * (1 - X * C z) = _
    rw [neg_mul,sub_mul,← map_mul,hx,map_one,neg_sub]
  rw [eq,map_mul,map_mul,map_neg,jet_movement]
  exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_neg.mpr (dvd_refl _)) _) _

variable {I : Type} [Fintype I] (φ : ZMod (modulus u b) →+* K)
    (t : I → ℕ) (ht : Function.Injective t) (pos : ∀ i, 0 < t i) (le : ∀ i, t i ≤ u)

def prescribed (R : ℕ) (v : I → K) : K[X] :=
  ∑ i, (basisMod u b t R i).map φ * C (v i)

def varying (R : ℕ) (v : I → K) (old : K) : K[X] :=
  prescribed φ t R v +
    (resetMod u b t R).map φ * C (old - eval 0 (prescribed φ t R v))

variable {R : ℕ}

include ht le in
theorem prescribed_spec (hr : 0 < R) (v : I → K) :
    (prescribed φ t R v).natDegree ≤ R * Fintype.card I ∧
    ∀ j, (X - C (t j : K)) ^ R ∣ prescribed φ t R v - C (v j) := by
  constructor
  · exact natDegree_sum_le_of_forall_le _ _ fun i _ =>
      (natDegree_mul_C_le _ _).trans (basis_spec ht le φ hr i).1.le
  intro j
  let term (i : I) := (basisMod u b t R i).map φ * C (v i)
  change _ ∣ (∑ i, term i) - C (v j)
  rw [← add_sum_erase univ term (mem_univ j),add_sub_right_comm]
  refine dvd_add ?_ (Finset.dvd_sum fun i hi => dvd_mul_of_dvd_left ?_ _)
  · simpa only [term,sub_mul,↓reduceIte,one_mul] using
      dvd_mul_of_dvd_left ((basis_spec ht le φ hr j).2 j) (C (v j))
  · simpa only [ite_eq_right (Ne.symm (mem_erase.mp hi).1),sub_zero] using
      (basis_spec ht le φ hr i).2 j

include ht pos le in
theorem varying_spec (hr : 0 < R) (v : I → K) (old : K) :
    let p := varying φ t R v old
    p.natDegree ≤ R * Fintype.card I ∧ p.eval 0 = old ∧
    ∀ j, (X - C (t j : K)) ^ R ∣ p - C (v j) := by
  have hp := prescribed_spec φ t ht le hr v
  have hz := reset_spec pos le φ R
  dsimp only [varying]
  refine ⟨(natDegree_add_le _ _).trans (max_le hp.1
    ((natDegree_mul_C_le _ _).trans hz.1)), ?_, ?_⟩
  · rw [eval_add,eval_mul,hz.2.1,eval_C,one_mul,add_sub_cancel]
  · intro j
    rw [add_sub_right_comm]
    exact dvd_add (hp.2 j) (dvd_mul_of_dvd_left (hz.2.2 j) _)

include ht pos le in
theorem flat (hr : 0 < R) (v : I → K) (old : K) (H : ℕ) (j : I) :
    eps K H ^ R ∣ jet H (t j : K) (C (v j)) -
      jet H (t j : K) (varying φ t R v old) := by
  have h := (varying_spec φ t ht pos le hr v old).2.2 j
  have hmap := _root_.map_dvd (jet H (t j : K)) (dvd_neg.mpr h)
  rwa [neg_sub,map_sub,map_pow,jet_movement] at hmap

end
end Sudoku.Frontier.SimplexModVary
