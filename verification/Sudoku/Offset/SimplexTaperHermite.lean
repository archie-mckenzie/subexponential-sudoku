import Sudoku.Offset.WalshHermite

/-! Flat node values for a varying shift. All interpolation basis elements
come from ℚ, so ancestor rings can have nilpotents or zero divisors. -/

namespace Sudoku.Frontier.SimplexTaperHermite
open Finset Polynomial
open scoped Classical
noncomputable section

variable {I : Type} [Fintype I] {K : Type*} [CommRing K] [Algebra ℚ K]

/-- The correction with value one at the origin and zero jets at every node. -/
def vanish (t : I → ℚ) (R : ℕ) : ℚ[X] := ∏ i, WalshHermite.pointPower R (t i)

def reset (t : I → ℚ) (R : ℕ) : ℚ[X] :=
  vanish t R * C (eval 0 (vanish t R))⁻¹

theorem reset_zero (t : I → ℚ) (hn : ∀ i, t i ≠ 0) (R : ℕ) :
    eval 0 (reset t R) = 1 := by
  have nz : eval 0 (vanish t R) ≠ 0 := by
    rw [vanish, eval_prod]
    exact prod_ne_zero_iff.mpr fun i _ => by simp [WalshHermite.pointPower, hn i]
  rw [reset, eval_mul, eval_C, mul_inv_cancel₀ nz]

theorem reset_small (t : I → ℚ) (R : ℕ) :
    (reset t R).natDegree ≤ R * Fintype.card I := by
  refine (natDegree_mul_C_le _ _).trans ?_
  unfold vanish WalshHermite.pointPower
  rw [natDegree_prod _ _ (fun i _ => pow_ne_zero R (X_sub_C_ne_zero (t i)))]
  simp [natDegree_pow, mul_comm]

def basis (t : I → ℚ) (R : ℕ) (i : I) : ℚ[X] :=
  WalshHermite.interp (univ.image t) R (fun q => if q = t i then 1 else 0)

theorem basis_small (t : I → ℚ) (ht : Function.Injective t) {R : ℕ} (hr : 0 < R) (i : I) :
    (basis t R i).natDegree < R * Fintype.card I := by
  rw [mul_comm, ← card_univ, ← card_image_of_injective univ ht]
  exact WalshHermite.small _ _ _ (Nat.mul_pos
    (card_pos.mpr ⟨t i, mem_image_of_mem _ (mem_univ i)⟩) hr)

theorem basis_jet (t : I → ℚ) (ht : Function.Injective t) (R : ℕ) (i j : I) :
    (X - C (algebraMap ℚ K (t j))) ^ R ∣
      (basis t R i).map (algebraMap ℚ K) - (if j = i then 1 else 0) := by
  classical
  have he := WalshHermite.congruent (univ.image t) R
    (fun q => if q = t i then 1 else 0) (mem_image_of_mem t (mem_univ j))
  have hm := Polynomial.map_dvd (algebraMap ℚ K) he
  unfold basis
  simp only [WalshHermite.pointPower, Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_X,
    Polynomial.map_C, ht.eq_iff, apply_ite, Polynomial.map_one, Polynomial.map_zero] at hm
  by_cases e : j = i <;> simpa only [e, ↓reduceIte] using hm

def prescribed (t : I → ℚ) (R : ℕ) (v : I → K) : K[X] :=
  ∑ i, (basis t R i).map (algebraMap ℚ K) * C (v i)

theorem prescribed_small (t : I → ℚ) (ht : Function.Injective t) {R : ℕ} (hr : 0 < R)
    (v : I → K) : (prescribed t R v).natDegree ≤ R * Fintype.card I := by
  exact natDegree_sum_le_of_forall_le _ _ fun i _ =>
    (natDegree_mul_C_le _ _).trans (natDegree_map_le.trans (basis_small t ht hr i).le)

theorem prescribed_jet (t : I → ℚ) (ht : Function.Injective t) (R : ℕ) (v : I → K) (j : I) :
    (X - C (algebraMap ℚ K (t j))) ^ R ∣ prescribed t R v - C (v j) := by
  classical
  let term (i : I) := (basis t R i).map (algebraMap ℚ K) * C (v i)
  change _ ∣ (∑ i, term i) - C (v j)
  rw [← add_sum_erase univ term (mem_univ j), add_sub_right_comm]
  apply dvd_add
  · simpa only [term, sub_mul, ↓reduceIte, one_mul] using
      dvd_mul_of_dvd_left (basis_jet (K := K) t ht R j j) (C (v j))
  refine Finset.dvd_sum fun i hi => dvd_mul_of_dvd_left ?_ _
  simpa only [ite_eq_right (Ne.symm (mem_erase.mp hi).1), sub_zero] using basis_jet (K := K) t ht R i j

def varying (t : I → ℚ) (R : ℕ) (v : I → K) (old : K) : K[X] :=
  prescribed t R v +
    (reset t R).map (algebraMap ℚ K) * C (old - eval 0 (prescribed t R v))

theorem varying_spec (t : I → ℚ) (ht : Function.Injective t) (hn : ∀ i, t i ≠ 0)
    {R : ℕ} (hr : 0 < R) (v : I → K) (old : K) :
    let p := varying t R v old
    p.natDegree ≤ R * Fintype.card I ∧ eval 0 p = old ∧
    ∀ i, (X - C (algebraMap ℚ K (t i))) ^ R ∣ p - C (v i) := by
  dsimp only [varying]
  refine ⟨(natDegree_add_le _ _).trans (max_le (prescribed_small t ht hr v)
    ((natDegree_mul_C_le _ _).trans (natDegree_map_le.trans (reset_small t R)))), ?_, ?_⟩
  · have he : eval 0 ((reset t R).map (algebraMap ℚ K)) = 1 := by
      simpa [reset_zero t hn R] using eval_map_apply (algebraMap ℚ K) (p := reset t R) 0
    rw [eval_add, eval_mul, he, one_mul, eval_C, add_sub_cancel]
  intro i
  rw [add_sub_right_comm]
  refine dvd_add (prescribed_jet t ht R v i) (dvd_mul_of_dvd_left ?_ _)
  have hv : WalshHermite.pointPower R (t i) ∣ reset t R :=
    dvd_mul_of_dvd_left (Finset.dvd_prod_of_mem _ (mem_univ i)) _
  simpa only [WalshHermite.pointPower, Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_X,
    Polynomial.map_C] using Polynomial.map_dvd (algebraMap ℚ K) hv

theorem exists_varying (t : I → ℚ) (ht : Function.Injective t) (hn : ∀ i, t i ≠ 0)
    {R : ℕ} (hr : 0 < R) (v : I → K) (old : K) :
    ∃ p : K[X], p.natDegree ≤ R * Fintype.card I ∧ eval 0 p = old ∧
      ∀ i, (X - C (algebraMap ℚ K (t i))) ^ R ∣ p - C (v i) :=
  ⟨varying t R v old, varying_spec t ht hn hr v old⟩

end
end Sudoku.Frontier.SimplexTaperHermite
