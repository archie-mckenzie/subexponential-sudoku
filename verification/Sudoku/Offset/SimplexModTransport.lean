import Sudoku.Offset.SimplexModDirect

/-!
Transferring the degree, flatness and zero-value identities from a
rational interpolation polynomial to its explicit modular counterpart.
The target coefficient ring may have zero divisors.
-/
namespace Sudoku.Frontier.SimplexModDirect

open Polynomial SimplexModReduce SimplexModulus
open scoped Classical
noncomputable section

variable {u b : ℕ} {K : Type*} [CommRing K]
local notation "D" => domain (modulus u b)
local notation "Z" => ZMod (modulus u b)

variable {p : ℚ[X]} {q : Polynomial (ZMod (modulus u b))}

theorem Corresponds.degree (h : Corresponds u b p q) (φ : Z →+* K) :
    (q.map φ).natDegree ≤ p.natDegree := by
  obtain ⟨r,rfl,rfl⟩ := h
  exact natDegree_map_le.trans (natDegree_map_le.trans
    (natDegree_map_eq_of_injective (D).subtype_injective r).symm.le)

theorem Corresponds.eval_one (h : Corresponds u b p q) (φ : Z →+* K)
    (he : eval 0 p = 1) : eval 0 (q.map φ) = 1 := by
  have hu := Corresponds.coeff u b h 0
  rw [coeff_zero_eq_eval_zero,he] at hu
  rw [← coeff_zero_eq_eval_zero,coeff_map,hu.unique (Represents.one (modulus u b)), map_one]

theorem Corresponds.dvd (h : Corresponds u b p q) (φ : Z →+* K)
    {n H : ℕ} (hp : (X - C (n : ℚ))^H ∣ p) :
    (X - C (n : K))^H ∣ q.map φ := by
  obtain ⟨r,rfl,rfl⟩ := h
  let F : Polynomial D := (X - C (n : D))^H
  have hm : F.Monic := (monic_X_sub_C _).pow _
  have dv : F ∣ r := by
    rw [← modByMonic_eq_zero_iff_dvd hm]
    apply Polynomial.map_injective _ (D).subtype_injective
    rw [map_modByMonic _ hm, Polynomial.map_zero,modByMonic_eq_zero_iff_dvd (hm.map _)]
    simpa [F] using hp
  simpa [F] using Polynomial.map_dvd φ (Polynomial.map_dvd (reduce _) dv)

theorem Corresponds.sub_bit (h : Corresponds u b p q) (E : Prop) [Decidable E] :
    Corresponds u b (p - if E then 1 else 0) (q - if E then 1 else 0) := by
  obtain ⟨r,rfl,rfl⟩ := h
  exact ⟨r - if E then 1 else 0,by by_cases e : E <;> simp [e],
    by by_cases e : E <;> simp [e]⟩

variable {I : Type} [Fintype I] {t : I → ℕ}
  (ht : Function.Injective t) (pos : ∀ i, 0 < t i) (le : ∀ i, t i ≤ u)

omit [Fintype I] in
private theorem injQ (h : Function.Injective t) : Function.Injective (rationalNodes t) :=
  fun _ _ e => h (Nat.cast_injective (R := ℚ) e)

omit [Fintype I] in
private theorem posQ (h : ∀ i, 0 < t i) (i : I) : rationalNodes t i ≠ 0 :=
  Nat.cast_ne_zero.mpr (h i).ne'

include ht le in
theorem basis_spec (φ : Z →+* K) {R : ℕ} (hr : 0 < R) (i : I) :
    let B := (basisMod u b t R i).map φ
    B.natDegree < R * Fintype.card I ∧
    ∀ j, (X - C (t j : K)) ^ R ∣ B - (if j = i then 1 else 0) := by
  have hb := basis b ht le R i
  refine ⟨lt_of_le_of_lt (hb.degree φ) (SimplexTaperHermite.basis_small _ (injQ ht) hr i),?_⟩
  intro j
  have e : (X - C (t j : ℚ))^R ∣
      SimplexTaperHermite.basis (rationalNodes t) R i - (if j = i then 1 else 0) := by
    simpa only [show algebraMap ℚ ℚ = RingHom.id ℚ from rfl, RingHom.id_apply, Polynomial.map_id, rationalNodes]
      using SimplexTaperHermite.basis_jet (K := ℚ) _ (injQ ht) R i j
  simpa only [Polynomial.map_sub,apply_ite,Polynomial.map_one,Polynomial.map_zero] using
    (hb.sub_bit (j=i)).dvd φ e

include pos le in
theorem reset_spec (φ : Z →+* K) (R : ℕ) :
    let A := (resetMod u b t R).map φ
    A.natDegree ≤ R * Fintype.card I ∧ A.eval 0 = 1 ∧
      ∀ j, (X - C (t j : K))^R ∣ A := by
  have he := reset b le R
  refine ⟨(he.degree φ).trans (SimplexTaperHermite.reset_small _ _),
    he.eval_one φ (SimplexTaperHermite.reset_zero _ (posQ pos) R),?_⟩
  intro j
  apply he.dvd φ
  exact dvd_mul_of_dvd_left (Finset.dvd_prod_of_mem
    (fun i => WalshHermite.pointPower R (rationalNodes t i)) (Finset.mem_univ j)) _

end
end Sudoku.Frontier.SimplexModDirect
