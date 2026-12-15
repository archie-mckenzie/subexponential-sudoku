import Sudoku.Offset.WalshHermite

/-!
# Denominators in Hermite interpolation

The lifted indicator uses inverses only of differences of distinct nodes.
The final remainder is taken by a monic polynomial, so it stays in the same
coefficient subring.
-/

namespace Sudoku.Frontier.SimplexModHermite

open Finset Polynomial

/-- The nodal polynomial uses no denominators beyond those of the nodes. -/
theorem vanish (S : Subring ℚ) (t : Finset ℚ) (h : ℕ) (ht : ∀ i ∈ t, i ∈ S) :
    ∃ p : Polynomial S, p.map S.subtype = ∏ i ∈ t, WalshHermite.pointPower h i := by
  let A := (mapRingHom S.subtype).range
  change (∏ i ∈ t, WalshHermite.pointPower h i) ∈ A
  refine A.prod_mem fun i hi => ?_
  refine ⟨(X - C (⟨i, ht i hi⟩ : S)) ^ h, ?_⟩
  simp [WalshHermite.pointPower]

/-- A Lagrange basis polynomial over the specified rational subring. -/
theorem basis (S : Subring ℚ) (t : Finset ℚ) (ht : ∀ i ∈ t, i ∈ S)
    (hd : ∀ i ∈ t, ∀ j ∈ t, i ≠ j → (i - j)⁻¹ ∈ S) (i : ℚ) (hi : i ∈ t) :
    ∃ p : Polynomial S, p.map S.subtype = Lagrange.basis t id i := by
  let A := (mapRingHom S.subtype).range
  change Lagrange.basis t id i ∈ A
  unfold Lagrange.basis
  refine A.prod_mem fun j hj => ?_
  obtain ⟨hne, hjt⟩ := mem_erase.mp hj
  refine ⟨C (⟨(i - j)⁻¹, hd i hi j hjt hne.symm⟩ : S) *
    (X - C (⟨j, ht j hjt⟩ : S)), ?_⟩
  simp [Lagrange.basisDivisor]

/-- The interpolation formula and its monic reduction preserve the coefficient subring. -/
theorem interp (S : Subring ℚ) (t : Finset ℚ) (h : ℕ) (a : ℚ → ℚ[X])
    (ht : ∀ i ∈ t, i ∈ S) (hd : ∀ i ∈ t, ∀ j ∈ t, i ≠ j → (i - j)⁻¹ ∈ S)
    (ha : ∀ i ∈ t, ∃ p : Polynomial S, p.map S.subtype = a i) :
    ∃ p : Polynomial S, p.map S.subtype = WalshHermite.interp t h a := by
  let A := (mapRingHom S.subtype).range
  have raw : (∑ i ∈ t, WalshHermite.indicator t h i * a i) ∈ A := by
    refine A.sum_mem fun i hi => A.mul_mem ?_ (ha i hi)
    exact A.sub_mem A.one_mem (A.pow_mem
      (A.sub_mem A.one_mem (A.pow_mem (basis S t ht hd i hi) h)) h)
  obtain ⟨p, hp⟩ := raw
  change p.map S.subtype = ∑ i ∈ t, WalshHermite.indicator t h i * a i at hp
  obtain ⟨q, hq⟩ := vanish S t h ht
  have hmonic : q.Monic := by
    apply Polynomial.monic_of_injective S.subtype_injective
    rw [hq]
    exact monic_prod_of_monic _ _ fun i _ => (monic_X_sub_C i).pow h
  refine ⟨p %ₘ q, ?_⟩
  rw [map_modByMonic S.subtype hmonic, modByMonic_eq_mod _ (hmonic.map _), hp, hq]
  rfl

end Sudoku.Frontier.SimplexModHermite
