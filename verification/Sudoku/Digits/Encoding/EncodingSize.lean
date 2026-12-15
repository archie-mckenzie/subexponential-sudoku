import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.SpecialFunctions.Pow.NthRootLemmas
import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Ring

/-! The two-digit encoding of a cell with `t` candidates uses a radix
`⌊√t⌋+1`. Each digit has one rail of selectors and one rail of prefix bits,
including the endpoint. The count below applies to arbitrary degree profiles. -/

namespace Sudoku.Frontier.EncodingSize

open scoped BigOperators

def radix (t : ℕ) : ℕ := t.sqrt + 1

theorem lt_radix_sq (t : ℕ) : t < radix t ^ 2 :=
  Nat.lt_succ_sqrt' t

variable {ι : Type*} [Fintype ι]

/-- A cell, a digit position, and either a selector or a prefix bit. -/
abbrev Var (d : ι → ℕ) := (i : ι) × Fin 2 × (Fin (d i) ⊕ Fin (d i + 1))

theorem card_var (d : ι → ℕ) :
    Fintype.card (Var d) = 4 * (∑ i, d i) + 2 * Fintype.card ι := by
  simp only [Var, Fintype.card_sigma, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_sum]
  simp_rw [show ∀ i, 2 * (d i + (d i + 1)) = 4 * d i + 2 by intro i; ring]
  simp [Finset.sum_add_distrib, Finset.mul_sum, Nat.mul_comm]

theorem sum_sqrt_le (t : ι → ℕ) :
    (∑ i, (t i).sqrt) ≤ Nat.sqrt (Fintype.card ι * ∑ i, t i) := by
  apply Nat.le_sqrt'.mpr
  calc
    (∑ i, (t i).sqrt) ^ 2 ≤ Fintype.card ι * ∑ i, (t i).sqrt ^ 2 := by
      simpa using (sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun i => (t i).sqrt))
    _ ≤ Fintype.card ι * ∑ i, t i :=
      Nat.mul_le_mul_left _ <| Finset.sum_le_sum fun i _ => by
        simpa [pow_two] using Nat.sqrt_le (t i)

theorem card_var_sqrt_le (t : ι → ℕ) :
    Fintype.card (Var (fun i => radix (t i))) ≤
      6 * Fintype.card ι + 4 * Nat.sqrt (Fintype.card ι * ∑ i, t i) := by
  rw [card_var]
  simp only [radix, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    smul_eq_mul, mul_one]
  have h := sum_sqrt_le t
  omega

/-- For any fixed positive number of digits, larger domains can be encoded
with correspondingly smaller per-digit rails. -/
abbrev DigitVar (k : ℕ) (d : ι → ℕ) :=
  (i : ι) × Fin k × (Fin (d i) ⊕ Fin (d i + 1))

def digitRadix (k t : ℕ) : ℕ := Nat.nthRoot k t + 1

theorem lt_digitRadix_pow {k : ℕ} (hk : k ≠ 0) (t : ℕ) :
    t < digitRadix k t ^ k := Nat.lt_pow_nthRoot_add_one hk t

theorem card_digitVar (k : ℕ) (d : ι → ℕ) :
    Fintype.card (DigitVar k d) = 2 * k * (∑ i, d i) + k * Fintype.card ι := by
  simp only [DigitVar, Fintype.card_sigma, Fintype.card_prod,
    Fintype.card_sum, Fintype.card_fin]
  simp_rw [show ∀ i, k * (d i + (d i + 1)) = 2 * k * d i + k by intro i; ring]
  simp [Finset.sum_add_distrib, Finset.mul_sum, Nat.mul_comm]

theorem sum_nthRoot_le {k : ℕ} (hk : k ≠ 0) (t : ι → ℕ) :
    (∑ i, Nat.nthRoot k (t i)) ≤ Nat.nthRoot k (Fintype.card ι ^ (k - 1) * ∑ i, t i) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
  apply (Nat.le_nthRoot_iff (Nat.succ_ne_zero j)).mpr
  calc
    _ ≤ Fintype.card ι ^ j * ∑ i, Nat.nthRoot (j + 1) (t i) ^ (j + 1) := by
      simpa using pow_sum_le_card_mul_sum_pow (s := Finset.univ)
        (f := fun i => Nat.nthRoot (j + 1) (t i)) (fun _ _ => Nat.zero_le _) j
    _ ≤ _ := Nat.mul_le_mul_left _ <| Finset.sum_le_sum fun _ _ =>
      Nat.pow_nthRoot_le (.inl (Nat.succ_ne_zero j))

/-- If the average number of candidates per cell is at most `X^k`, then the
total count is bounded by a linear expression in `X`, with no restriction on
the largest individual cell domain. -/
theorem card_digitVar_of_total_le {k : ℕ} (hk : k ≠ 0) (t : ι → ℕ) (X : ℕ)
    (ht : ∑ i, t i ≤ Fintype.card ι * X ^ k) :
    Fintype.card (DigitVar k (fun i => digitRadix k (t i))) ≤
      k * Fintype.card ι * (2 * X + 3) := by
  let N := Fintype.card ι
  have hsum := sum_nthRoot_le hk t
  have hpow : N ^ (k - 1) * (∑ i, t i) ≤ (N * X) ^ k := by
    calc
      _ ≤ N ^ (k - 1) * (N * X ^ k) := Nat.mul_le_mul_left _ ht
      _ = _ := by
        rw [← Nat.mul_assoc, ← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ k), mul_pow]
  have hmono : Nat.nthRoot k (N ^ (k - 1) * ∑ i, t i) ≤ N * X := by
    rw [← Nat.nthRoot_pow hk (N * X)]
    apply (Nat.le_nthRoot_iff hk).mpr
    exact (Nat.pow_nthRoot_le (.inl hk)).trans hpow
  have hfinal : (∑ i, Nat.nthRoot k (t i)) ≤ N * X := hsum.trans hmono
  rw [card_digitVar]
  simp only [digitRadix, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, smul_eq_mul, mul_one]
  calc
    _ ≤ 2 * k * (N * X + N) + k * N :=
      Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.add_le_add_right hfinal N)) _
    _ = _ := by dsimp [N]; ring

end Sudoku.Frontier.EncodingSize
