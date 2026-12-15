import Mathlib

/-! Cost of the whole split tree with auxiliary rows and columns.
Each identifier is present in at most one of the two children.
Other choices, including which child to follow, are charged in K. -/

namespace Sudoku.Frontier.SplitInheritance
open Finset

theorem subsets (n a : ℕ) :
    ∑ S ∈ (range n).powerset, a ^ S.card = (a+1)^n := by
  simpa [Nat.add_comm] using
    (prod_one_add (f := fun _ : ℕ => a) (range n)).symm

/-- Number of extra identifiers born in the remaining levels.
The index counts levels from the leaves up. -/
def births (h : ℕ → ℕ) (d : ℕ) := ∑ s ∈ range d, h s

def overhead (K : ℕ → ℕ) (d : ℕ) := ∏ s ∈ range d, (K s + 1)

/-- Bounds a tree even if new identifiers and the cost of all
non-inheritance choices are different at each level. One may pad
unused birth slots by forcing an immediate departure. -/
theorem tree (T : ℕ → ℕ → ℕ) (K h : ℕ → ℕ) (B : ℕ) (pos : 1 ≤ B)
    (leaf : ∀ n, T 0 n ≤ B)
    (step : ∀ s n, T (s+1) n ≤ K s *
      (∑ S ∈ (range (n + h s)).powerset, T s S.card) + 1)
    (d n : ℕ) :
    T d n ≤ B * overhead K d * (d+1)^(n + births h d) := by
  induction d generalizing n with
  | zero => simpa [overhead] using leaf n
  | succ d ih =>
    let U := B * overhead K d * (d+2)^(n + births h (d+1))
    have hp : 1 ≤ U := by
      have hb : 0 < B := pos
      change 0 < U
      unfold U overhead
      positivity
    have hs : (∑ S ∈ (range (n + h d)).powerset, T d S.card) ≤ U := by
      calc
        _ ≤ ∑ S ∈ (range (n + h d)).powerset,
            (B * overhead K d * (d+2)^(births h d)) * (d+1)^S.card := by
          refine sum_le_sum fun S _ => (ih _).trans ?_
          rw [Nat.add_comm S.card, pow_add, ← mul_assoc]
          gcongr
          omega
        _ = U := by
          rw [← mul_sum, subsets]
          simp only [U, births, sum_range_succ, mul_assoc, ← pow_add]
          congr 2
          ring
    refine (step d n).trans ((Nat.add_le_add (Nat.mul_le_mul_left (K d) hs) hp).trans ?_)
    change K d * U + U ≤ B * overhead K (d+1) * (d+2)^(n + births h (d+1))
    unfold U overhead
    rw [prod_range_succ]
    exact le_of_eq (by ring)

/-- Binary bit budget when fixed leaf work and a schedule of per-level
non-inheritance choices have already been bounded by powers of two. -/
theorem binary (K h bits : ℕ → ℕ) (d n b q : ℕ)
    (hk : ∀ s < d, K s + 1 ≤ 2 ^ bits s) (hq : d+1 ≤ 2^q) :
    2^b * overhead K d * (d+1)^(n + births h d) ≤
      2^(b + (∑ s ∈ range d, bits s) + q*(n + births h d)) := by
  conv_rhs => rw [pow_add, pow_add, pow_mul, ← prod_pow_eq_pow_sum]
  unfold overhead
  exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (prod_le_prod
    (fun i hi => hk i (mem_range.mp hi)))) (Nat.pow_le_pow_left hq _)

end Sudoku.Frontier.SplitInheritance
