import Sudoku.Offset.SimplexRateDefs

/-! An upper envelope for all assignments of inherited rows and columns.
Each identifier choice at the current node selects a subset remaining in
the followed child. -/
namespace Sudoku.Frontier.SimplexRate
open Finset SimplexSize SplitInheritance
noncomputable section

variable {C k N b₀ s n : ℕ} {E L : ℕ → ℕ}

theorem leaf : allowance C k N b₀ E L 0 n = 2^b₀ := by
  simp [allowance, overhead, births]

theorem step :
    branch C k N E L s *
      (∑ S ∈ (range (n + slots C k N s)).powerset,
        allowance C k N b₀ E L s S.card) + 2^b₀ ≤
      allowance C k N b₀ E L (s+1) n := by
  let t := n + slots C k N s
  let z := branch C k N E L
  let b := births (slots C k N) s
  let U := 2^b₀ * overhead z s * (s+2)^(t+b)
  have hp : 2^b₀ ≤ U := by
    have h : 0 < overhead z s := by unfold overhead; positivity
    have h' : 0 < (s+2)^(t+b) := by positivity
    exact (Nat.le_mul_of_pos_right _ h).trans (Nat.le_mul_of_pos_right _ h')
  have hs : (∑ S ∈ (range t).powerset,
        allowance C k N b₀ E L s S.card) ≤ U := by
    calc
      _ ≤ ∑ S ∈ (range t).powerset,
        (2^b₀ * overhead z s * (s+2)^b) * (s+1)^S.card := by
          refine sum_le_sum fun S _ => ?_
          change 2^b₀ * overhead z s * (s+1)^(S.card+b) ≤ _
          rw [Nat.add_comm S.card, pow_add, ← mul_assoc]
          gcongr
          omega
      _ = U := by
        unfold U
        rw [← mul_sum, subsets, Nat.add_comm t b, pow_add _ b t, mul_assoc]
  refine (Nat.add_le_add (Nat.mul_le_mul_left _ hs) hp).trans ?_
  change z s * U + U ≤ 2^b₀ * overhead z (s+1) * (s+2)^(n + births (slots C k N) (s+1))
  have e : n + births (slots C k N) (s+1) = t+b := by
    simp only [births, t, b, sum_range_succ]; omega
  rw [e]
  unfold U overhead
  rw [prod_range_succ]
  exact le_of_eq (by ring)

theorem recurrence (T : ℕ → ℕ → ℕ)
    (h₀ : ∀ n, T 0 n ≤ 2^b₀)
    (hs : ∀ s < depth k, ∀ n, T (s+1) n ≤
      branch C k N E L s * (∑ S ∈ (range (n + slots C k N s)).powerset,
        T s S.card) + 2^b₀)
    (d : ℕ) (hd : d ≤ depth k) (n : ℕ) :
    T d n ≤ allowance C k N b₀ E L d n := by
  induction d generalizing n with
  | zero => rw [leaf]; exact h₀ _
  | succ d ih =>
    refine (hs _ hd _).trans (le_trans ?_ step)
    exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (sum_le_sum
      (fun _ _ => ih (by omega) _))) _

theorem mono {n' : ℕ} (h : n ≤ n') :
    allowance C k N b₀ E L s n ≤ allowance C k N b₀ E L s n' := by
  unfold allowance; gcongr

end
end Sudoku.Frontier.SimplexRate
