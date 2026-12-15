import Sudoku.Offset.SimplexTaperShellPoly

/-! Direct access to the entries of the moving translation. The product
formula avoids constructing a dense multivariate polynomial at execution. -/
namespace Sudoku.Frontier.SimplexTaperShellBinomial
open Finset MvPolynomial SimplexTaperShellPoly
open SimplexTaperPoly (shift)
noncomputable section

variable {h S J : ℕ} {K : Type} [CommRing K]
local notation "B" => Key h S J
local notation "D" => Fin h →₀ ℕ

def term (x : K) (n k : ℕ) := (n.choose k : K) * x ^ (n-k)

theorem term_step (x : K) (n k : ℕ) :
    term x (n+1) k = (if k ≠ 0 then term x n (k-1) else 0) + x * term x n k := by
  cases k with
  | zero => simp [term, pow_succ']
  | succ k =>
    simp only [term,Nat.choose_succ_succ,Nat.cast_add,Nat.succ_sub_succ,
      Nat.sub_zero,Nat.succ_ne_zero,ne_eq,not_false_eq_true,↓reduceIte]
    simp only [Nat.succ_eq_add_one]
    by_cases lt : n < k+1
    · simp [Nat.choose_eq_zero_of_lt lt]
    · rw [show n-k = n-(k+1)+1 by omega, pow_succ]
      ring

def value (w : Fin h → K) (d m : D) := ∏ i, term (w i) (d i) (m i)

def rest (w : Fin h → K) (d m : D) (i : Fin h) :=
  ∏ j ∈ univ.erase i, term (w j) (d j) (m j)

theorem extract (w : Fin h → K) (d m : D) (i : Fin h) :
    value w d m = term (w i) (d i) (m i) * rest w d m i :=
  (mul_prod_erase univ (fun j => term (w j) (d j) (m j)) (mem_univ i)).symm

theorem value_step (w : Fin h → K) (d m : D) (i : Fin h) :
    value w (Finsupp.single i 1 + d) m =
      (if i ∈ m.support then value w d (m - Finsupp.single i 1) else 0) +
      w i * value w d m := by
  have a : rest w (Finsupp.single i 1 + d) m i = rest w d m i := by
    apply prod_congr rfl
    intro j hj
    simp [(mem_erase.mp hj).1.symm]
  have b : rest w d (m - Finsupp.single i 1) i = rest w d m i := by
    apply prod_congr rfl
    intro j hj
    simp [(mem_erase.mp hj).1.symm]
  rw [extract _ _ _ i,extract _ d (m - _) i,extract _ d m i, a,b]
  simp only [Finsupp.mem_support_iff,Finsupp.add_apply,Finsupp.tsub_apply,Finsupp.single_eq_same,
    Nat.add_comm 1 (d i),term_step]
  split <;> ring

theorem value_zero (w : Fin h → K) (m : D) :
    value w 0 m = if 0 = m then 1 else 0 := by
  split
  next e =>
    subst m
    simp [value,term]
  next e =>
    obtain ⟨i,hi⟩ : ∃ i, m i ≠ 0 := by
      by_contra! h
      exact e (by ext j; simp [h])
    rw [extract _ _ _ i]
    simp [term,Nat.choose_eq_zero_of_lt (Nat.pos_of_ne_zero hi)]

theorem formula (w : Fin h → K) (d m : D) :
    (shift w (monomial d 1)).coeff m = value w d m := by
  by_cases z : d = 0
  · subst d
    have ez : shift w (monomial 0 1) = monomial 0 1 := by simp [monomial_zero']
    rw [ez,coeff_monomial,value_zero]
  obtain ⟨i,hi⟩ : ∃ i, d i ≠ 0 := by
    by_contra! h
    exact z (by ext j; simp [h])
  have hle : Finsupp.single i 1 ≤ d := by
    rw [Finsupp.single_le_iff]
    exact Nat.pos_of_ne_zero hi
  let e := d - Finsupp.single i 1
  have eq : Finsupp.single i 1 + e = d := add_tsub_cancel_of_le hle
  have less : (∑ j, e j) < ∑ j, d j := by
    rw [← eq, bump]
    exact Nat.lt_add_of_pos_left (by decide : (0:ℕ) < 1)
  have r : shift w (monomial d 1) = (X i + C (w i)) * shift w (monomial e 1) := by
    rw [← show X i * monomial e 1 = (monomial d 1 : MvPolynomial (Fin h) K)
      by rw [X,monomial_mul_monomial,eq,one_mul]]
    simp [shift]
  rw [r,← eq,value_step,add_mul]
  simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_X_mul',coeff_C_mul,
    formula w e m, formula w e (m - Finsupp.single i 1)]
termination_by ∑ i, d i

theorem entry (w : Fin h → K) (a b : B) :
    trans S J w b a =
    ∏ i, ((powers a i).choose (powers b i) : K) * w i ^ (powers a i - powers b i) :=
  formula w (powers a) (powers b)

end
end Sudoku.Frontier.SimplexTaperShellBinomial
