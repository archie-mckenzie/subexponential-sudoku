import Sudoku.Offset.SparseWalshRaw

/-! Explicit Hermite interpolation over the rationals by lifting
the indicator basis and reducing modulo the nodal polynomial. -/
namespace Sudoku.Frontier.WalshHermite
open Finset Polynomial SparseWalshRaw
noncomputable section

def pointPower (h : ℕ) (t : ℚ) := (X - C t)^h
def indicator (s : Finset ℚ) (h : ℕ) (t : ℚ) :=
  1 - (1 - (Lagrange.basis s id t)^h)^h

theorem own (s : Finset ℚ) (h : ℕ) {t : ℚ} (ht : t ∈ s) :
    pointPower h t ∣ indicator s h t - 1 := by
  unfold pointPower indicator
  have hx : X - C t ∣ 1 - (Lagrange.basis s id t)^h := by
    rw [dvd_iff_isRoot, IsRoot.def, eval_sub, eval_one, eval_pow]
    have he : eval t (Lagrange.basis s id t) = 1 :=
      Lagrange.eval_basis_self Function.injective_id.injOn ht
    rw [he,one_pow,sub_self]
  simpa using (pow_dvd_pow_of_dvd hx h)

theorem other (s : Finset ℚ) (h : ℕ) {t j : ℚ} (ht : t ∈ s) (e : j ≠ t) :
    pointPower h t ∣ indicator s h j := by
  let p := Lagrange.basis s id j
  have hx : X - C t ∣ p := by
    rw [dvd_iff_isRoot, IsRoot.def]
    exact Lagrange.eval_basis_of_ne (v := id) e ht
  have hh : pointPower h t ∣ (1-p^h) - 1 := by
    simpa [pointPower] using (pow_dvd_pow_of_dvd hx h)
  exact (hh.trans (sub_one_dvd_pow_sub_one (1-p^h) h)).neg_right |>.trans
    (by simp [p,indicator])

theorem reduced (p q : ℚ[X]) : q ∣ p % q - p := by
  have h := EuclideanDomain.mod_add_div p q
  exact ⟨-(p / q), by rw [mul_neg, eq_neg_iff_add_eq_zero]; linear_combination h⟩

def interp (s : Finset ℚ) (h : ℕ) (a : ℚ → ℚ[X]) :=
  (∑ j ∈ s, indicator s h j * a j) % (∏ j ∈ s, pointPower h j)

theorem congruent (s : Finset ℚ) (h : ℕ) (a : ℚ → ℚ[X]) {t : ℚ} (ht : t ∈ s) :
    pointPower h t ∣ interp s h a - a t := by
  let v j := indicator s h j * a j
  have pre : pointPower h t ∣ (∑ j ∈ s, v j) - a t := by
    rw [← add_sum_erase s v ht, add_sub_right_comm]
    refine dvd_add ?_ (Finset.dvd_sum fun j hj =>
      dvd_mul_of_dvd_left (other s h ht (mem_erase.mp hj).1) _)
    simpa [v,sub_mul] using dvd_mul_of_dvd_left (own s h ht) (a t)
  have e : pointPower h t ∣ ∏ j ∈ s, pointPower h j := Finset.dvd_prod_of_mem (pointPower h) ht
  simpa [v,interp] using dvd_add (e.trans (reduced (∑ j ∈ s, v j) _)) pre

theorem small (s : Finset ℚ) (h : ℕ) (a : ℚ → ℚ[X]) (pos : 0 < s.card * h) :
    (interp s h a).natDegree < s.card * h := by
  have hd : (∏ j ∈ s, pointPower h j).natDegree = s.card * h := by
    rw [natDegree_prod s (pointPower h) (fun j _ => pow_ne_zero h (X_sub_C_ne_zero j))]
    simp [pointPower, natDegree_pow]
  unfold interp
  rw [← hd]
  exact natDegree_mod_lt _ (by rw [hd]; exact pos.ne')

theorem reconstruct (s : Finset ℚ) (h : ℕ) (p : ℚ[X]) (dp : p.natDegree < s.card * h) :
    interp s h (fun t => p % pointPower h t) = p := by
  refine uniqueFromJets s h (small _ _ _ (Nat.zero_le _ |>.trans_lt dp)) dp fun t ht => ?_
  simpa [pointPower] using dvd_add (congruent s h (fun j => p % pointPower h j) ht)
    (reduced p (pointPower h t))

end
end Sudoku.Frontier.WalshHermite
