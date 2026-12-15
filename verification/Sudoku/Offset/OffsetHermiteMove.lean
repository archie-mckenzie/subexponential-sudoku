import Sudoku.Offset.OffsetHermiteMasked
import Sudoku.Offset.OffsetHermiteIdentity
import Sudoku.Offset.OffsetHermiteInverse

/-! A translation coordinate is interpolated only on the kept nodes. The
reset term preserves all the requested Taylor coefficients and restores
the old value at zero. This also covers an empty group. -/
namespace Sudoku.Frontier.Offset.Hermite
open Polynomial SimplexJets SimplexJetArrays Finset
open private lifted lifted_jet from Sudoku.Offset.OffsetHermiteIdentity
noncomputable section

variable {K : Type} [CommRing K] {v : ℕ}
variable (t : Fin v → K) (R : ℕ) (keep : Fin v → Bool) (inv : Fin v → Fin v → K)
  (iv val : Fin v → K)

private theorem mweight_inverse (hu : ∀ i j, j ≠ i → (t i - t j) * inv i j = 1)
    (i : Fin v) : jet R (t i) (mblock t R keep i) * mweight R keep inv i = 1 := by
  rw [mblock, mweight, map_prod, ← prod_mul_distrib]
  apply prod_eq_one
  intro j _
  by_cases h : keep j = true ∧ j ≠ i
  · rw [ite_eq_left h, ite_eq_left h, map_pow, ← mul_pow,
      factor_spec R _ _ _ (hu i j h.2), one_pow]
  · rw [ite_eq_right h, ite_eq_right h, map_one, mul_one]

private theorem prescribe_jet (hu : ∀ i j, j ≠ i → (t i - t j) * inv i j = 1)
    (j : Fin v) (hj : keep j = true) :
    jet R (t j) (prescribe t R keep inv val) = jet R (t j) (C (val j)) := by
  rw [prescribe, map_sum, sum_eq_single j]
  · rw [ite_eq_left hj, map_mul, map_mul]
    change _ * jet R (t j) (lifted (t j) (mweight R keep inv j)) = _
    rw [lifted_jet, mul_right_comm, mweight_inverse t R keep inv hu, one_mul]
  · intro i _ hij
    by_cases hi : keep i = true
    · have hz : jet R (t j) (mblock t R keep i) = 0 := by
        rw [mblock, ← mul_prod_erase _ _ (mem_univ j), ite_eq_left (And.intro hj hij.symm),
          map_mul, map_pow, jet_movement, eps_pow, zero_mul]
      rw [ite_eq_left hi, map_mul, map_mul, hz, zero_mul, zero_mul]
    · rw [ite_eq_right hi, map_zero]
  · simp

private theorem prod_le (s : Finset (Fin v)) (f : Fin v → K[X])
    (h : ∀ i, (f i).natDegree ≤ 1) :
    (∏ i ∈ s, f i ^ R).natDegree ≤ R * s.card := by
  refine (natDegree_prod_le ..).trans ?_
  have b : ∑ i ∈ s, (f i ^ R).natDegree ≤ ∑ _i ∈ s, R := by
    exact sum_le_sum fun i _ => (natDegree_pow_le_of_le R (h i)).trans_eq (mul_one R)
  simpa only [sum_const, smul_eq_mul, mul_comm] using b

private theorem prescribe_degree :
    (prescribe t R keep inv val).natDegree ≤ R * (univ.filter fun i => keep i = true).card := by
  let s := univ.filter fun i => keep i = true
  refine natDegree_sum_le_of_forall_le _ _ fun i _ => ?_
  by_cases hi : keep i = true
  · rw [ite_eq_left hi]
    have mem : i ∈ s := mem_filter.mpr ⟨mem_univ _, hi⟩
    have small : (mblock t R keep i).natDegree ≤ R * (s.erase i).card := by
      rw [mblock, ← prod_filter]
      have eq : (univ.filter fun j => keep j = true ∧ j ≠ i) = s.erase i := by
        ext j
        simp [s, and_comm]
      rw [eq]
      exact prod_le R _ _ fun j => natDegree_X_sub_C_le _
    have deg : (lifted (t i) (mweight R keep inv i)).natDegree ≤ R := by
      refine natDegree_sum_le_of_forall_le _ _ fun j _ => ?_
      exact (natDegree_C_mul_le ..).trans
        ((natDegree_pow_le_of_le j.val (natDegree_X_sub_C_le _)).trans
          ((mul_one j.val).le.trans j.isLt.le))
    refine (natDegree_mul_le ..).trans ((Nat.add_le_add
      ((natDegree_mul_C_le ..).trans small) deg).trans ?_)
    rw [← Nat.mul_succ, Nat.succ_eq_add_one, card_erase_add_one mem]
  · rw [ite_eq_right hi]
    simp

private theorem reset_spec (ht : ∀ i, t i * iv i = 1) :
    (reset R keep iv).natDegree ≤ R * (univ.filter fun i => keep i = true).card ∧
    (reset R keep iv).eval 0 = 1 ∧
    ∀ j, keep j = true → jet R (t j) (reset R keep iv) = 0 := by
  rw [reset, ← prod_filter]
  refine ⟨prod_le R _ _ ?_, ?_, ?_⟩
  · intro i
    exact (natDegree_sub_le ..).trans (max_le (by simp)
      ((natDegree_mul_C_le ..).trans natDegree_X_le))
  · simp [eval_prod]
  · intro j hj
    have mem : j ∈ univ.filter (fun i => keep i = true) := mem_filter.mpr ⟨mem_univ j,hj⟩
    have eq : 1 - X * C (iv j) = -(X-C (t j)) * C (iv j) := by
      rw [neg_mul, sub_mul, ← map_mul, ht, map_one, neg_sub]
    rw [← mul_prod_erase _ _ mem, eq, map_mul, map_pow, map_mul, map_neg, jet_movement,
      mul_pow, neg_pow, eps_pow, mul_zero, zero_mul, zero_mul]

theorem move_spec (old : K) (_hr : 0 < R)
    (hu : ∀ i j, j ≠ i → (t i - t j) * inv i j = 1) (ht : ∀ i, t i * iv i = 1) :
    let p := move t R keep inv iv val old
    p.natDegree ≤ R * (univ.filter fun i => keep i = true).card ∧ p.eval 0 = old ∧
    ∀ j, keep j = true → (X - C (t j)) ^ R ∣ p - C (val j) := by
  obtain ⟨hd,he,hj⟩ := reset_spec t R keep iv ht
  dsimp only [move]
  refine ⟨(natDegree_add_le ..).trans (max_le (prescribe_degree t R keep inv val)
    ((natDegree_mul_C_le ..).trans hd)), ?_, ?_⟩
  · rw [eval_add,eval_mul,he,eval_C,one_mul,add_sub_cancel]
  · intro j h
    rw [← jet_eq_iff,map_add,map_mul,hj j h,zero_mul,add_zero]
    exact prescribe_jet t R keep inv val hu j h

end
end Sudoku.Frontier.Offset.Hermite
