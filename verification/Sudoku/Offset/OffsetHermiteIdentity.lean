import Sudoku.Offset.OffsetHermiteDefs
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.RingTheory.Coprime.Lemmas

/-! Complementary nodal products and truncated Taylor coefficients give the
unique interpolant over any commutative ring with invertible node differences. -/
namespace Sudoku.Frontier.Offset.Hermite
open Polynomial SimplexJets SimplexJetArrays Finset
noncomputable section

variable {K : Type} [CommRing K] {v H : ℕ}

private def lifted (t : K) (z : Jet K H) : K[X] :=
  ∑ j : Fin H, C (pack z j) * (X - C t)^j.val

private theorem lifted_jet (t : K) (z : Jet K H) :
    jet H t (lifted t z) = z := by
  simp only [lifted,map_sum,map_mul,jet_C,map_pow,jet_movement,pack]
  simpa only [← Fin.sum_univ_eq_sum_range] using (jet_sum z)

private theorem lifted_degree [Nontrivial K] (t : K) (z : Jet K H) (p : 0 < H) :
    (lifted t z).natDegree < H := by
  rw [← Nat.le_sub_one_iff_lt p]
  refine natDegree_sum_le_of_forall_le _ _ fun j _ => ?_
  apply (natDegree_C_mul_le _ _).trans
  rw [(monic_X_sub_C t).natDegree_pow,natDegree_X_sub_C,mul_one]
  exact Nat.le_sub_one_of_lt j.isLt

private theorem degree [Nontrivial K] (t : Fin v → K) (H : ℕ) (s : Finset (Fin v)) :
    (∏ i ∈ s, (X - C (t i))^H).natDegree = s.card * H := by
  rw [natDegree_prod_of_monic _ _ (fun i _ => (monic_X_sub_C (t i)).pow H)]
  simp [(monic_X_sub_C _).natDegree_pow]

private theorem block_degree [Nontrivial K] (t : Fin v → K) (H : ℕ) (i : Fin v) :
    (block t H i).natDegree = (v-1)*H := by
  have eq : block t H i = ∏ j ∈ univ.erase i, (X - C (t j))^H := by
    unfold block
    rw [← mul_prod_erase _ _ (mem_univ i),ite_eq_left rfl,one_mul]
    exact prod_congr rfl fun j hj => ite_eq_right (mem_erase.mp hj).1
  rw [eq,degree,card_erase_of_mem (mem_univ i),card_univ,Fintype.card_fin]

private theorem block_zero (t : Fin v → K) (H : ℕ) (i j : Fin v) (h : i ≠ j) :
    jet H (t i) (block t H j) = 0 := by
  unfold block
  rw [← mul_prod_erase _ _ (mem_univ i),ite_eq_right h,map_mul,map_pow,jet_movement,
    eps_pow,zero_mul]

set_option maxHeartbeats 600000 in
theorem identity (t : Fin v → K) (H : ℕ) (inv : Fin v → Fin v → K) (f : K[X])
    (hd : f.natDegree < v*H) (hu : ∀ i j, j ≠ i → (t i - t j) * inv i j = 1)
    (hw : ∀ i, jet H (t i) (block t H i) * weight t H inv i (jet H (t i) f) =
      jet H (t i) f) :
    f.eval 0 = result t H inv (fun i => jet H (t i) f) := by
  nontriviality K
  have pos : 0 < v*H := lt_of_le_of_lt (Nat.zero_le _) hd
  have hp : 1 ≤ v := Nat.pos_of_mul_pos_right pos
  let w (i : Fin v) := weight t H inv i (jet H (t i) f)
  let g := ∑ i, block t H i * lifted (t i) (w i)
  have small : g.natDegree < v*H := by
    rw [← Nat.le_sub_one_iff_lt pos]
    refine natDegree_sum_le_of_forall_le _ _ fun i _ => Nat.le_sub_one_of_lt ?_
    apply (natDegree_mul_le ..).trans_lt
    rw [block_degree]
    have eq : (v-1)*H + H = v*H := by
      rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hp]
    exact (Nat.add_lt_add_left (lifted_degree (t i) (w i) (Nat.pos_of_mul_pos_left pos)) _).trans_eq eq
  have dvd : (∏ i, (X - C (t i))^H) ∣ f - g := by
    refine Fintype.prod_dvd_of_coprime ?_ ?_
    · intro i j e
      exact (isCoprime_X_sub_C_of_isUnit_sub
        (IsUnit.of_mul_eq_one _ (hu i j e.symm))).pow
    · intro i
      rw [← jet_eq_iff]
      unfold g
      rw [map_sum,sum_eq_single i]
      · rw [map_mul,lifted_jet]
        exact (hw i).symm
      · intro j _ h
        rw [map_mul,block_zero t H i j h.symm,zero_mul]
      · simp
  have hg : f = g := by
    by_contra hn
    have mono := monic_prod_of_monic univ _ (fun i _ => (monic_X_sub_C (t i)).pow H)
    have le := mono.natDegree_le_of_dvd (sub_ne_zero.mpr hn) dvd
    rw [degree,card_univ,Fintype.card_fin] at le
    exact (not_lt_of_ge le) ((natDegree_sub_le _ _).trans_lt (max_lt hd small))
  refine (congrArg (fun p : K[X] => p.eval 0) hg).trans ?_
  simp only [g,lifted,w,result,eval_finsetSum,eval_mul,eval_C,eval_pow,eval_sub,eval_X]

end
end Sudoku.Frontier.Offset.Hermite
