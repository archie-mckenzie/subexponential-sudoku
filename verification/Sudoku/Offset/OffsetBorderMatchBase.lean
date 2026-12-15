import Sudoku.Offset.SimplexColorPair
import Mathlib.GroupTheory.Perm.Fin

/-! Number each color by counting its earlier occurrences. A balanced pair
then matches rows and columns of equal rank. This gives a permutation of
auxiliary indices whose sign is independent of all original row colors. -/
namespace Sudoku.Frontier.Offset.Border
open SimplexColorPair SimplexBlockSplit Finset
noncomputable section
variable {A : Type} [Fintype A] (e : Fin (Fintype.card A) ≃ A) (c : A → Bool) (b : Bool)

def prior (k : ℕ) : ℕ :=
  (univ.filter fun j : Fin (Fintype.card A) => c (e j) = b ∧ j.val < k).card

theorem prior_full :
    prior e c b (Fintype.card A) = Fintype.card (Fiber c b) := by
  let f : {j : Fin (Fintype.card A) // c (e j) = b} ≃ Fiber c b :=
    e.subtypeEquiv (fun _ => Iff.rfl)
  rw [← Fintype.card_congr f,Fintype.card_subtype]
  simp only [prior, Fin.isLt, and_true]

private theorem prior_strict (j : Fin (Fintype.card A)) (hj : c (e j) = b) {l : ℕ}
    (hl : j.val < l) : prior e c b j.val < prior e c b l := by
  apply card_lt_card
  constructor
  · intro k hk
    obtain ⟨hu,h,h'⟩ := mem_filter.mp hk
    exact mem_filter.mpr ⟨hu,h,h'.trans hl⟩
  · intro h
    have := mem_filter.mp (h (mem_filter.mpr ⟨mem_univ j,hj,hl⟩))
    exact lt_irrefl _ this.2.2

private def rank (a : Fiber c b) : Fin (Fintype.card (Fiber c b)) :=
  ⟨prior e c b (e.symm a.val).val, by
    rw [← prior_full e]
    exact prior_strict _ _ _ _ (by simpa using a.property) (Fin.isLt _)⟩

private theorem rank_injective : Function.Injective (rank e c b) := by
  intro a a' he
  have h := congrArg Fin.val he
  change prior e c b (e.symm a.val).val = prior e c b (e.symm a'.val).val at h
  rcases lt_trichotomy (e.symm a.val).val (e.symm a'.val).val with hl|hl|hl
  · exact False.elim ((prior_strict e c b (e.symm a.val)
      (by simpa using a.property) hl).ne h)
  · exact Subtype.ext (e.symm.injective (Fin.ext hl))
  · exact False.elim ((prior_strict e c b (e.symm a'.val)
      (by simpa using a'.property) hl).ne h.symm)

def fiber : Fin (Fintype.card (Fiber c b)) ≃ Fiber c b :=
  (Equiv.ofBijective (rank e c b) ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨rank_injective e c b,(Fintype.card_fin _).symm⟩)).symm

theorem fiber_rank (a : Fiber c b) :
    ((fiber e c b).symm a).val = prior e c b (e.symm a.val).val := rfl

theorem lookup (q : Fin (Fintype.card (Fiber c b))) :
    (univ.filter fun j : Fin (Fintype.card A) => prior e c b (j.val+1) ≤ q.val).card =
      (e.symm (fiber e c b q).val).val := by
  let z := e.symm (fiber e c b q).val
  have hz : c (e z) = b := by simpa [z] using (fiber e c b q).property
  have hq : prior e c b z.val = q.val := by
    unfold z
    rw [← fiber_rank,Equiv.symm_apply_apply]
  suffices hh : (univ.filter fun j : Fin (Fintype.card A) =>
      prior e c b (j.val+1) ≤ q.val) = Iio z by
    rw [hh, Fin.card_Iio]
  ext j
  simp only [mem_filter, mem_univ, true_and, mem_Iio, ← hq]
  constructor
  · exact fun h => by
      by_contra hn
      exact (prior_strict e c b z hz (Nat.lt_succ_of_le (le_of_not_gt hn))).not_ge h
  · intro h
    exact card_le_card (fun k hk => mem_filter.mpr
      ⟨mem_univ _, (mem_filter.mp hk).2.1, (mem_filter.mp hk).2.2.trans_le h⟩)

def matching (p : Pair A) : p.Match := fun r =>
  (fiber e p.1.1 r).symm.trans ((finCongr (p.2 r)).trans (fiber e p.1.2 r))

def shuffle (p : Pair A) : Equiv.Perm A where
  toFun a := (matching e p (p.1.1 a) ⟨a,rfl⟩).val
  invFun a := ((matching e p (p.1.2 a)).symm ⟨a,rfl⟩).val
  left_inv a := by
    have h (v : Bool) (j : Fiber p.1.2 v) :
        ((matching e p (p.1.2 j.val)).symm ⟨j.val,rfl⟩).val = ((matching e p v).symm j).val := by
      obtain ⟨w,rfl⟩ := j
      rfl
    dsimp only
    rw [h,Equiv.symm_apply_apply]
  right_inv a := by
    have h (v : Bool) (j : Fiber p.1.1 v) :
        (matching e p (p.1.1 j.val) ⟨j.val,rfl⟩).val = (matching e p v j).val := by
      obtain ⟨w,rfl⟩ := j
      rfl
    dsimp only
    rw [h,Equiv.apply_symm_apply]

theorem shuffle_apply (p : Pair A) (v : Bool) (a : Fiber p.1.1 v) :
    shuffle e p a.val = (matching e p v a).val := by
  obtain ⟨a,rfl⟩ := a
  rfl

def perm (p : Pair A) := e.symm.permCongr (shuffle e p)

theorem sign_perm {I K : Type} [Fintype I] [DecidableEq I] [DecidableEq A] [CommRing K]
    (p : Pair A) (d : I → Bool) :
    sign K d p.1.1 p.1.2 (matching e p) = ((Equiv.Perm.sign (perm e p) : ℤ) : K) := by
  let g := separate d p.1.1
  let h := separateCol d p.1.1 p.1.2 (matching e p)
  have eq : h = g.trans (Equiv.sumCongr (Equiv.refl I) (shuffle e p)) := by
    ext z
    rcases z with ((a|a)|(a|a))
    · rfl
    · exact congrArg (Sum.inr (α := I)) (shuffle_apply e p false a).symm
    · rfl
    · exact congrArg (Sum.inr (α := I)) (shuffle_apply e p true a).symm
  change ((Equiv.Perm.sign (h.trans g.symm) : ℤ) : K) = _
  rw [eq,show (g.trans (Equiv.sumCongr (Equiv.refl I) (shuffle e p))).trans g.symm =
      g.symm.permCongr (Equiv.sumCongr (Equiv.refl I) (shuffle e p)) from rfl]
  simp [perm]
def inversions {n : ℕ} (σ : Equiv.Perm (Fin n)) :=
  ∑ j, (univ.filter (fun i => i < j ∧ ¬σ i < σ j)).card

theorem sign_inv {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    σ.sign = (-1)^inversions σ := by
  rw [Equiv.Perm.sign_eq_prod_prod_Iio, inversions, ← Finset.prod_pow_eq_pow_sum]
  refine prod_congr rfl ?_
  intro j _
  rw [← prod_const]
  have eq : univ.filter (fun i => i < j ∧ ¬σ i < σ j) =
      (Iio j).filter (fun i => ¬σ i < σ j) := by ext a; simp
  rw [eq,prod_filter]
  refine prod_congr rfl ?_
  intro i _
  split <;> simp_all

end
end Sudoku.Frontier.Offset.Border
