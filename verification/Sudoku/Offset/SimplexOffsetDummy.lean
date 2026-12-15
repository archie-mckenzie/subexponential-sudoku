import Mathlib.Tactic

/-! Distribute the unfilled slots in round-robin order after grouping by bin.
The final incomplete rounds need no constraints on their ordering. -/

namespace Sudoku.Frontier.SimplexOffsetDummy
open Finset
open scoped Classical
noncomputable section

variable {X Z D : Type*} [Fintype X] [Nonempty X] [Fintype Z] [Fintype D]
    [DecidableEq X] [DecidableEq Z] {B m r : ℕ}

private def contiguous (bin : D → Z)
    (cap : ∀ z, (univ.filter fun t => bin t = z).card ≤ B) :
    { e : D ≃ Fin (Fintype.card D) //
      ∀ a b, bin a = bin b → (e a).val ≤ (e b).val + B } := by
  classical
  let order := Fintype.equivFin Z
  let prev := fun z => univ.filter fun t => order (bin t) < order z
  let block := fun z => univ.filter fun t => bin t = z
  let idx := fun z => Fintype.equivFinOfCardEq (α := {t // bin t = z})
    (show Fintype.card {t // bin t = z} = (block z).card by
      rw [Fintype.card_subtype])
  have dis (z) : Disjoint (prev z) (block z) := by
    rw [disjoint_left]
    intro t ht hb
    have h := (mem_filter.mp ht).2
    rw [(mem_filter.mp hb).2] at h
    exact lt_irrefl _ h
  have room (z) : (prev z).card + (block z).card ≤ Fintype.card D := by
    rw [← card_union_of_disjoint (dis z)]
    exact card_le_univ _
  have next (y z) (lt : order y < order z) :
      (prev y).card + (block y).card ≤ (prev z).card := by
    rw [← card_union_of_disjoint (dis y)]
    apply card_le_card
    intro t ht
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    rcases mem_union.mp ht with h | h
    · exact lt_trans (mem_filter.mp h).2 lt
    · rwa [(mem_filter.mp h).2]
  let serial := fun t => (idx (bin t) ⟨t,rfl⟩).val
  have bound (t) : serial t < (block (bin t)).card := (idx _ _).isLt
  let rank := fun t => (⟨(prev (bin t)).card + serial t,
    lt_of_lt_of_le (Nat.add_lt_add_left (bound t) _) (room (bin t))⟩ : Fin (Fintype.card D))
  have lt (a b) (h : order (bin a) < order (bin b)) : rank a < rank b := by
    show (prev (bin a)).card + serial a < (prev (bin b)).card + serial b
    exact lt_of_lt_of_le (Nat.add_lt_add_left (bound a) _)
      ((next _ _ h).trans (Nat.le_add_right ..))
  have inj : Function.Injective rank := by
    intro a b he
    have eq : bin a = bin b := order.injective (le_antisymm
      (le_of_not_gt (fun h => (lt b a h).ne he.symm))
      (le_of_not_gt (fun h => (lt a b h).ne he)))
    have h : (prev (bin a)).card + serial a = (prev (bin b)).card + serial b :=
      congrArg Fin.val he
    rw [eq] at h
    have serial_eq := Nat.add_left_cancel h
    let ia : {t // bin t = bin b} := ⟨a,eq⟩
    let ib : {t // bin t = bin b} := ⟨b,rfl⟩
    have ha : (idx (bin b) ia).val = serial a := by
      dsimp [ia,serial]
      generalize bin b = z at eq ⊢
      subst z
      rfl
    have eq' : ia = ib := (idx _).injective (Fin.ext (ha.trans serial_eq))
    exact congrArg Subtype.val eq'
  refine ⟨Equiv.ofBijective rank ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨inj,(Fintype.card_fin _).symm⟩), ?_⟩
  intro a b eq
  change (prev (bin a)).card + serial a ≤ (prev (bin b)).card + serial b + B
  rw [eq]
  have h := (bound a).le.trans (cap (bin a))
  omega

private theorem one_round_bound (s : Finset (Fin m)) {n : ℕ} (hn : 0 < n)
    (spread : ∀ i ∈ s, ∀ j ∈ s, n * i.val ≤ n * j.val + B) :
    s.card ≤ B / n + 1 := by
  by_cases hs : s.Nonempty
  · let j := s.min' hs
    rw [← card_range (B / n + 1)]
    apply card_le_card_of_injOn (fun i => i.val - j.val)
    · intro i hi
      change i.val - j.val ∈ range (B / n + 1)
      rw [mem_range, Nat.lt_succ_iff, Nat.le_div_iff_mul_le hn, mul_comm, Nat.mul_sub]
      exact Nat.sub_le_iff_le_add'.mpr (spread i hi j (s.min'_mem hs))
    · intro i hi k hk h
      have hj : j.val ≤ i.val := s.min'_le i hi
      have hk' : j.val ≤ k.val := s.min'_le k hk
      change i.val - j.val = k.val - j.val at h
      exact Fin.ext (by omega)
  · rw [not_nonempty_iff_eq_empty.mp hs]; simp

/-- Enumerate slots in bin order. Use the same number of complete rounds
for every owner, then satisfy the remaining quotas in any order. -/
def assignData (bin : D → Z) (q : X → ℕ)
    (cap : ∀ z, (univ.filter fun t => bin t = z).card ≤ B)
    (count : ∑ x, q x = Fintype.card D)
    (bounds : ∀ x, m ≤ q x ∧ q x ≤ m + r) :
    { a : D → X // (∀ x, (univ.filter fun t => a t = x).card = q x) ∧
      (∀ x z, (univ.filter fun t => a t = x ∧ bin t = z).card ≤
        B / Fintype.card X + 1 + r) } := by
  classical
  obtain ⟨rank, near⟩ := contiguous bin cap
  let Y := Σ x, Fin (q x - m)
  have total : m * Fintype.card X + Fintype.card Y = Fintype.card D := by
    rw [← count]
    dsimp [Y]
    rw [Fintype.card_sigma]
    simp only [Fintype.card_fin]
    calc
      _ = ∑ x, (m + (q x - m)) := by simp [sum_add_distrib, mul_comm]
      _ = _ := sum_congr rfl fun x _ => Nat.add_sub_of_le (bounds x).1
  let numbered : Fin m × X ≃ Fin (m * Fintype.card X) :=
    ((Equiv.refl _).prodCongr (Fintype.equivFin X)).trans finProdFinEquiv
  let e : (Fin m × X) ⊕ Y ≃ D :=
    ((numbered.sumCongr (Fintype.equivFin Y)).trans finSumFinEquiv).trans
      ((finCongr total).trans rank.symm)
  have pos (i : Fin m) (x : X) : (rank (e (Sum.inl (i,x)))).val =
      (Fintype.equivFin X x).val + Fintype.card X * i.val := by
    simp only [e,Equiv.trans_apply,Equiv.apply_symm_apply, Equiv.sumCongr_apply, Sum.map_inl,
      finSumFinEquiv_apply_left]
    rfl
  let label : (Fin m × X) ⊕ Y → X := Sum.elim Prod.snd Sigma.fst
  let a := label ∘ e.symm
  have tail (x : X) : (∑ y : Y, if y.1 = x then 1 else (0 : ℕ)) = q x - m := by
    rw [Fintype.sum_sigma, sum_eq_single x]
    · simp
    · intro y _ hy
      simp [hy]
    · simp
  have card (x : X) : (univ.filter fun t => a t = x).card = q x := by
    rw [card_filter, ← Equiv.sum_comp e, Fintype.sum_sum_type]
    simp only [a, Function.comp_apply, Equiv.symm_apply_apply, label,
      Sum.elim_inl, Sum.elim_inr]
    rw [tail, Fintype.sum_prod_type]
    simpa using Nat.add_sub_of_le (bounds x).1
  refine ⟨a,card,?_⟩
  intro x z
  let s := univ.filter fun i : Fin m => bin (e (Sum.inl (i,x))) = z
  have hs : s.card ≤ B / Fintype.card X + 1 := by
    apply one_round_bound s Fintype.card_pos
    intro i hi j hj
    have hb := near _ _ (((mem_filter.mp hi).2).trans (mem_filter.mp hj).2.symm)
    rw [pos, pos] at hb
    omega
  rw [card_filter, ← Equiv.sum_comp e, Fintype.sum_sum_type]
  apply Nat.add_le_add
  · rw [Fintype.sum_prod_type]
    apply le_trans _ hs
    unfold s
    rw [card_filter]
    apply sum_le_sum
    intro i _
    rw [sum_eq_single x]
    · simp [a,label]
    · intro y _ hy
      simp [a,label,hy]
    · simp
  · calc
      _ ≤ ∑ y : Y, if y.1 = x then 1 else (0 : ℕ) := by
        apply sum_le_sum
        intro y _
        simp only [a,Function.comp_apply,Equiv.symm_apply_apply,label,Sum.elim_inr]
        by_cases h : y.1 = x
        · simp only [h, true_and, ↓reduceIte]
          split <;> simp
        · simp [h]
      _ = q x - m := tail x
      _ ≤ r := by have h := (bounds x).2; omega

theorem assign (bin : D → Z) (q : X → ℕ)
    (cap : ∀ z, (univ.filter fun t => bin t = z).card ≤ B)
    (count : ∑ x, q x = Fintype.card D)
    (bounds : ∀ x, m ≤ q x ∧ q x ≤ m + r) :
    ∃ a : D → X, (∀ x, (univ.filter fun t => a t = x).card = q x) ∧
      (∀ x z, (univ.filter fun t => a t = x ∧ bin t = z).card ≤
        B / Fintype.card X + 1 + r) := by
  let d := assignData bin q cap count bounds
  exact ⟨d.val, d.property⟩

end
end Sudoku.Frontier.SimplexOffsetDummy
