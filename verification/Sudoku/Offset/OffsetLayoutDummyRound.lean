import Sudoku.Offset.OffsetLayoutDummyBase

/-! Order all eligible owner requests by round, then by owner. The missing
requests number at most r*w. This bounds the increase of the ordinal
distance for two dummy slots belonging to the same bin. -/
namespace Sudoku.Frontier.Offset.Layout.Dummy
open Finset
noncomputable section

section
variable {p w m r d : ℕ} (q : Fin w → ℕ)
    (count : ∑ y, q y = p)
    (bounds : ∀ y, m ≤ q y ∧ q y ≤ m+r)

def rounds (q : Fin w → ℕ) (m r : ℕ) : Finset (Fin ((m+r)*w)) :=
  univ.filter fun j => (finProdFinEquiv.symm j).1.val < q (finProdFinEquiv.symm j).2

include bounds in
theorem rounds_fiber (y : Fin w) :
    ((rounds q m r).filter fun j => (finProdFinEquiv.symm j).2 = y).card = q y := by
  rw [← card_range (q y)]
  refine card_bij (fun j _ => (finProdFinEquiv.symm j).1.val) ?_ ?_ ?_
  · intro j hj
    have e := (mem_filter.mp hj).2
    have l := (mem_filter.mp (mem_filter.mp hj).1).2
    rw [mem_range,← e]
    exact l
  · intro j hj k hk e
    exact finProdFinEquiv.symm.injective (Prod.ext (Fin.ext e)
      ((mem_filter.mp hj).2.trans (mem_filter.mp hk).2.symm))
  · intro i hi
    have hz := mem_range.mp hi
    refine ⟨finProdFinEquiv (⟨i,hz.trans_le (bounds y).2⟩,y),?_,?_⟩
    · simp only [rounds,mem_filter,mem_univ,Equiv.symm_apply_apply,hz,and_self]
    · simp

include count bounds in
theorem rounds_card : (rounds q m r).card = p := by
  rw [← count, card_eq_sum_card_fiberwise (s := rounds q m r) (t := univ)
      (f := fun j => (finProdFinEquiv.symm j).2) (fun _ _ => mem_univ _)]
  exact sum_congr rfl fun y _ => rounds_fiber q bounds y

def number := (rounds q m r).orderEmbOfFin (rounds_card q count bounds)

def owner (i : Fin p) : Fin w := (finProdFinEquiv.symm (number q count bounds i)).2

include count bounds in
theorem owner_count (y : Fin w) :
    (univ.filter fun j => owner q count bounds j = y).card = q y := by
  let e := number q count bounds
  let f := fun j : Fin ((m+r)*w) => (finProdFinEquiv.symm j).2
  have im : univ.image e = rounds q m r := image_orderEmbOfFin_univ _ _
  have hh : univ.filter (fun j => owner q count bounds j = y) =
      univ.filter (fun j => f (e j) = y) := rfl
  rw [hh, ← card_image_of_injective _ e.injective, ← filter_image (p := fun j => f j = y), im]
  exact rounds_fiber q bounds y

include count bounds in
theorem round_cap (hw : 0 < w) (s : Finset (Fin p)) (y : Fin w)
    (same : ∀ i ∈ s, owner q count bounds i = y)
    (near : ∀ i ∈ s, ∀ j ∈ s, i.val ≤ j.val + d) :
    s.card ≤ d / w + 1 + r := by
  by_cases hs : s.Nonempty
  · let j := s.min' hs
    have hj : j ∈ s := s.min'_mem hs
    let g := number q count bounds
    let row (i : Fin p) := (finProdFinEquiv.symm (g i)).1.val
    have eq (i) (hi : i ∈ s) : (g i).val = y.val + w * row i := by
      rw [← same i hi]
      change _ = (finProdFinEquiv (finProdFinEquiv.symm (g i))).val
      rw [Equiv.apply_symm_apply]
    have lower : w * m ≤ p := by
      rw [← count]
      simpa using sum_le_sum (s := univ) (f := fun _ => m) (g := q) (fun y _ => (bounds y).1)
    have diff (i) (hi : i ∈ s) : row i - row j ≤ d / w + r := by
      have hi' := (value_bounds g i).2
      have hj' := (value_bounds g j).1
      rw [eq i hi, Nat.add_mul, Nat.mul_comm m w] at hi'
      rw [eq j hj] at hj'
      have hn := near i hi j hj
      rw [← Nat.add_mul_div_right d r hw, Nat.le_div_iff_mul_le hw, Nat.mul_comm _ w, Nat.mul_sub]
      omega
    have le (i) (hi : i ∈ s) : row j ≤ row i := by
      have h : (g j).val ≤ (g i).val := g.monotone (s.min'_le i hi)
      rw [eq j hj,eq i hi] at h
      exact Nat.le_of_mul_le_mul_left (Nat.le_of_add_le_add_left h) hw
    rw [← card_range (d/w+1+r)]
    apply card_le_card_of_injOn (fun i => row i - row j)
    · intro i hi
      exact mem_range.mpr (show row i - row j < d/w+1+r by have := diff i hi; omega)
    · intro i hi k hk e
      have a := le i hi
      have b := le k hk
      change row i - row j = row k - row j at e
      have eq' : row i = row k := by omega
      apply g.injective
      exact Fin.ext (by rw [eq i hi,eq k hk,eq'])
  · simp [not_nonempty_iff_eq_empty.mp hs]

end

variable {ι : Type} {B : ι → ℕ} {x : ι → Bits} {w m r p : ι → ℕ}

theorem fast_owners (q : ∀ i, Fin (w i) → ℕ)
    (hw : Fast B x (fun i => unary (w i)))
    (hm : Fast B x (fun i => unary (m i)))
    (hr : Fast B x (fun i => unary (r i)))
    (hq : Fast B x (fun i => vec (w i) (fun j => unary (q i j))))
    (count : ∀ i, ∑ y, q i y = p i)
    (bounds : ∀ i y, m i ≤ q i y ∧ q i y ≤ m i+r i) :
    Fast B x (fun i => vec (p i) fun j => unary (owner (q i) (count i) (bounds i) j).val) := by
  let I := Σ i, Fin ((m i+r i)*w i)
  let π : I → ι := Sigma.fst
  have n := (hm.add hr).mul hw
  have u := context n
  have W := u.fst.trans (hw.reindex π)
  have col := u.snd.mod W
  have Q := (u.fst.trans (hq.reindex π)).get
    (j := fun j : I => (finProdFinEquiv.symm j.2).2) col
  refine compact (fun i => rounds (q i) (m i) (r i))
    (fun i => rounds_card _ (count i) (bounds i))
    (fun _ k => unary (finProdFinEquiv.symm k).2.val) n ?_ col
  apply ((u.snd.div W).lt Q).congr
  intro j
  congr 1
  apply Bool.eq_iff_iff.mpr
  simp only [rounds,decide_eq_true_eq,mem_filter,mem_univ,true_and]
  rfl

end
end Sudoku.Frontier.Offset.Layout.Dummy
