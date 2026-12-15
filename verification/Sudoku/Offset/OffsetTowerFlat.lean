import Sudoku.Offset.OffsetTowerFlatBase
import Sudoku.Offset.OffsetTowerDigitsDef

/-! Triangular convolutions on nested jet rings reduce to a single sum.
A term is retained when subtracting its mixed-radix address requires
no borrowing at any digit. -/

namespace Sudoku.Frontier.Offset.Tower
open SimplexModArrays Finset
attribute [local instance] SimplexModArrays.Tower.ring
noncomputable section

variable {K : Type} [CommRing K] (M : Machine K) {h : ℕ} {hs : List ℕ}
variable (j : Fin (h::hs).prod)
variable (a : Fin ((lo j).val+1)) (b : Fin ((hi j).val+1))

private def mix : Fin (j.val+1) :=
  ⟨a.val + h*b.val, Nat.lt_succ_of_le
    ((Nat.add_le_add (Nat.le_of_lt_succ a.isLt)
      (Nat.mul_le_mul_left h (Nat.le_of_lt_succ b.isLt))).trans_eq
        (Nat.mod_add_div j.val h))⟩

private theorem mix_low : (mix j a b).val % h = a.val := by
  change (a.val + h*b.val) % h = a.val
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt
    (Nat.le_of_lt_succ a.isLt) (lo j).isLt)]

private theorem mix_high : (mix j a b).val / h = b.val := by
  change (a.val + h*b.val) / h = b.val
  rw [Nat.add_mul_div_left _ _ (head_pos j), Nat.div_eq_of_lt (Nat.lt_of_le_of_lt
    (Nat.le_of_lt_succ a.isLt) (lo j).isLt), Nat.zero_add]

private theorem mix_diff : j.val - (mix j a b).val =
    ((lo j).val - a.val) + h*((hi j).val - b.val) := by
  have hj : (lo j).val + h*(hi j).val = j.val := Nat.mod_add_div _ _
  have hb := Nat.mul_le_mul_left h (Nat.le_of_lt_succ b.isLt)
  have ha := Nat.le_of_lt_succ a.isLt
  rw [Nat.mul_sub]
  change j.val - (a.val + h*b.val) = _
  omega

private theorem sum_digits (f : Fin (j.val+1) → K) :
    (∑ q : Fin (j.val+1), if ok (h::hs) q.val j.val then f q else 0) =
      ∑ a : Fin ((lo j).val+1), ∑ b : Fin ((hi j).val+1),
        if ok hs b.val (hi j).val then f (mix j a b) else 0 := by
  let P := Fin ((lo j).val+1) × Fin ((hi j).val+1)
  let body := fun p : P => if ok hs p.2.val (hi j).val then f (mix j p.1 p.2) else 0
  let g := fun q : Fin (j.val+1) => if ok hs (q.val/h) (hi j).val then f q else 0
  let S := univ.filter fun q : Fin (j.val+1) => q.val%h ≤ j.val%h
  have filtered : (∑ q : Fin (j.val+1), if ok (h::hs) q.val j.val then f q else 0) =
      ∑ q ∈ S, g q := by
    unfold S
    rw [sum_filter]
    apply sum_congr rfl
    intro q _
    by_cases e : q.val%h ≤ j.val%h <;> simp [ok,e,g,hi]
    rfl
  rw [filtered, ← Fintype.sum_prod_type body]
  symm
  refine sum_bij (fun p _ => mix j p.1 p.2) ?_ ?_ ?_ ?_
  · intro p _
    apply mem_filter.mpr
    rw [mix_low]
    exact ⟨mem_univ _,Nat.le_of_lt_succ p.1.isLt⟩
  · intro p _ q _ e
    refine Prod.ext (Fin.ext ?_) (Fin.ext ?_)
    · rw [← mix_low j p.1 p.2, e, mix_low]
    · rw [← mix_high j p.1 p.2, e, mix_high]
  · intro q hq
    have hq₁ := (mem_filter.mp hq).2
    have hq₂ := Nat.div_le_div_right (Nat.le_of_lt_succ q.isLt) (c:=h)
    exact ⟨(⟨q.val%h,Nat.lt_succ_of_le hq₁⟩,⟨q.val/h,Nat.lt_succ_of_le hq₂⟩),
      mem_univ _, Fin.ext (Nat.mod_add_div q.val h)⟩
  · intro p _
    simp only [body,g,mix_high]

theorem pack_pair (x : (tower M (h::hs)).scalar)
    (u : Fin h) (v : Fin hs.prod) (e : j.val = u.val + h*v.val) :
    pack M (h::hs) x j = pack M hs (SimplexJetArrays.pack
      (K:=(tower M hs).scalar) (H:=h) x u) v := by
  have el : lo j = u := by
    apply Fin.ext
    change j.val % h = _
    rw [e, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt u.isLt]
  have eh : hi j = v := by
    apply Fin.ext
    change j.val / h = _
    rw [e,Nat.add_mul_div_left _ _ (head_pos j),Nat.div_eq_of_lt u.isLt,Nat.zero_add]
  rw [pack_cons,el,eh]

theorem pack_mul (hs : List ℕ) (x y : (tower M hs).scalar) (j : Fin hs.prod) :
    pack M hs (x*y) j = ∑ q : Fin (j.val+1),
      if ok hs q.val j.val then
        pack M hs x ⟨q.val,by omega⟩ * pack M hs y ⟨j.val - q.val,by omega⟩
      else 0 := by
  induction hs with
  | nil =>
    have hz : j.val = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ j.isLt)
    change (x : K)*y = ∑ _q : Fin (j.val+1), (x : K)*y
    simp [hz]
  | cons h hs ih =>
    let px := SimplexJetArrays.pack (K:=(tower M hs).scalar) (H:=h) x
    let py := SimplexJetArrays.pack (K:=(tower M hs).scalar) (H:=h) y
    have root : pack M (h::hs) (x*y) j =
        pack M hs (SimplexJetArrays.convolution px py (lo j)) (hi j) :=
      congrArg (fun z => pack M hs z (hi j)) (congrFun
        (SimplexJetArrays.pack_mul (K:=(tower M hs).scalar) (H:=h) x y) (lo j))
    rw [root,SimplexJetArrays.convolution,pack_sum,sum_digits]
    apply sum_congr rfl
    intro a _
    rw [ih]
    apply sum_congr rfl
    intro b _
    rw [pack_pair M _ x ⟨a.val,by omega⟩ ⟨b.val,by omega⟩ rfl,
      pack_pair M _ y ⟨(lo j).val-a.val,by omega⟩ ⟨(hi j).val-b.val,by omega⟩
        (mix_diff j a b)]

end
end Sudoku.Frontier.Offset.Tower
