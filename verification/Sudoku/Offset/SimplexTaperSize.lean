import Sudoku.Offset.SimplexTaperRatio
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Sym.Card
import Mathlib.Data.Multiset.Filter
import Mathlib.Data.Fintype.Option
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Sudoku.Frontier.SimplexTaperSize

open Finset
noncomputable section

abbrev Index (h S : ℕ) := Sym (Option (Fin h)) S

variable {h S : ℕ}

def weight (a : Index h S) (i : Option (Fin h)) : ℕ :=
  (a : Multiset (Option (Fin h))).count i

def box (h S J : ℕ) : Finset (Index h S) :=
  univ.filter fun a => ∀ i : Fin h, weight a (some i) < J

def rim (h S J : ℕ) : Finset (Index h S) :=
  (box h S J).filter fun a => weight a none = 0 ∨
    ∃ i : Fin h, weight a (some i) = J-1

theorem all_count (h S : ℕ) : Fintype.card (Index h S) = (S+h).choose h := by
  rw [Sym.card_sym_eq_choose, Fintype.card_option, Fintype.card_fin,
    show h + 1 + S - 1 = S + h by omega, ← Nat.choose_symm (by omega : S ≤ S + h)]
  simp

theorem total (a : Index h S) : ∑ i, weight a i = S := by
  unfold weight
  rw [Multiset.sum_count_eq_card (fun _ _ => mem_univ _), Sym.card_coe]

theorem slack (a : Index h S) : weight a none = S - ∑ i, weight a (some i) := by
  have ht := total a
  rw [Fintype.sum_option] at ht
  omega

/-- Indexing by multisets with one slack coordinate is exactly indexing by
exponents of total degree at most S. -/
def coords (h S : ℕ) : Index h S ≃ {x : Fin h → ℕ // ∑ i, x i ≤ S} where
  toFun a := ⟨fun i => weight a (some i), by
    have ht := total a
    rw [Fintype.sum_option] at ht
    exact (Nat.le_add_left _ _).trans_eq ht⟩
  invFun x := ⟨Multiset.replicate (S - ∑ i, x.1 i) none +
    ∑ i, Multiset.replicate (x.1 i) (some i), by
      simp only [Multiset.card_add, Multiset.card_replicate, Multiset.card_sum]
      exact Nat.sub_add_cancel x.2⟩
  left_inv a := by
    apply Sym.ext
    apply Multiset.ext.mpr
    intro i
    cases i with
    | none =>
      simp [Sym.toMultiset, -Sym.val_eq_coe, Multiset.count_sum', Multiset.count_replicate]
      exact (slack a).symm
    | some i =>
      simp [Sym.toMultiset, -Sym.val_eq_coe, Multiset.count_sum', Multiset.count_replicate, weight]
  right_inv x := by
    apply Subtype.ext
    funext i
    simp [weight, Sym.toMultiset, -Sym.val_eq_coe, Multiset.count_sum', Multiset.count_replicate]

theorem slack_sum (h S : ℕ) :
    (h+1) * ∑ a : Index h S, weight a none = (S+h).choose h * S := by
  have same (i : Option (Fin h)) :
      ∑ a : Index h S, weight a i = ∑ a : Index h S, weight a none := by
    let e := Equiv.swap i none
    rw [← Equiv.sum_comp (Sym.equivCongr (n := S) e) (fun a => weight a none)]
    refine sum_congr rfl fun a _ => ?_
    have t := Multiset.count_map_eq_count' e a.toMultiset e.injective i
    rw [show e i = none from Equiv.swap_apply_left i none] at t
    exact t.symm
  have e : (∑ i, ∑ a : Index h S, weight a i) = (S+h).choose h * S := by
    rw [sum_comm]
    simp only [total, sum_const, card_univ, all_count, smul_eq_mul]
  simp_rw [same] at e
  simpa using e

def layer (h S j : ℕ) (i : Option (Fin h)) : Finset (Index h S) :=
  univ.filter fun a => j ≤ weight a i

theorem layer_count (i : Option (Fin h)) (j : ℕ) (hj : j ≤ S) :
    (layer h S j i).card = (S-j+h).choose h := by
  have sub (a : Index h S) (ha : a ∈ layer h S j i) :
      Multiset.replicate j i ≤ a.toMultiset :=
    Multiset.le_count_iff_replicate_le.mp (mem_filter.mp ha).2
  rw [← all_count, ← card_univ]
  refine card_bij'
    (fun a ha => ⟨a.toMultiset - Multiset.replicate j i,
      by rw [Multiset.card_sub (sub a ha), Sym.card_coe, Multiset.card_replicate]⟩)
    (fun a _ => ⟨a.toMultiset + Multiset.replicate j i,
      by rw [Multiset.card_add, Sym.card_coe, Multiset.card_replicate, Nat.sub_add_cancel hj]⟩)
    (fun _ _ => mem_univ _) ?_ ?_ ?_
  · intro a _
    apply mem_filter.mpr
    exact ⟨mem_univ _, Multiset.le_count_iff_replicate_le.mpr (by
      change Multiset.replicate j i ≤ a.toMultiset + Multiset.replicate j i
      exact le_add_self)⟩
  · exact fun a ha => Sym.ext (Multiset.sub_add_cancel (sub a ha))
  · exact fun a _ => Sym.ext Multiset.add_sub_cancel_right

def face (h S j : ℕ) (i : Option (Fin h)) : Finset (Index h S) :=
  univ.filter fun a => weight a i = j

theorem face_count (i : Option (Fin h)) (j : ℕ) (hj : j < S) :
    (face h S j i).card = (S-j+h).choose h - (S-(j+1)+h).choose h := by
  have e : face h S j i = layer h S j i \ layer h S (j+1) i := by
    ext a
    simp [face, layer]
    omega
  rw [e, card_sdiff_of_subset, layer_count i j hj.le, layer_count i (j+1) hj]
  exact fun a ha => mem_filter.mpr ⟨mem_univ _, Nat.le_of_succ_le (mem_filter.mp ha).2⟩

open SimplexTaperRatio (mass)

theorem retain {J : ℕ} (hj : J ≤ S) :
    mass h S ≤ (box h S J).card + h * mass h (S-J) := by
  let U := univ.biUnion (fun i : Fin h => layer h S J (some i))
  have sub : univ ⊆ box h S J ∪ U := by
    intro a _
    simp [box, U, layer]
    grind
  have n : U.card ≤ h * mass h (S-J) := by
    refine card_biUnion_le.trans ?_
    simp [layer_count _ _ hj, mass]
  calc
    mass h S = (univ : Finset (Index h S)).card := (card_univ.trans (all_count _ _)).symm
    _ ≤ (box h S J ∪ U).card := card_le_card sub
    _ ≤ _ := (card_union_le _ _).trans (Nat.add_le_add_left n _)

theorem boundary {J : ℕ} (hj : J ≤ S) (pos : 0 < J) :
    (rim h S J).card ≤ mass h S - mass h (S-1) +
      h * (mass h (S-(J-1)) - mass h (S-J)) := by
  let U := univ.biUnion (fun i : Fin h => face h S (J-1) (some i))
  have sub : rim h S J ⊆ face h S 0 none ∪ U := by
    intro a ha
    simpa [U,face] using (mem_filter.mp ha).2
  have n : U.card ≤ h * (mass h (S-(J-1)) - mass h (S-J)) := by
    refine card_biUnion_le.trans ?_
    simp [face_count _ (J-1) (show J-1 < S by omega), mass, Nat.sub_add_cancel pos]
  have f := face_count (h := h) none 0 (show 0 < S by omega)
  simp only [Nat.sub_zero, zero_add] at f
  exact (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add f.le n))

theorem counts {J q m : ℕ} (hh : 2 ≤ h) (hS : J ≤ S) (hJ : 1 ≤ J)
    (hlarge : 2*J ≤ S+h) (den : S ≤ m*h) (steps : q*m ≤ J-1) (expo : h^2 ≤ 2^q) :
    mass h S ≤ 2 * (box h S J).card ∧
    (rim h S J).card * (S+h) ≤ 6 * h * (box h S J).card ∧
    (∑ a ∈ box h S J, weight a none) * (h+1) ≤ 2 * S * (box h S J).card := by
  obtain ⟨slab, _, edge⟩ := SimplexTaperRatio.estimates hh hS hJ hlarge den steps expo
  have full : mass h S ≤ 2 * (box h S J).card := by
    rw [Nat.mul_comm h 2, Nat.mul_assoc] at slab
    have kept := retain (h := h) hS
    omega
  refine ⟨full, ?_, ?_⟩
  · have top := SimplexTaperRatio.outer h (S-1)
    rw [show S-1+1 = S by omega] at top
    have slices : h * (mass h (S-(J-1)) - mass h (S-J)) * (S+h) ≤
        2 * mass h S := by
      apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < h)
      rw [← Nat.mul_assoc, ← Nat.mul_assoc, ← sq, ← Nat.mul_assoc, Nat.mul_comm h 2]
      exact edge
    calc
      _ ≤ _ := Nat.mul_le_mul_right (S+h) (boundary (h := h) hS hJ)
      _ ≤ mass h S * h + 2 * mass h S := by rw [Nat.add_mul,top]; exact Nat.add_le_add_left slices _
      _ ≤ 3 * h * mass h S := by nlinarith
      _ ≤ 3 * h * (2 * (box h S J).card) := Nat.mul_le_mul_left _ full
      _ = _ := by ring
  · calc
      _ ≤ (∑ a : Index h S, weight a none) * (h+1) :=
        Nat.mul_le_mul_right _ (sum_le_sum_of_subset (subset_univ _))
      _ = mass h S * S := by rw [Nat.mul_comm, slack_sum]; rfl
      _ ≤ (2 * (box h S J).card) * S := Nat.mul_le_mul_right _ full
      _ = _ := by ring

theorem cap_count (h S J : ℕ) : (box h S J).card ≤ J^h := by
  let f : {a // a ∈ box h S J} → (Fin h → Fin J) :=
    fun a i => ⟨weight a.1 (some i), (mem_filter.mp a.2).2 i⟩
  have inj : Function.Injective f := by
    intro a b hab
    have hw (i : Fin h) : weight a.1 (some i) = weight b.1 (some i) :=
      congrArg Fin.val (congrFun hab i)
    apply Subtype.ext
    apply Sym.ext
    apply Multiset.ext.mpr
    intro i
    cases i with
    | some i => exact hw i
    | none =>
      change weight a.1 none = weight b.1 none
      rw [slack, slack]
      simp_rw [hw]
  simpa [Fintype.card_fun] using Fintype.card_le_of_injective f inj

/-- A single integer q controlling both the truncation and the relative
cost of all common boundary directions. One may take q of order log h. -/
theorem taper {h J q : ℕ} (hq : 1 ≤ q) (hh : 2*q ≤ h) (hJ : 2*q ≤ J)
    (expo : h^2 ≤ 2^q) :
    let S := (J-1)/q * h
    mass h S ≤ 2 * (box h S J).card ∧
    (box h S J).card ≤ J^h ∧
    (rim h S J).card * J ≤ 6 * q * (box h S J).card ∧
    (∑ a ∈ box h S J, (S - ∑ i, weight a (some i))) ≤ 2 * J * (box h S J).card := by
  let S := (J-1)/q * h
  obtain ⟨fit, large, steps, lower, upper⟩ := SimplexTaperRatio.parameters hq hh hJ
  obtain ⟨ret, bd, cost⟩ := counts (by omega : 2 ≤ h)
    (show J ≤ S from fit) (by omega) large le_rfl steps expo
  refine ⟨ret, cap_count _ _ _, ?_, ?_⟩
  · apply Nat.le_of_mul_le_mul_right _ (by omega : 0 < h)
    calc
      _ = (rim h S J).card * (J*h) := Nat.mul_assoc _ _ _
      _ ≤ (rim h S J).card * (q*(S+h)) := Nat.mul_le_mul_left _ lower
      _ = q * ((rim h S J).card * (S+h)) := by ring
      _ ≤ q * (6 * h * (box h S J).card) := Nat.mul_le_mul_left _ bd
      _ = _ := by ring
  · apply Nat.le_of_mul_le_mul_right _ (by omega : 0 < h+1)
    simp_rw [← slack]
    refine cost.trans ?_
    calc
      _ ≤ 2 * (J*h) * (box h S J).card := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ upper)
      _ = 2 * J * (box h S J).card * h := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.le_succ _)

end
end Sudoku.Frontier.SimplexTaperSize
