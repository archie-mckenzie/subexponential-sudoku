import Sudoku.Digits.Encoding.EncodingSize
import Mathlib.Algebra.BigOperators.Fin

/-! Arithmetic numbering of selector and counter variables for cell-dependent
radices. All indices arise from additions and multiplications of natural numbers. -/
namespace Sudoku.Frontier.DigitWireMembershipNumber

open EncodingSize
open scoped BigOperators

def base (k : ℕ) (r : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | i + 1 => base k r i + k * (2 * r i + 1)

def sel (k : ℕ) (r : ℕ → ℕ) (i g x : ℕ) : ℕ :=
  base k r i + g * (2 * r i + 1) + x

def state (k : ℕ) (r : ℕ → ℕ) (i g x : ℕ) : ℕ :=
  sel k r i g (r i + x)

theorem base_monotone (k : ℕ) (r : ℕ → ℕ) : Monotone (base k r) := by
  apply monotone_nat_of_le_succ
  intro i
  exact Nat.le_add_right _ _

theorem base_eq_sum (k : ℕ) (r : ℕ → ℕ) (N : ℕ) :
    base k r N = ∑ i : Fin N, k * (2 * r i.val + 1) := by
  induction N with
  | zero => simp [base]
  | succ N ih =>
    rw [Fin.sum_univ_castSucc, base, ih]
    rfl

theorem base_eq_card (k : ℕ) (r : ℕ → ℕ) (N : ℕ) :
    base k r N = Fintype.card (DigitVar k (fun i : Fin N => r i.val)) := by
  rw [base_eq_sum, card_digitVar]
  simp [Nat.mul_add, Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

theorem base_le_of_total_le {k : ℕ} (hk : k ≠ 0) (t : ℕ → ℕ) (N X : ℕ)
    (h : ∑ i : Fin N, t i.val ≤ N * X ^ k) :
    base k (fun j => digitRadix k (t j)) N ≤ k * N * (2 * X + 3) := by
  rw [base_eq_card]
  simpa using card_digitVar_of_total_le hk (fun i : Fin N => t i.val) X (by simpa using h)

private def slot {v : ℕ} : Fin v ⊕ Fin (v + 1) → ℕ
  | .inl x => x.val
  | .inr x => v + x.val

private theorem slot_lt {v : ℕ} (x : Fin v ⊕ Fin (v + 1)) : slot x < 2 * v + 1 := by
  cases x with
  | inl x => have := x.isLt; simp only [slot]; omega
  | inr x => have := x.isLt; simp only [slot]; omega

private theorem slot_inj {v : ℕ} : Function.Injective (@slot v) := by
  intro i j h
  cases i with
  | inl i =>
    cases j with
    | inl j => exact congrArg Sum.inl (Fin.ext h)
    | inr j => have := i.isLt; simp only [slot] at h; omega
  | inr i =>
    cases j with
    | inl j => have := j.isLt; simp only [slot] at h; omega
    | inr j => exact congrArg Sum.inr (Fin.ext (Nat.add_left_cancel h))

variable {N : ℕ} (k : ℕ) (r : ℕ → ℕ)

abbrev Var (N k : ℕ) (r : ℕ → ℕ) := DigitVar k (fun i : Fin N => r i.val)

private def localIndex {i : Fin N} (g : Fin k) (x : Fin (r i.val) ⊕ Fin (r i.val + 1)) :=
  g.val * (2 * r i.val + 1) + slot x

private theorem local_lt {i : Fin N} (g : Fin k) (x : Fin (r i.val) ⊕ Fin (r i.val + 1)) :
    localIndex k r (i := i) g x < k * (2 * r i.val + 1) := by
  have h := Nat.mul_le_mul_right (2 * r i.val + 1) g.isLt
  rw [Nat.succ_mul] at h
  have hx := slot_lt x
  unfold localIndex
  omega

def index (v : Var N k r) : Fin (base k r N) :=
  ⟨base k r v.1.val + localIndex k r (i := v.1) v.2.1 v.2.2, by
    have h := local_lt k r (i := v.1) v.2.1 v.2.2
    exact (Nat.add_lt_add_left h _).trans_le (base_monotone k r v.1.isLt)⟩

@[simp] theorem index_sel (i : Fin N) (g : Fin k) (x : Fin (r i.val)) :
    (index k r (N := N) ⟨i,g,.inl x⟩).val = sel k r i.val g.val x.val := by
  simp [index, sel, localIndex, slot, Nat.add_assoc]

@[simp] theorem index_state (i : Fin N) (g : Fin k) (x : Fin (r i.val + 1)) :
    (index k r (N := N) ⟨i,g,.inr x⟩).val = state k r i.val g.val x.val := by
  simp [index, state, sel, localIndex, slot, Nat.add_assoc]

private theorem distinct_blocks (a b : Var N k r) (h : a.1.val < b.1.val) :
    (index k r a).val < (index k r b).val := by
  have hm := base_monotone k r (show a.1.val + 1 ≤ b.1.val from h)
  change base k r a.1.val + _ ≤ _ at hm
  have hlocal := local_lt k r (i := a.1) a.2.1 a.2.2
  change base k r a.1.val + _ < base k r b.1.val + _
  omega

private theorem distinct_digits {i : Fin N} (g h : Fin k) (x y : Fin (r i.val) ⊕ Fin (r i.val + 1))
    (hgh : g.val < h.val) : localIndex k r (i := i) g x < localIndex k r (i := i) h y := by
  have hm := Nat.mul_le_mul_right (2 * r i.val + 1) hgh
  rw [Nat.succ_mul] at hm
  have hx := slot_lt x
  unfold localIndex
  omega

theorem index_injective : Function.Injective (index (N := N) k r) := by
  intro a b hab
  have hval := congrArg Fin.val hab
  have hi : a.1 = b.1 := by
    apply Fin.ext
    rcases lt_trichotomy a.1.val b.1.val with h | h | h
    · exact False.elim ((distinct_blocks k r a b h).ne hval)
    · exact h
    · exact False.elim ((distinct_blocks k r b a h).ne hval.symm)
  rcases a with ⟨i,g,x⟩
  rcases b with ⟨j,h,y⟩
  change i = j at hi
  subst j
  change base k r i.val + localIndex k r (i := i) g x = base k r i.val + localIndex k r (i := i) h y at hval
  have hl := Nat.add_left_cancel hval
  have hg : g = h := by
    apply Fin.ext
    rcases lt_trichotomy g.val h.val with hlt | he | hlt
    · exact False.elim ((distinct_digits k r (i := i) g h x y hlt).ne hl)
    · exact he
    · exact False.elim ((distinct_digits k r (i := i) h g y x hlt).ne hl.symm)
  subst h
  have hx : x = y := slot_inj (Nat.add_left_cancel hl)
  cases hx
  rfl

theorem index_bijective : Function.Bijective (index (N := N) k r) := by
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  exact ⟨index_injective k r, by simp [base_eq_card]⟩

end Sudoku.Frontier.DigitWireMembershipNumber
