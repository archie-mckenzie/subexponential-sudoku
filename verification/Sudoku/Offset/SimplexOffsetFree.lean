import Mathlib.Tactic

/-! Load balancing of the real targets into bins of equal capacity.
At each step only the current target's owners can rule out bins. -/

namespace Sudoku.Frontier.SimplexOffsetBalance
open Finset
open scoped Classical

variable {T X Z : Type*} [Fintype T] [Fintype Z] [DecidableEq X] [DecidableEq Z]
  {B H d m : ℕ} (owners : T → Finset X)

def load (s : Finset T) (f : T → Z × Fin B) (x : X) (z : Z) : ℕ :=
  (s.filter fun t => x ∈ owners t ∧ (f t).1 = z).card

def saturated (s : Finset T) (f : T → Z × Fin B) (x : X) (H : ℕ) : Finset Z :=
  univ.filter fun z => H ≤ load owners s f x z

theorem saturated_bound (s : Finset T) (f : T → Z × Fin B) (x : X)
    (mass : (univ.filter fun t => x ∈ owners t).card ≤ m) :
    (saturated owners s f x H).card * H ≤ m := by
  let Q := s.filter fun t => x ∈ owners t
  let C := saturated owners s f x H
  calc
    _ = ∑ _z ∈ C, H := by simp [C]
    _ ≤ ∑ z ∈ C, (Q.filter fun t => (f t).1 = z).card := by
      apply sum_le_sum
      intro z hz
      simpa only [Q, filter_filter, load] using (mem_filter.mp hz).2
    _ = (Q.filter fun t => (f t).1 ∈ C).card :=
      sum_card_fiberwise_eq_card_filter Q C fun t => (f t).1
    _ ≤ Q.card := card_filter_le ..
    _ ≤ _ := (card_le_card (filter_subset_filter _ (subset_univ s))).trans mass

theorem free_slot (s : Finset T) (f : T → Z × Fin B) (t : T) (ht : t ∉ s)
    (few : (owners t).card ≤ d)
    (mass : ∀ x, (univ.filter fun a => x ∈ owners a).card ≤ m)
    (room : 2 * Fintype.card T ≤ Fintype.card Z * B)
    (cap : 4 * d * m ≤ Fintype.card Z * H) (pos : 0 < H) :
    ∃ p : Z × Fin B, p ∉ s.image f ∧ ∀ x ∈ owners t, load owners s f x p.1 < H := by
  let A := fun x => saturated owners s f x H
  let bad := (owners t).biUnion A
  have bad_size : bad.card * H ≤ d * m := by
    calc
      _ ≤ (∑ x ∈ owners t, (A x).card) * H := Nat.mul_le_mul_right _ card_biUnion_le
      _ = ∑ x ∈ owners t, (A x).card * H := sum_mul ..
      _ ≤ ∑ _x ∈ owners t, m := sum_le_sum fun x _ => saturated_bound owners s f x (mass x)
      _ = (owners t).card * m := by simp
      _ ≤ _ := Nat.mul_le_mul_right _ few
  have bad_size' : 4 * bad.card ≤ Fintype.card Z := by
    apply Nat.le_of_mul_le_mul_right _ pos
    rw [mul_assoc]
    exact (Nat.mul_le_mul_left 4 bad_size).trans (by rwa [← mul_assoc])
  have small : s.card < Fintype.card T := by
    have h := card_le_univ (insert t s)
    rwa [card_insert_of_notMem ht] at h
  let blocked := s.image f ∪ bad ×ˢ (univ : Finset (Fin B))
  have hblocked : blocked.card < (univ : Finset (Z × Fin B)).card := by
    have h : blocked.card ≤ s.card + bad.card * B := by
      refine (card_union_le ..).trans (Nat.add_le_add card_image_le ?_)
      simp
    simp only [card_univ, Fintype.card_prod, Fintype.card_fin]
    have h' := Nat.mul_le_mul_right B bad_size'
    rw [mul_assoc] at h'
    omega
  obtain ⟨p, _, hp⟩ := exists_mem_notMem_of_card_lt_card hblocked
  refine ⟨p, fun h => hp (mem_union_left _ h), ?_⟩
  intro x hx
  by_contra! h
  exact hp (mem_union_right _ (mem_product.mpr
    ⟨mem_biUnion.mpr ⟨x,hx,mem_filter.mpr ⟨mem_univ _,h⟩⟩,mem_univ _⟩))

end Sudoku.Frontier.SimplexOffsetBalance
