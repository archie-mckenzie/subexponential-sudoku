import Sudoku.Offset.SharedColumnJoin

/-! Distinct powers in a shared column expansion. In every commutative
ring, modes that repeat in a tile cancel before any precision estimate. -/

namespace Sudoku.Frontier.SharedColumnJoin
open Finset
variable {X A J G : Type} [Fintype X] [DecidableEq X] [CommRing A]
  [Fintype J] [DecidableEq J] [Fintype G] [DecidableEq G]

omit [DecidableEq J] in
theorem expand (f : X → X → J → A) :
    (Matrix.of fun x y => ∑ j, f x y j).det =
      ∑ p : X → J, (Matrix.of fun x y => f x y (p y)).det := by
  classical
  simp_rw [Matrix.det_apply',Matrix.of_apply]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro σ _
  rw [← mul_sum]
  have s := Finset.sum_prod_piFinset (univ : Finset J) (fun y j => f (σ y) y j)
  rw [Fintype.piFinset_univ] at s
  rw [s]

omit [Fintype X] [DecidableEq X] in
theorem weight_bound (s : Finset X) (p : X → ℕ) (hp : Set.InjOn p s) :
    s.card.choose 2 ≤ ∑ y ∈ s, p y := by
  classical
  have e : (∑ y ∈ s.image p, y) = ∑ y ∈ s, p y := sum_image hp
  rw [← e, ← card_image_of_injOn hp]
  generalize s.image p = t
  induction t using Finset.strongInductionOn
  rename_i t ih
  ·
    rcases t.eq_empty_or_nonempty with h | h
    · simp [h]
    let z := t.max' h
    have hz : z ∈ t := max'_mem _ _
    have le : t.card ≤ z + 1 := by
      rw [← card_range (z+1)]
      exact card_le_card (fun y hy => mem_range.mpr (Nat.lt_succ_of_le (le_max' t y hy)))
    have card : (t.erase z).card + 1 = t.card := by
      rw [card_erase_of_mem hz]
      exact Nat.sub_add_cancel (card_pos.mpr h)
    calc
      _ = (t.erase z).card.choose 2 + (t.erase z).card := by
        conv_lhs => rw [← card]
        rw [Nat.choose_succ_succ,Nat.choose_one_right,add_comm]
      _ ≤ (∑ y ∈ t.erase z, y) + z := Nat.add_le_add (ih _ (erase_ssubset hz)) (by omega)
      _ = _ := sum_erase_add _ _ hz

variable (tile : X → G)
def floorWeight := ∑ g : G, ((univ.filter (fun y => tile y = g)).card.choose 2)

omit [DecidableEq X] in
theorem floor_le (j : X → ℕ) (hi : Function.Injective (fun y => (tile y,j y))) :
    floorWeight tile ≤ ∑ y, j y := by
  unfold floorWeight
  conv_rhs => rw [← sum_fiberwise univ tile j]
  refine sum_le_sum (fun g _ => weight_bound _ j ?_)
  intro a ha b hb e
  exact hi (Prod.ext ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm) e)

/-- A column in tile g is expanded in common vectors v(x,g,j).
Repeated powers force identical columns after scalar factors come out. -/
theorem divisible (π : A) (h : ℕ) (v : X → G → Fin h → A) (c : X → Fin h → A) :
    π ^ floorWeight tile ∣
      (Matrix.of fun x y => ∑ j : Fin h, (π ^ j.val * c y j) * v x (tile y) j).det := by
  classical
  rw [expand (fun x y j => (π ^ j.val * c y j) * v x (tile y) j)]
  apply Finset.dvd_sum
  intro p _
  let M : Matrix X X A := Matrix.of fun x y => v x (tile y) (p y)
  change _ ∣ (Matrix.of fun i y => π ^ (p y).val * c y (p y) * M i y).det
  rw [Matrix.det_mul_row (fun y => π ^ (p y).val * c y (p y)) M]
  by_cases e : Function.Injective (fun y => (tile y,(p y).val))
  · rw [prod_mul_distrib,prod_pow_eq_pow_sum]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (pow_dvd_pow π (floor_le tile (fun y => (p y).val) e)) _) _
  · unfold Function.Injective at e
    push Not at e
    obtain ⟨a,b,eq,hne⟩ := e
    have he := Prod.mk.inj eq
    have hz : M.det = 0 := Matrix.det_zero_of_column_eq hne (by
      intro i
      simp [M,he.1,Fin.ext he.2])
    rw [hz,mul_zero]
    exact dvd_zero _

end Sudoku.Frontier.SharedColumnJoin
