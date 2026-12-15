import Sudoku.Offset.SimplexOffsetBalance
import Mathlib

/-! Fill all unused slots, preserving the chosen real-slot assignment and
the exact owner quotas. Each padding slot has one designated owner. -/

namespace Sudoku.Frontier.SimplexOffsetExtend
open Finset
open scoped Classical

variable {T X Z P : Type} [Fintype T] [Fintype X] [Fintype Z] [Fintype P]
    [DecidableEq Z] [DecidableEq X] {B H m r : ℕ}

def augment (owners : T → Finset X) (a : P → X) : T ⊕ P → Finset X :=
  Sum.elim owners fun p => {a p}

theorem fill (f : T ↪ Z × Fin B)
    (size : Fintype.card T + Fintype.card P = Fintype.card Z * B) :
    ∃ e : T ⊕ P ≃ Z × Fin B, ∀ t, e (.inl t) = f t := by
  classical
  have hs : Fintype.card P = Fintype.card {s // s ∉ Set.range f} := by
    rw [Fintype.card_subtype_compl, ← Fintype.card_congr (Equiv.ofInjective f f.injective),
      Fintype.card_prod, Fintype.card_fin]
    omega
  let u := Fintype.equivOfCardEq hs
  exact ⟨(Equiv.sumCongr (Equiv.ofInjective f f.injective) u).trans
    (Equiv.Set.sumCompl _), fun t => rfl⟩

omit [Fintype T] [Fintype Z] in
theorem dummy_bin (e : T ⊕ P ≃ Z × Fin B) (z : Z) :
    (univ.filter fun p => (e (.inr p)).1 = z).card ≤ B := by
  refine le_trans (b := (univ : Finset (Fin B)).card) ?_ (by simp)
  apply card_le_card_of_injOn (fun p => (e (.inr p)).2)
  · exact fun _ _ => mem_univ _
  intro p hp p' hp' he
  exact Sum.inr.inj (e.injective (Prod.ext ((mem_filter.mp hp).2.trans
    (mem_filter.mp hp').2.symm) he))

omit [Fintype X] [Fintype Z] in
theorem augmented_count (e : T ⊕ P ≃ Z × Fin B) (owners : T → Finset X)
    (a : P → X) (x : X) (z : Z) :
    (univ.filter fun i => x ∈ augment owners a i ∧ (e i).1 = z).card =
    (univ.filter fun t => x ∈ owners t ∧ (e (.inl t)).1 = z).card +
    (univ.filter fun p => a p = x ∧ (e (.inr p)).1 = z).card := by
  rw [card_filter, Fintype.sum_sum_type, card_filter, card_filter]
  simp only [augment,Sum.elim_inl, Sum.elim_inr, mem_singleton,eq_comm (a := x)]
  rfl

omit [Fintype X] in
theorem padded (owners : T → Finset X) (f : T ↪ Z × Fin B)
    (size : Fintype.card T + Fintype.card P = Fintype.card Z * B)
    (h : ∀ x z, (univ.filter fun t => x ∈ owners t ∧ (f t).1 = z).card ≤ H)
    (q : X → ℕ)
    (assign : ∀ bin : P → Z, (∀ z, (univ.filter fun t => bin t = z).card ≤ B) →
      ∃ a : P → X, (∀ x, (univ.filter fun t => a t = x).card = q x) ∧
      ∀ x z, (univ.filter fun t => a t = x ∧ bin t = z).card ≤ r) :
    ∃ (a : P → X) (e : T ⊕ P ≃ Z × Fin B),
      (∀ x, (univ.filter fun p => a p = x).card = q x) ∧
      ∀ x z, (univ.filter fun i => x ∈ augment owners a i ∧ (e i).1 = z).card ≤ H+r := by
  obtain ⟨e, he⟩ := fill f size
  obtain ⟨a,ha,hb⟩ := assign (fun p => (e (.inr p)).1) (dummy_bin e)
  refine ⟨a,e,ha,fun x z => ?_⟩
  rw [augmented_count]
  simp only [he]
  exact Nat.add_le_add (h x z) (hb x z)

end Sudoku.Frontier.SimplexOffsetExtend
