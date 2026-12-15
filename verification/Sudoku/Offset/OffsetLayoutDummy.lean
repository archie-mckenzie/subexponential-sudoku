import Sudoku.Offset.OffsetLayoutDummySlots
import Sudoku.Offset.OffsetLayoutDummyRound

/-! Complete the layout by two bounded compactions. Each is computed uniformly
from numerical dimensions, the real-slot injection, and the owner quotas. -/
namespace Sudoku.Frontier.Offset.Layout
open Finset
open Dummy

variable {ι : Type} {B : ι → ℕ} {x : ι → Bits} {t z d w m r p : ι → ℕ}

theorem dummy (f : ∀ i, Fin (t i) ↪ Fin (z i) × Fin (d i))
    (q : ∀ i, Fin (w i) → ℕ)
    (ht : Fast B x (fun i => unary (t i)))
    (hz : Fast B x (fun i => unary (z i)))
    (hd : Fast B x (fun i => unary (d i)))
    (hw : Fast B x (fun i => unary (w i)))
    (hm : Fast B x (fun i => unary (m i)))
    (hr : Fast B x (fun i => unary (r i)))
    (_hp : Fast B x (fun i => unary (p i)))
    (hf : Fast B x (fun i => vec (t i) (fun j => pair (unary (f i j).1.val) (unary (f i j).2.val))))
    (hq : Fast B x (fun i => vec (w i) (fun j => unary (q i j))))
    (size : ∀ i, t i + p i = z i * d i)
    (positive : ∀ i, 0 < w i)
    (count : ∀ i, ∑ y, q i y = p i)
    (bounds : ∀ i y, m i ≤ q i y ∧ q i y ≤ m i+r i) :
    ∃ e : ∀ i, (Fin (t i) ⊕ Fin (p i)) ≃ Fin (z i) × Fin (d i),
    ∃ a : ∀ i, Fin (p i) → Fin (w i),
      (∀ i j, e i (.inl j) = f i j) ∧
      (∀ i y, (univ.filter fun j => a i j = y).card = q i y) ∧
      (∀ i y k, (univ.filter fun j => a i j = y ∧ (e i (.inr j)).1 = k).card ≤
        d i / w i + 1 + r i) ∧
      Fast B x (fun i => vec (p i) (fun j =>
        pair (unary (e i (.inr j)).1.val) (unary (e i (.inr j)).2.val))) ∧
      Fast B x (fun i => vec (p i) (fun j => unary (a i j).val)) := by
  refine ⟨fun i => fill (f i) (size i),fun i => owner (q i) (count i) (bounds i),
    fun _ _ => rfl,fun i y => owner_count _ _ _ y,?_,
    fast_slots f ht hz hd hf size,fast_owners q hw hm hr hq count bounds⟩
  intro i y k
  apply round_cap (q i) (count i) (bounds i) (positive i) _ y
  · exact fun _ hj => (mem_filter.mp hj).2.1
  · exact fun a ha b hb => fill_bound (f i) (size i) a b
      ((mem_filter.mp ha).2.2.trans (mem_filter.mp hb).2.2.symm)

end Sudoku.Frontier.Offset.Layout
