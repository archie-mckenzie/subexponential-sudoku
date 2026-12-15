import Sudoku.Offset.OffsetLayoutRealStep

/-! Uniform greedy placement for dense arithmetic target and bin indices.
The only incidence input is a rectangular bit table. The result includes
the actual unary positions, ready for later layout passes. -/
namespace Sudoku.Frontier.Offset.Layout
open Finset _root_.Sudoku.Frontier.Offset.Layout.Real

theorem real {ι : Type} {B : ι → ℕ} {x : ι → Bits} {t w z d h r m : ι → ℕ}
    (own : ∀ i, Fin (t i) → Finset (Fin (w i)))
    (few : ∀ i a, (own i a).card ≤ r i)
    (mass : ∀ i y, (univ.filter fun a => y ∈ own i a).card ≤ m i)
    (room : ∀ i, 2 * t i ≤ z i * d i)
    (cap : ∀ i, 4 * r i * m i ≤ z i * h i)
    (pos : ∀ i, 0 < h i)
    (slots : ∀ i, 0 < z i * d i)
    (ht : Fast B x (fun i => unary (t i)))
    (hw : Fast B x (fun i => unary (w i)))
    (hz : Fast B x (fun i => unary (z i)))
    (hd : Fast B x (fun i => unary (d i)))
    (hh : Fast B x (fun i => unary (h i)))
    (ho : Fast B x (fun i => vec (t i) (fun a => vec (w i) (fun y => [decide (y ∈ own i a)])))) :
    ∃ f : ∀ i, Fin (t i) ↪ Fin (z i) × Fin (d i),
      (∀ i y k, (univ.filter fun a => y ∈ own i a ∧ (f i a).1 = k).card ≤ h i) ∧
      Fast B x (fun i => vec (t i) (fun a => pair (unary (f i a).1.val) (unary (f i a).2.val))) := by
  have full (n : ℕ) : cells n n = (List.finRange n).reverse := by
    unfold cells
    rw [List.take_of_length_le (by simp)]
  have spec (i : ι) := SimplexOffsetScan.correct (H := h i) (own i)
    (seed (slots i)) (positions (z i) (d i)) positions_mem (few i) (mass i)
    (by simpa only [Fintype.card_fin] using room i)
    (by simpa only [Fintype.card_fin] using cap i) (pos i)
    (cells (t i) (t i)) (by simp [full,List.nodup_finRange]) (by simp [full])
  exact ⟨fun i => ⟨stage (own i) (h i) (slots i) (t i), (spec i).1⟩,
    fun i => (spec i).2.1, generate (own := own) slots ht hw hz hd hh ho⟩

end Sudoku.Frontier.Offset.Layout
