import Sudoku.Offset.SimplexOffsetScan

/-! The deterministic list scan, run on any duplicate-free enumeration of
all slots, implements the real injection used in the board layout. -/
namespace Sudoku.Frontier.SimplexOffsetBalance
open Finset
open scoped Classical

variable {T X Z : Type*} [Fintype T] [Fintype Z] [DecidableEq X] [DecidableEq Z]
  {B H d m : ℕ} (owners : T → Finset X)

theorem balance (few : ∀ t, (owners t).card ≤ d)
    (mass : ∀ x, (univ.filter fun t => x ∈ owners t).card ≤ m)
    (room : 2 * Fintype.card T ≤ Fintype.card Z * B)
    (cap : 4 * d * m ≤ Fintype.card Z * H) (pos : 0 < H) :
    ∃ f : T ↪ Z × Fin B, ∀ x z,
      (univ.filter fun t => x ∈ owners t ∧ (f t).1 = z).card ≤ H := by
  classical
  cases isEmpty_or_nonempty T with
  | inl h => exact ⟨Function.Embedding.ofIsEmpty, by simp⟩
  | inr h =>
    have hslot : Nonempty (Z × Fin B) := Fintype.card_pos_iff.mp (by
      rw [Fintype.card_prod, Fintype.card_fin]
      exact lt_of_lt_of_le (Nat.mul_pos (by decide) Fintype.card_pos) room)
    let seed := Classical.choice hslot
    have r := SimplexOffsetScan.correct owners seed univ.toList (by simp) few mass room cap pos
      univ.toList (Finset.nodup_toList _) (by simp)
    exact ⟨⟨_,r.1⟩,r.2.1⟩

end Sudoku.Frontier.SimplexOffsetBalance
