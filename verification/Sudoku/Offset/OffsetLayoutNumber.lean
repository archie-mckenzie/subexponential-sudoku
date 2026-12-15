import Sudoku.Offset.OffsetWordEquiv

/-! For Boolean words select the binary arithmetic order. This is the only
specialization used to label bands in the solver. -/
namespace Sudoku.Frontier.Offset.Layout
open scoped Classical
noncomputable section

def numbering (X : Type) [Fintype X] : X ≃ Fin (Fintype.card X) :=
  if e : X = (Fin (Fintype.card X).log2 → Bool) then
    ((Equiv.cast e).trans (Kernel.wordEquiv _).symm).trans
      (finCongr (by
        have h := Fintype.card_congr (Equiv.cast e)
        simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at h
        exact h.symm))
  else Fintype.equivFin X

private theorem by_size (u n : ℕ) (e : (Fin u → Bool) = (Fin n → Bool))
    (a : Fin u → Bool) : ((Kernel.wordEquiv n).symm (Equiv.cast e a)).val =
      ((Kernel.wordEquiv u).symm a).val := by
  have h := Fintype.card_congr (Equiv.cast e)
  simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at h
  have hn : u = n := Nat.pow_right_injective (by decide : 1 < 2) h
  subst n
  rfl

theorem word_number (u : ℕ) (a : Fin u → Bool) :
    (numbering _ a).val = ((Kernel.wordEquiv u).symm a).val := by
  have hu : (Fintype.card (Fin u → Bool)).log2 = u := by
    simp [Nat.log2_eq_log_two]
  have he : (Fin u → Bool) = (Fin (Fintype.card (Fin u → Bool)).log2 → Bool) := by rw [hu]
  rw [numbering, dite_eq_left he]
  exact by_size _ _ he a

end
end Sudoku.Frontier.Offset.Layout
