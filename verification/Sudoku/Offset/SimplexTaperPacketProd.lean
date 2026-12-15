import Sudoku.Offset.SimplexTaperPacket

/-! Isolating one bit of a packet product over a possibly noncommutative ring. -/
namespace Sudoku.Frontier.SimplexTaperPacket

variable {u : ℕ} {A : Type} [Monoid A]

theorem prodBits_head (f : Fin (u+1) → A) :
    prodBits f = f 0 * prodBits (f ∘ Fin.succ) := by
  simp only [prodBits, List.ofFn_succ, List.prod_cons]
  rfl

theorem commute_prodBits (a : A) (f : Fin u → A) (hf : ∀ i, Commute a (f i)) :
    Commute a (prodBits f) := by
  induction u with
  | zero => simp [prodBits]
  | succ u ih =>
    rw [prodBits_head]
    exact (hf 0).mul_right (ih _ (fun i => hf i.succ))

theorem prodBits_left (i : Fin (u+1)) (f : Fin (u+1) → A)
    (hf : ∀ i j, Commute (f i) (f j)) : prodBits f = f i * omitBit i f := by
  induction u with
  | zero =>
    rw [Fin.eq_zero i, prodBits_head]
    rfl
  | succ u ih =>
    cases i using Fin.cases with
    | zero =>
      rw [prodBits_head]
      rfl
    | succ i =>
      have e : (f ∘ i.succ.succAbove) ∘ Fin.succ = (f ∘ Fin.succ) ∘ i.succAbove := by
        funext j
        simp only [Function.comp_apply, Fin.succ_succAbove_succ]
      rw [omitBit, prodBits_head, ih i (f ∘ Fin.succ) (fun a b => hf a.succ b.succ),
          prodBits_head (f ∘ i.succ.succAbove), e, Function.comp_apply,
          Function.comp_apply, Fin.succ_succAbove_zero, ← mul_assoc, (hf 0 i.succ).eq,
          mul_assoc]
      rfl

theorem prodBits_right (i : Fin (u+1)) (f : Fin (u+1) → A)
    (hf : ∀ i j, Commute (f i) (f j)) : prodBits f = omitBit i f * f i := by
  rw [prodBits_left i f hf]
  exact (commute_prodBits (f i) (f ∘ i.succAbove) (fun j => hf i _)).eq

end Sudoku.Frontier.SimplexTaperPacket
