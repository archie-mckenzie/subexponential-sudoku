import Sudoku.Offset.OffsetBorder

/-! Changing the induced finite-type instances on term spaces keeps the
enumeration ranks and the unary counts invariant. -/
namespace Sudoku.Frontier.Offset.Border
open scoped Classical
noncomputable section

private theorem card_eq {Z : Type} (u v : Fintype Z) :
    @Fintype.card Z u = @Fintype.card Z v := by
  rw [Subsingleton.elim u v]

variable {ι : Type} {B : ι → ℕ} {x : ι → Bits}
  {A D : ι → Type} [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]
  [∀ i, Fintype (D i)] [∀ i, DecidableEq (D i)]
  (ea : ∀ i, Rank.Enum (A i)) (ed : ∀ i, Rank.Enum (D i))
  (d : ∀ i, D i → ℕ) (H : ι → ℕ)
  (ft : ∀ i, Fintype (Term (A i) (d i) (H i)))
  (ha : Fast B x (fun i => unary (Fintype.card (A i))))
  (hn : Fast B x (fun i => unary (Fintype.card (D i))))
  (hh : Fast B x (fun i => unary (H i)))
  (hd : Fast (fun j : Σ i, Fin (Fintype.card (D i)) => B j.1)
    (fun j => Offset.pair (x j.1) (unary j.2.val))
    (fun j => unary (d j.1 (ed j.1 j.2))))
  (hs : Small B (fun i => @Fintype.card (Term (A i) (d i) (H i)) (ft i)))

include ea ed ha hn hh hd hs in
theorem countAs : Fast B x (fun i => unary (@Fintype.card (Term (A i) (d i) (H i)) (ft i))) := by
  exact (count ea ed d H ha hn hh hd (hs.mono fun i => (card_eq _ (ft i)).le)).congr fun i => congrArg unary (card_eq _ (ft i))

include ha hn hh hd hs in
theorem accessAs (q : ∀ i, Term (A i) (d i) (H i))
    (hq : Fast B x (fun i => unary ((order (ea i) (ed i) (d i) (H i)).symm (q i)).val)) :
    Fast B x (fun i => bitmap (ed i) (q i).1.val) ∧
    Fast B x (fun i => List.ofFn ((q i).2.1.1 ∘ aux (ea i) (ed i) (q i).1.val)) ∧
    Fast B x (fun i => List.ofFn ((q i).2.1.2 ∘ aux (ea i) (ed i) (q i).1.val)) := by
  exact access ea ed d H ha hn hh hd (hs.mono fun i => (card_eq _ (ft i)).le) q hq

end
end Sudoku.Frontier.Offset.Border
