import Sudoku.Offset.OffsetBorderGeneric

/-! Parent and child weights over any list of directions satisfying the
two numerical bounds for a split. -/
namespace Sudoku.Frontier.Offset.Border
open SimplexColorPair SimplexBlockSplit SimplexCall SimplexSize SimplexRate Finset
open scoped Classical
noncomputable section

variable (A B : Type) [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
variable {D : Type} [Fintype D] [DecidableEq D]
variable {C k N s v : ℕ} (b₀ : ℕ)

theorem child_card_le (d : D → ℕ)
    (hw : 1 + (∑ j : Child A B d (order C k N s) v,
      charge C k N b₀ s (Fiber j.2.1.2.1.1 j.2.2.2) (Fiber j.2.2.1.2.1.1 j.2.2.2)) ≤
      charge C k N b₀ (s+1) A B) :
    Fintype.card (Child A B d (order C k N s) v) ≤ charge C k N b₀ (s+1) A B :=
  (generic_card A B b₀ d C k N s v).trans hw

theorem term_card_le (d : D → ℕ) (hp : 0 < order C k N s)
    (hw : 1 + (∑ j : Child A B d (order C k N s) v,
      charge C k N b₀ s (Fiber j.2.1.2.1.1 j.2.2.2) (Fiber j.2.2.1.2.1.1 j.2.2.2)) ≤
      charge C k N b₀ (s+1) A B) :
    Fintype.card (Term A d (order C k N s)) ≤ charge C k N b₀ (s+1) A B ∧
    Fintype.card (Term B d (order C k N s)) ≤ charge C k N b₀ (s+1) A B :=
  generic_terms A B d _ v _ hp (child_card_le (v := v) (C := C) (k := k) (N := N) (s := s) A B b₀ d hw)

end
end Sudoku.Frontier.Offset.Border
