import Sudoku.Offset.OffsetBorderBridge
import Sudoku.Offset.OffsetBorderJobBounds

/-! Read either direction selection together with its two auxiliary color
words from the encoded job and the consecutive term rank. -/
namespace Sudoku.Frontier.Offset.Runner.View
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
attribute [local irreducible] Size.T Border.order Border.aux

variable {ι : Type} {s v : ι → ℕ} {x : ι → Bits}
  {a : ∀ i, Job (s i + 1) (v i + 1)} (h : View a x)

private theorem castPos {X : Type} [Fintype X] {n : ℕ} (e : Fin n ≃ X) (q : X) :
    pos (Job.asEnum e) q = unary (e.symm q).val := rfl

include h

theorem termCounts :
    Fast (fee a) x (fun i => unary (Fintype.card (a i).leftTerm)) ∧
    Fast (fee a) x (fun i => unary (Fintype.card (a i).rightTerm)) :=
  ⟨Border.countAs (B := fee a) (x := x) (A := fun i => (a i).A) (D := fun i => (a i).Dir)
    (fun i => (a i).ea) (fun i => (a i).dirs) (fun i => (a i).freq) (fun i => (a i).H)
    (fun i => (inferInstance : Fintype (a i).leftTerm))
    h.left.border h.dirs.card h.precision h.dirWeights (term_small a).1,
   Border.countAs (B := fee a) (x := x) (A := fun i => (a i).D) (D := fun i => (a i).Dir)
    (fun i => (a i).ed) (fun i => (a i).dirs) (fun i => (a i).freq) (fun i => (a i).H)
    (fun i => (inferInstance : Fintype (a i).rightTerm))
    h.right.border h.dirs.card h.precision h.dirWeights (term_small a).2⟩

theorem leftColors (l : ∀ i, (a i).leftTerm)
    (hl : Fast (fee a) x (fun i => pos (a i).leftOrder (l i))) :
    Fast (fee a) x (fun i => Border.bitmap (a i).dirs (l i).1.val) ∧
    Fast (fee a) x (fun i => List.ofFn ((l i).2.1.1 ∘ Border.aux (a i).ea (a i).dirs (l i).1.val)) ∧
    Fast (fee a) x (fun i => List.ofFn ((l i).2.1.2 ∘ Border.aux (a i).ea (a i).dirs (l i).1.val)) :=
  Border.accessAs (B := fee a) (x := x) (A := fun i => (a i).A) (D := fun i => (a i).Dir)
    (fun i => (a i).ea) (fun i => (a i).dirs) (fun i => (a i).freq) (fun i => (a i).H)
    (fun i => (inferInstance : Fintype (a i).leftTerm))
    h.left.border h.dirs.card h.precision h.dirWeights (term_small a).1 l
    (hl.congr fun i => castPos (Border.order (a i).ea (a i).dirs (a i).freq (a i).H) (l i))

theorem rightColors (q : ∀ i, (a i).rightTerm)
    (hq : Fast (fee a) x (fun i => pos (a i).rightOrder (q i))) :
    Fast (fee a) x (fun i => Border.bitmap (a i).dirs (q i).1.val) ∧
    Fast (fee a) x (fun i => List.ofFn ((q i).2.1.1 ∘ Border.aux (a i).ed (a i).dirs (q i).1.val)) ∧
    Fast (fee a) x (fun i => List.ofFn ((q i).2.1.2 ∘ Border.aux (a i).ed (a i).dirs (q i).1.val)) :=
  Border.accessAs (B := fee a) (x := x) (A := fun i => (a i).D) (D := fun i => (a i).Dir)
    (fun i => (a i).ed) (fun i => (a i).dirs) (fun i => (a i).freq) (fun i => (a i).H)
    (fun i => (inferInstance : Fintype (a i).rightTerm))
    h.right.border h.dirs.card h.precision h.dirWeights (term_small a).2 q
    (hq.congr fun i => castPos (Border.order (a i).ed (a i).dirs (a i).freq (a i).H) (q i))

end
end Sudoku.Frontier.Offset.Runner.View
