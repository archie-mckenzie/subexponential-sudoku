import Sudoku.Offset.OffsetTerminal
import Sudoku.Offset.OffsetDescend
import Sudoku.Offset.OffsetFinish
import Sudoku.Offset.OffsetTreeJob

/-! A single finite program for the typed determinant traversal. -/
namespace Sudoku.Frontier.Offset.Runner
noncomputable section
open scoped Classical

set_option maxHeartbeats 1000000 in
theorem laws : Laws where
  leaf a := (View.load a).terminal
  arity a := (View.load a).arity
  child := by
    intro ι s v a
    let U := Σ i, Fin (Fintype.card (a i).Id)
    let f : U → ι := Sigma.fst
    let c := fun j : U => (a j.1).children j.2
    let h := View.load a
    have ctx := Scalar.extendFin h.arity
    have key := ctx.snd.congr (z := fun j : U => unary ((a j.1).children.symm (c j)).val)
      (fun j => by simp [c])
    exact ((h.pull f ctx.fst).descend c key).store
  finish := by
    intro ι s v a
    let h := View.load a
    have ctx := Fast.refl (h.side.1.pair (smallAnswers a h.arity.small))
    exact (h.pull id ctx.fst).finish ctx.snd

theorem evaluate {ι : Type} {s v : ι → ℕ} {a : Jobs s v} {x : ι → Bits}
    (h : View a x) : Fast (fee a) x (fun i => (a i).out) := laws.evaluate h

end
end Sudoku.Frontier.Offset.Runner
