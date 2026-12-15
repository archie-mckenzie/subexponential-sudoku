import Sudoku.Offset.OffsetTreeJobLaws
import Sudoku.Offset.OffsetTreeJobExec
import Sudoku.Offset.OffsetJobSize

/-! Compile all levels at once. A single execution consists of storing the
initial view and then running the depth-first evaluator. The count bound
comes from the border recurrence summed over the actual typed children. -/
namespace Sudoku.Frontier.Offset.Runner
noncomputable section
open scoped Classical
set_option maxHeartbeats 1200000

private theorem leaf_positive {v : ℕ} (a : Job 0 v) : 1 ≤ a.work :=
  (Nat.one_le_pow _ _ (by decide : 0 < 2)).trans (SimplexBorderRun.base_le ..)

private theorem children_total {s v : ℕ} (a : Job (s+1) (v+1)) :
    1 + (∑ j, (a.child (a.children j)).work) ≤ a.work := by
  have e := Equiv.sum_comp a.children (fun c => (a.child c).work)
  exact (Nat.add_le_add_left e.le _).trans a.child_work

def evaluator : Tree.Descent Job where
  budget a := Size.T a.p.b
  work a := a.work
  arg a := a.arg
  val a := a.out
  arity a := Fintype.card a.Id
  next a j := a.child (a.children j)
  axes a := (Nat.le_add_left _ _).trans_eq a.axes.symm
  positive := leaf_positive
  bound := children_total
  same _ _ := rfl

theorem Laws.localRules (l : Laws) : evaluator.Local where
  work a := (Job.sizes a).work
  size a := (Job.sizes a).rep.reindex (fun i => ⟨i,(a i).value⟩)
  remaining a := (View.load a).remaining
  leaf := l.leaf
  arity := l.arity
  child := l.child
  finish := l.finish

theorem Laws.onArguments (l : Laws) {ι : Type} {s v : ι → ℕ} (a : Jobs s v) :
    Fast (fee a) (fun i => (a i).arg) (fun i => (a i).out) :=
  l.localRules.fast a
end
end Sudoku.Frontier.Offset.Runner
