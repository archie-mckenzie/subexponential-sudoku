import Sudoku.Offset.OffsetTreeJobRun
import Sudoku.Offset.OffsetStore

/-! Evaluate a job using its materialized representation. -/
namespace Sudoku.Frontier.Offset.Runner
noncomputable section
open scoped Classical

theorem Laws.evaluate (l : Laws) {ι : Type} {s v : ι → ℕ} {a : Jobs s v} {x : ι → Bits}
    (h : View a x) : Fast (fee a) x (fun i => (a i).out) :=
  h.store.trans (l.onArguments a)

end
end Sudoku.Frontier.Offset.Runner
