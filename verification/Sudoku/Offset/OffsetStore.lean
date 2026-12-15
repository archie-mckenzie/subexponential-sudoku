import Sudoku.Offset.OffsetStoreLoad
import Sudoku.Offset.OffsetStoreRouted

/-! Rebuilding the complete argument solely from the job's local queries. -/
namespace Sudoku.Frontier.Offset.Runner
attribute [local irreducible] Size.T Plan.code
variable {ι : Type} {s v : ι → ℕ} {x : ι → Bits}

theorem View.store {a : Jobs s v} (h : View a x) : Fast (fee a) x (fun i => (a i).arg) :=
  (h.save_header.pair h.save_sites).pair ((h.save_routing.pair h.save_kernel).pair h.save_matrix)

end Sudoku.Frontier.Offset.Runner
