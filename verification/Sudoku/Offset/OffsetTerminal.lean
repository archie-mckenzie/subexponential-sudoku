import Sudoku.Offset.OffsetJobView
import Sudoku.Offset.OffsetLeaf

/-! The terminal case uses a bounded loop over just the active assignments.
The two determinant algorithms run on materialized arrays of those rows. -/
namespace Sudoku.Frontier.Offset.Runner
open SimplexCall SimplexSize

theorem Job.live_bound {v : ℕ} (a : Job 0 v) :
    (live a.p.W a.route.active).card ≤ Size.T a.p.b := by
  have t := a.p.sched.leaf a.route.active (by rw [a.route.active_card]; exact (congrArg (fun n => (2:ℕ)^n) a.axes).le)
  refine le_trans ?_ (t.trans (Size.base_le a.p.b))
  exact Nat.le_mul_of_pos_right _ (by positivity)

theorem View.terminal {ι : Type} {x : ι → Bits} {v : ι → ℕ}
    {a : Jobs (fun _ => 0) v} (h : View a x) :
    Fast (fee a) x (fun i => (a i).out) := by
  have b : Small (fee a) (fun i => (live (a i).p.W (a i).route.active).card) :=
    (Small.base _).mono (fun i => (a i).live_bound)
  have val := Leaf.solve h.data h.left h.right (fun i => (a i).route.mem) b
  exact val.congr fun i => congrFun (congrFun h.rep i) (a i).value

end Sudoku.Frontier.Offset.Runner
