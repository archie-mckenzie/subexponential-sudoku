import Sudoku.Offset.OffsetJob
import Sudoku.Offset.OffsetBorderDefs
import Sudoku.Offset.SimplexSizeTower
import Sudoku.Offset.SimplexSizeWidth

/-! Typed child addresses for the recursive contraction. -/
namespace Sudoku.Frontier.Offset.Runner.Job
open SimplexCall SimplexRate SimplexSize SimplexBlockSplit
open scoped Classical
noncomputable section
variable {s v : ℕ} (a : Job (s+1) (v+1))

theorem lev : Level 64 a.p.k a.p.n s (v+1) a.p.P a.p.F :=
  ⟨a.p.sched.toLarge,a.height,a.axes,a.p.sched.total,a.p.sched.pos,a.p.sched.pack⟩

abbrev H := order 64 a.p.k a.p.n s
abbrev Jet := SimplexJets.Jet a.K a.H
abbrev Dir := Directions a.p.P a.p.F (v+1) (h a.p.k) (S 64 a.p.k) (J a.p.k)
abbrev freq : a.Dir → ℕ := cost a.p.k
abbrev leftTerm := Border.Term a.A a.freq a.H
abbrev rightTerm := Border.Term a.D a.freq a.H
abbrev Id := Fin (v+1) × a.leftTerm × a.rightTerm × Bool

abbrev splitCost (c : a.Id) :=
  charge 64 a.p.k a.p.n a.p.bits s
    (Fiber c.2.1.2.1.1 c.2.2.2) (Fiber c.2.2.1.2.1.1 c.2.2.2)

theorem width_bound : a.H ≤ a.p.b^16 := by
  have lo : 16*u a.p.k ≤ a.p.b.log2 := (SimplexSize.log_bounds a.p.ready.1).1
  exact a.lev.toLarge.order_width lo (M_upper lo a.lev.toLarge.volume) s

end
end Sudoku.Frontier.Offset.Runner.Job
