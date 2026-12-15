import Sudoku.Offset.OffsetJobStepPoint
import Sudoku.Offset.OffsetJobStepEnum
import Sudoku.Offset.OffsetBorderWeight
import Sudoku.Offset.OffsetBorderSplit

/-! Building a typed subproblem by one ordered border split. Every old
and new auxiliary index is matched by rank inside its selected fiber. -/
namespace Sudoku.Frontier.Offset.Runner.Job
open SimplexCall SimplexRate SimplexSize SimplexBlockSplit
open scoped Classical
noncomputable section
variable {s v : ℕ} (a : Job (s+1) (v+1))

set_option maxHeartbeats 1400000

private theorem reindex_cost {X : Type} (u w : Fintype X) (f : X → ℕ) {n : ℕ}
    (h : 1 + (∑ j ∈ @Finset.univ X u, f j) ≤ n) :
    1 + (∑ j ∈ @Finset.univ X w, f j) ≤ n := by
  rw [Subsingleton.elim w u]
  exact h

theorem split_cost : 1 + ∑ c : a.Id, a.splitCost c ≤ a.work :=
  reindex_cost _ _ a.splitCost
    (Border.generic_charge (C:=64) (k:=a.p.k) (N:=a.p.n) (s:=s) (v:=v)
      a.A a.D a.p.bits a.freq a.lev.toLarge.kpos a.lev.hpos a.lev.he a.lev.hl a.lev.hv)

theorem split_le (c : a.Id) : a.splitCost c ≤ 2^SimplexSearch.queryBits a.p.b := by
  have h : a.splitCost c ≤ ∑ z : a.Id, a.splitCost z :=
    Finset.single_le_sum (f := a.splitCost) (fun _ _ => Nat.zero_le _) (Finset.mem_univ c)
  exact h.trans ((Nat.le_add_left ..).trans (a.split_cost.trans a.affordable))

abbrev localL (i : Fin (v+1)) :=
  localM a.route (a.specialized i) a.p.k i (a.leftAt i)
abbrev localR (i : Fin (v+1)) :=
  localM a.route (a.specialized i) a.p.k i (a.rightAt i)

abbrev wingL (i : Fin (v+1)) (l : a.leftTerm) (b : Bool) :=
  wingWith (a.color i) (a.localL i) (a.factorsL i).U (a.factorsL i).V
    l.1.val l.2 (a.matchL l.1.val l.2) b
abbrev wingR (i : Fin (v+1)) (q : a.rightTerm) (b : Bool) :=
  wingWith (a.color i) (a.localR i) (a.factorsR i).U (a.factorsR i).V
    q.1.val q.2 (a.matchR q.1.val q.2) b

theorem wing_fitL (i : Fin (v+1)) (l : a.leftTerm) (b : Bool) :
    Fits (a.route.cut i b) ((a.specialized i).drop i) a.p.k (a.wingL i l b) :=
  (a.fitL i).wing_fits_with i (a.factorsL i).U (a.factorsL i).V l.1.val l.2
    (a.matchL l.1.val l.2) b (a.factorsL i).read

theorem wing_fitR (i : Fin (v+1)) (q : a.rightTerm) (b : Bool) :
    Fits (a.route.cut i b) ((a.specialized i).drop i) a.p.k (a.wingR i q b) :=
  (a.fitR i).wing_fits_with i (a.factorsR i).U (a.factorsR i).V q.1.val q.2
    (a.matchR q.1.val q.2) b (a.factorsR i).read

def child (c : a.Id) : Job s v where
  p := a.p
  hs := a.H :: a.hs
  hlen := by rw [List.length_cons,Nat.add_right_comm,Nat.add_assoc]; exact a.hlen
  hpos := by
    intro x h
    rcases List.mem_cons.mp h with rfl|hx
    · exact a.lev.order_pos
    · exact a.hpos x hx
  hmax := by
    intro x h
    rcases List.mem_cons.mp h with rfl|hx
    · exact a.width_bound
    · exact a.hmax x hx
  height := Nat.le_of_succ_le a.height
  axes := Nat.succ.inj a.axes
  I := Fiber (a.color c.1) c.2.2.2
  A := Fiber c.2.1.2.1.1 c.2.2.2
  D := Fiber c.2.2.1.2.1.1 c.2.2.2
  ei := Border.fiber a.ei (a.color c.1) c.2.2.2
  ea := Border.fiber (Border.aux a.ea a.dirs c.2.1.1.val) c.2.1.2.1.1 c.2.2.2
  ed := Border.fiber (Border.aux a.ed a.dirs c.2.2.1.1.val) c.2.2.1.2.1.1 c.2.2.2
  route := a.route.cut c.1 c.2.2.2
  d := (a.specialized c.1).drop c.1
  group := group_short a.d.g a.group c.1
  t := a.lifted
  L := a.wingL c.1 c.2.1 c.2.2.2
  R := a.wingR c.1 c.2.2.1 c.2.2.2
  wa := a.lev.child_width a.wa c.2.1.1.val c.2.1.2 c.2.2.2
  wd := a.lev.child_width a.wd c.2.2.1.1.val c.2.2.1.2 c.2.2.2
  fl := a.wing_fitL c.1 c.2.1 c.2.2.2
  fr := a.wing_fitR c.1 c.2.2.1 c.2.2.2
  affordable := a.split_le c

theorem child_work : 1 + ∑ c : a.Id, (a.child c).work ≤ a.work := a.split_cost

end
end Sudoku.Frontier.Offset.Runner.Job
