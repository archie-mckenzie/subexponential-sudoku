import Sudoku.Offset.OffsetSeedPlan
import Sudoku.Offset.OffsetSeedInitial

/-! Use identical selected matrices and empty inherited borders at the
root. Their entries and all marker products are reduced before the join. -/
namespace Sudoku.Frontier.Offset.Seed
open OffsetModuli SimplexSize SimplexRateRoot SimplexResidueRoot
open SimplexSearch (large)
open SimplexCall (room)
noncomputable section

variable (g : OffsetCatalog.Compiled) (d : ∀ y : Site, LayoutAt y)
    (prep : ∀ y, (d y).Prepared (allowed y))

abbrev route (q : Test) := aligned (prep q.1) (g.z q.1) (ei q.1) (ef q.1)
abbrev datum (q : Test) := (dataZ (d q.1) (group (k q))).change (mapAt q.1 q.2.val)
abbrev chosen (q : Test) := selected (route g d prep q) (datum d q) (k q)
def empty : Leaf.Order Empty := (Fintype.equivFin _).symm

theorem fit (q : Test) :
    SimplexCall.Fits (route g d prep q) (datum d q) (k q) (chosen g d prep q) :=
  (start (prep q.1) (g.z q.1) (ei q.1) (ef q.1) (group (k q)) (k q) (mapAt q.1 q.2.val)).1

def job (q : Test) : Runner.Job (depth (k q)) (u (k q)) where
  p := plan g q
  hs := hs q
  hlen := Nat.add_comm 2 _
  hpos := by simp [hs,A,D]
  hmax := by
    change ∀ a ∈ hs q, a ≤ b q ^ 16
    simpa [hs] using limits q
  height := le_rfl
  axes := (Nat.sub_add_cancel (show depth (k q) ≤ u (k q) by
    have h : 2*depth (k q) ≤ u (k q) := (large (ok q)).depth_room
    omega)).symm
  I := rows q.1
  A := Empty
  D := Empty
  ei := ei q.1
  ea := empty
  ed := empty
  route := route g d prep q
  d := datum d q
  group := group_card (large (ok q)).kpos (Function.Embedding.refl _)
  t := reducedWeights (prep q.1) (g.z q.1) (mapAt q.1 q.2.val)
  L := chosen g d prep q
  R := chosen g d prep q
  wa := by simp [room]
  wd := by simp [room]
  fl := fit g d prep q
  fr := fit g d prep q
  affordable := cost (large (ok q)) (log_bounds (ok q).1).1

theorem value (q : Test) :
    (job g d prep q).value = response q.1 (d q.1) q.2.val :=
  (start (prep q.1) (g.z q.1) (ei q.1) (ef q.1) (group (k q)) (k q) (mapAt q.1 q.2.val)).2.symm

theorem out (q : Test) : (job g d prep q).out = encode (response q.1 (d q.1) q.2.val) :=
  (code g q (job g d prep q).value).trans (congrArg (fun v : R q => encode v) (value g d prep q))

end
end Sudoku.Frontier.Offset.Seed
