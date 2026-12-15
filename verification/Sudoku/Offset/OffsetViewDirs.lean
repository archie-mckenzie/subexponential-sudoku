import Sudoku.Offset.OffsetViewShape
import Sudoku.Offset.OffsetKernelIndexDirs

/-! Derive packet, tag and direction indexing from the data of a job.
The enumeration order coincides with the order of the border terms. -/
namespace Sudoku.Frontier.Offset.Runner.View
open SimplexSize SimplexCall
noncomputable section
set_option maxHeartbeats 180000
attribute [local irreducible] Size.T
variable {ι : Type} {s v : ι → ℕ} {a : Jobs s v} {x : ι → Bits} (h : View a x)

def dp : Kernel.Domain (fee a) x (fun i => (a i).p.P) :=
  Kernel.Domain.rank (fun i => (a i).p.ep) h.countP

def df : Kernel.Domain (fee a) x (fun i => (a i).p.F) :=
  Kernel.Domain.rank (fun i => (a i).p.ef) h.countF

private abbrev Dirs (a : Jobs s v) := fun i =>
  Directions (a i).p.P (a i).p.F (v i) (SimplexSize.h (a i).p.k) (S 64 (a i).p.k) (J (a i).p.k)

def dirs : Kernel.Domain (fee a) x (fun i =>
    Directions (a i).p.P (a i).p.F (v i) (SimplexSize.h (a i).p.k) (S 64 (a i).p.k) (J (a i).p.k)) := by
  let e := Kernel.directions h.dp h.df h.axes h.shape.hh h.shape.hS h.shape.hJ
    h.smallWords h.shape.sm (smallBox a)
  have label (i : ι) (z : Dirs a i) :
      e.rep i z = Kernel.direction (packets a i) (tags a i) z :=
    Kernel.directions_rep h.dp h.df h.axes h.shape.hh h.shape.hS h.shape.hJ
      h.smallWords h.shape.sm (smallBox a) i z
  exact {
    rep i := Kernel.direction (packets a i) (tags a i)
    inj := fun i z w hzw => e.inj i ((label i z).trans (hzw.trans (label i w).symm))
    enum i := Kernel.ed (a i).p.ep (a i).p.ef (v i) _ _ _
    card := e.card
    atIdx := e.atIdx.congr fun j => label j.1 (e.enum j.1 j.2)
  }

theorem dirCost {z : ∀ i, Fin (Fintype.card (Dirs a i))}
    (hz : Fast (fee a) x (fun i => unary (z i).val)) :
    Fast (fee a) x (fun i => unary (cost (a i).p.k (h.dirs.enum i (z i)))) :=
  Kernel.edCost (fun i => (a i).p.ep) (fun i => (a i).p.ef) h.countP h.countF h.axes
    h.shape.hh h.shape.hS h.shape.hJ h.smallWords h.shape.sm (smallBox a) h.shape.hR (z := z) hz

end
end Sudoku.Frontier.Offset.Runner.View
