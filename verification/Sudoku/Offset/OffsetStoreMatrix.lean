import Sudoku.Offset.OffsetStoreMatrixRead
import Sudoku.Offset.OffsetStoreMatrixWrite
import Sudoku.Offset.OffsetJobSize

/-! Both bordered matrices can be stored at one call without forming
the Cartesian product of assignments to all sites. -/
namespace Sudoku.Frontier.Offset.Runner
noncomputable section

def Job.matrix {s v : ℕ} (a : Job s v) : Bits :=
  pair (Panel.table a.rep a.p.eo a.ei a.ea a.route.site a.L)
    (Panel.table a.rep a.p.eo a.ei a.ed a.route.site a.R)

variable {ι : Type} {s v : ι → ℕ} {x : ι → Bits} {a : Jobs s v}

theorem View.save_matrix (h : View a x) : Fast (fee a) x (fun i => (a i).matrix) := by
  have l := Panel.save h.data h.left
  have r := Panel.save h.data h.right
  rw [h.rep] at l r
  exact l.pair r

theorem Job.small_matrix (a : Jobs s v) : Small (fee a) (fun i => (a i).matrix.length) := by
  have h := Job.sizes a
  have l := Panel.small (fun i => (a i).p.eo) (fun i => (a i).ei) (fun i => (a i).ea)
    (fun i => (a i).route.site) (fun i => (a i).L) (fun i => (a i).rep)
    h.cardI h.cardA h.options h.rep
  have r := Panel.small (fun i => (a i).p.eo) (fun i => (a i).ei) (fun i => (a i).ed)
    (fun i => (a i).route.site) (fun i => (a i).R) (fun i => (a i).rep)
    h.cardI h.cardD h.options h.rep
  exact l.pair r

theorem Job.read_matrix (f : Fast (fee a) x (fun i => (a i).matrix))
    (r : Scalar (fee a) x (fun i => (a i).K)) (hr : r.rep = fun i => (a i).rep) :
    Leaf.MatrixData r (fun i => (a i).p.eo) (fun i => (a i).ei) (fun i => (a i).ea)
      (fun i => (a i).route.site) (fun i => (a i).L) ∧
    Leaf.MatrixData r (fun i => (a i).p.eo) (fun i => (a i).ei) (fun i => (a i).ed)
      (fun i => (a i).route.site) (fun i => (a i).R) := by
  have h := Job.sizes a
  constructor
  · refine Panel.read _ _ _ _ _ r ?_ h.cardI h.options (fun i => (a i).fl.toReads)
    rw [hr]
    exact f.fst
  · refine Panel.read _ _ _ _ _ r ?_ h.cardI h.options (fun i => (a i).fr.toReads)
    rw [hr]
    exact f.snd

end
end Sudoku.Frontier.Offset.Runner
