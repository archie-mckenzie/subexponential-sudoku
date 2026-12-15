import Sudoku.Offset.OffsetWing
import Sudoku.Offset.OffsetViewLocal
import Sudoku.Offset.OffsetViewCutBase
import Sudoku.Offset.OffsetJobStepChild

/-! Access the two child matrices from their decoded address, using the
same ordered directions and matched colours as the determinant identity. -/
namespace Sudoku.Frontier.Offset.Runner.View
open scoped Classical
noncomputable section

variable {ι : Type} {s v : ι → ℕ} {x : ι → Bits}
    {a : ∀ i, Job (s i+1) (v i+1)} (h : View a x)
    (c : ∀ i, (a i).Id)
    (hk : Fast (fee a) x (fun i => unary (c i).1.val))
    (hb : Fast (fee a) x (fun i => [(c i).2.2.2]))

include hk hb
set_option maxHeartbeats 1800000
attribute [local irreducible] Size.T

theorem leftWing
    (ht : Fast (fee a) x (fun i =>
      List.ofFn (Rank.selected (c i).2.1.1.val ∘ (a i).dirs)))
    (hr : Fast (fee a) x (fun i =>
      List.ofFn ((c i).2.1.2.1.1 ∘ Border.aux (a i).ea (a i).dirs (c i).2.1.1.val)))
    (hs : Fast (fee a) x (fun i =>
      List.ofFn ((c i).2.1.2.1.2 ∘ Border.aux (a i).ea (a i).dirs (c i).2.1.1.val))) :
    Leaf.MatrixData (h.ring.jet h.precision) (fun i => ((a i).child (c i)).p.eo)
      (fun i => ((a i).child (c i)).ei) (fun i => ((a i).child (c i)).ea)
      (fun i => ((a i).child (c i)).route.site) (fun i => ((a i).child (c i)).L) :=
  Wing.wingWith_data (h.localL (k := fun i => (c i).1) hk)
    (h.factorsL (k := fun i => (c i).1) hk) h.data.dim
    (fun i => (a i).color (c i).1) (fun i => (c i).2.1.1.val)
    (fun i => (c i).2.1.2) (fun i => (c i).2.2.2)
    (h.rowBitmap (node := fun i => (c i).1) hk) ht hr hs hb

theorem rightWing
    (ht : Fast (fee a) x (fun i =>
      List.ofFn (Rank.selected (c i).2.2.1.1.val ∘ (a i).dirs)))
    (hr : Fast (fee a) x (fun i =>
      List.ofFn ((c i).2.2.1.2.1.1 ∘ Border.aux (a i).ed (a i).dirs (c i).2.2.1.1.val)))
    (hs : Fast (fee a) x (fun i =>
      List.ofFn ((c i).2.2.1.2.1.2 ∘ Border.aux (a i).ed (a i).dirs (c i).2.2.1.1.val))) :
    Leaf.MatrixData (h.ring.jet h.precision) (fun i => ((a i).child (c i)).p.eo)
      (fun i => ((a i).child (c i)).ei) (fun i => ((a i).child (c i)).ed)
      (fun i => ((a i).child (c i)).route.site) (fun i => ((a i).child (c i)).R) :=
  Wing.wingWith_data (h.localR (k := fun i => (c i).1) hk)
    (h.factorsR (k := fun i => (c i).1) hk) h.data.dim
    (fun i => (a i).color (c i).1) (fun i => (c i).2.2.1.1.val)
    (fun i => (c i).2.2.1.2) (fun i => (c i).2.2.2)
    (h.rowBitmap (node := fun i => (c i).1) hk) ht hr hs hb

end
end Sudoku.Frontier.Offset.Runner.View
