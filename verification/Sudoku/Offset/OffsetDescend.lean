import Sudoku.Offset.OffsetViewCut
import Sudoku.Offset.OffsetViewEval
import Sudoku.Offset.OffsetViewWings

/-! From one call and one computed address, build every table of the
selected child. No complete site assignment is enumerated in this step. -/
namespace Sudoku.Frontier.Offset.Runner.View
noncomputable section
open scoped Classical
variable {ι : Type} {s v : ι → ℕ} {a : Next s v} {x : ι → Bits}

private theorem dec {B n : ι → ℕ} (h : Fast B x (fun i => unary (n i + 1))) :
    Fast B x (fun i => unary (n i)) :=
  (h.sub (Fast.const h.1 (unary 1))).congr (fun i => by simp)

set_option maxHeartbeats 1000000 in
def descend (h : View a x) (c : ∀ i, (a i).Id)
    (hc : Fast (fee a) x (fun i => pos (a i).children (c i))) :
    View (s := s) (v := v) (fun i => (a i).child (c i)) x := by
  have hj := (h.split c hc).1
  have hb := (h.split c hc).2.2.2
  let j := fun i => (c i).1
  let b := fun i => (c i).2.2.2
  have hv : Fast (fee a) x (fun i => unary (v i)) := dec h.axes
  have kd := h.atKernel (j := j) h.precision hj
  exact {
    ring := h.ring.jet h.precision
    rep := funext fun i => funext fun z => h.rep_jet i z
    side := h.side
    modIndex := h.modIndex
    remaining := dec h.remaining
    axes := hv
    len := h.len.add (Fast.const h.side.1 (unary 1))
    levels := h.extendLevels h.precision
    countP := h.countP
    countF := h.countF
    kernel := kd.drop (k := j) hv hj
    data := h.cutData (node := j) (color := b) hj hb h.precision
    left := h.wingsL c hc
    right := h.wingsR c hc
    words := h.cutWords (node := j) (color := b) hj hb
    column := h.cutColumn (node := j) (color := b) hj hb
    request := h.cutRequest (node := j) (color := b) hj hb }

end
end Sudoku.Frontier.Offset.Runner.View
