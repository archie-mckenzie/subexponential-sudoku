import Sudoku.Offset.OffsetWingJob
import Sudoku.Offset.OffsetBorderJobChild

/-! Retrieve both child determinants by their single shared address. -/
namespace Sudoku.Frontier.Offset.Runner.View
open scoped Classical
noncomputable section

variable {ι : Type} {s v : ι → ℕ} {x : ι → Bits}
    {a : ∀ i, Job (s i+1) (v i+1)} (h : View a x)
    (c : ∀ i, (a i).Id) (hc : Fast (fee a) x (fun i => pos (a i).children (c i)))

include hc
set_option maxHeartbeats 1200000

theorem wingsL :
    Leaf.MatrixData (h.ring.jet h.precision) (fun i => ((a i).child (c i)).p.eo)
      (fun i => ((a i).child (c i)).ei) (fun i => ((a i).child (c i)).ea)
      (fun i => ((a i).child (c i)).route.site) (fun i => ((a i).child (c i)).L) := by
  obtain ⟨hk,hl,_,hb⟩ := h.split c hc
  obtain ⟨ht,hr,hs⟩ := h.leftColors (fun i => (c i).2.1) hl
  exact h.leftWing c hk hb ht hr hs

theorem wingsR :
    Leaf.MatrixData (h.ring.jet h.precision) (fun i => ((a i).child (c i)).p.eo)
      (fun i => ((a i).child (c i)).ei) (fun i => ((a i).child (c i)).ed)
      (fun i => ((a i).child (c i)).route.site) (fun i => ((a i).child (c i)).R) := by
  obtain ⟨hk,_,hq,hb⟩ := h.split c hc
  obtain ⟨ht,hr,hs⟩ := h.rightColors (fun i => (c i).2.2.1) hq
  exact h.rightWing c hk hb ht hr hs

end
end Sudoku.Frontier.Offset.Runner.View
