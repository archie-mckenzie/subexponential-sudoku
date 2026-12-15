import Sudoku.Offset.OffsetKernelGauge
import Sudoku.Offset.OffsetKernelProducts
import Sudoku.Offset.OffsetKernelPull

/-! Uniform entries of the packet, including the version with one bit
removed. All intermediates are bounded by the explicit domain and the
common scalar representation. -/
namespace Sudoku.Frontier.Offset.Kernel
open SimplexTaperPacket SimplexCall
noncomputable section
set_option maxHeartbeats 1000000

variable {ι : Type} {B : ι → ℕ} {x : ι → Bits}
  {P F K : ι → Type} [∀ i, CommRing (K i)]
  {u n h S J R : ι → ℕ}
  {r : Scalar B x K} {p : Port P} {f : Port F}

theorem products (s : Shape B x u h S J R) : Products s r where
  first := fun ha hv => s.base ha hv
  middle := fun hg hp => s.gauge hg hp

theorem short (s : Shape B x (fun i => n i + 1) h S J R)
    {j : ∀ i, Fin (n i+1)} (hj : Idx B x j) : Short s r j where
  first := fun ha hv => s.baseRest hj ha hv
  middle := fun hg hp => s.gaugeRest hj hg hp

theorem Inputs.mat {d : Datum K P F u h} (m : Inputs r p f d) (s : Shape B x u h S J R)
    {z : ∀ i, P i × Slots u h S J i} {q : ∀ i, F i × Slots u h S J i}
    (hz : Fast B x (fun i => pair (p i (z i).1) (slot (z i).2)))
    (hq : Fast B x (fun i => pair (f i (q i).1) (slot (q i).2))) :
    r.Has (fun i => (d i).mat (S i) (J i) (R i) (z i) (q i)) :=
  Products.mat m (products s) hz hq

end
end Sudoku.Frontier.Offset.Kernel
