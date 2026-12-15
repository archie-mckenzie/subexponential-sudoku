import Sudoku.Offset.OffsetKernelPacket
import Sudoku.Offset.OffsetKernelShort

/-! Omit one bit while preserving all tag data. -/
namespace Sudoku.Frontier.Offset.Kernel
open SimplexTaperPacket SimplexCall
noncomputable section
variable {ι : Type} {B : ι → ℕ} {x : ι → Bits}
  {P F K : ι → Type} [∀ i, CommRing (K i)]
  {n h S J R : ι → ℕ}
  {r : Scalar B x K} {p : Port P} {f : Port F}

theorem Inputs.rest {d : Datum K P F (fun i => n i+1) h}
    (m : Inputs r p f d) (s : Shape B x (fun i => n i+1) h S J R)
    {j : ∀ i, Fin (n i+1)} (hj : Idx B x j)
    {a : ∀ i, P i × Slots (fun i => n i+1) h S J i}
    {b : ∀ i, F i × Slots (fun i => n i+1) h S J i}
    (ha : Fast B x (fun i => pair (p i (a i).1) (slot (a i).2)))
    (hb : Fast B x (fun i => pair (f i (b i).1) (slot (b i).2))) :
    r.Has (fun i => (d i).rest (S i) (J i) (R i) (j i) (a i) (b i)) :=
  Short.rest (short s hj) m ha hb

end
end Sudoku.Frontier.Offset.Kernel
