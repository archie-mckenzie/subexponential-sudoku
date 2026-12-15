import Sudoku.Offset.OffsetKernelMain
import Sudoku.Offset.OffsetKernelBoundary
import Sudoku.Offset.OffsetKernelIndexDirs

/-! Uniform fixed-code execution of the two rectangular corrections to
the active matrix. Every input may have a different polynomial ring,
precision, bit count, packet table and selected direction. -/
namespace Sudoku.Frontier.Offset.Kernel
open SimplexTaperPacket SimplexCall
noncomputable section
set_option maxHeartbeats 1000000
variable {ι κ : Type} {B : ι → ℕ} {x : ι → Bits}
  {P F K : ι → Type} [∀ i, CommRing (K i)]
  {n h S J R : ι → ℕ} {r : Scalar B x K} {p : Port P} {f : Port F}
  {d : Datum K P F (fun i => n i+1) h}

def Shape.reindex {u : ι → ℕ} (s : Shape B x u h S J R) (t : κ → ι) :
    Shape (B ∘ t) (x ∘ t) (u ∘ t) (h ∘ t) (S ∘ t) (J ∘ t) (R ∘ t) :=
  s.pull t (Fast.refl (s.hu.1.reindex t))

namespace Inputs
variable (m : Inputs r p f d) (s : Shape B x (fun i => n i+1) h S J R)
  {j : ∀ i, Fin (n i+1)} (hj : Idx B x j)
  {a : ∀ i, P i × Slots (fun i => n i+1) h S J i}
  {b : ∀ i, F i × Slots (fun i => n i+1) h S J i}
  {t : ∀ i, Dir P F (fun i => n i+1) h S J i}
  (ha : Fast B x (fun i => pair (p i (a i).1) (slot (a i).2)))
  (ht : Fast B x (fun i => direction (p i) (f i) (t i)))
  (hb : Fast B x (fun i => pair (f i (b i).1) (slot (b i).2)))

include m s hj ha ht in
theorem left [∀ i, DecidableEq (P i)] :
    r.Has (fun i => (d i).left (S i) (J i) (R i) (j i) (a i) (t i)) := by
  apply dirCases (fun i v => r.rep i ((d i).left (S i) (J i) (R i) (j i) (a i) v)) ht
  · intro κ π y hy
    have u := short (r := r.reindex π) (n := n ∘ π)
      (j := fun i => j (π i)) (s.reindex π) (hj.reindex π)
    exact u.topLeft (m.reindex π) (a := fun i => a (π i)) (t := y)
      (hj.reindex π) (ha.reindex π) hy
  · intro κ π y hy
    have u := short (r := r.reindex π) (n := n ∘ π)
      (j := fun i => j (π i)) (s.reindex π) (hj.reindex π)
    exact u.botLeft (m.reindex π) (a := fun i => a (π i)) (w := y)
      (hj.reindex π) (ha.reindex π) hy
  · intro κ π y hy
    have u := short (r := r.reindex π) (n := n ∘ π)
      (j := fun i => j (π i)) (s.reindex π) (hj.reindex π)
    exact u.late (m.reindex π) (a := fun i => a (π i)) (b := y)
      (hj.reindex π) (ha.reindex π) hy

include m s hj ht hb in
theorem right [∀ i, DecidableEq (F i)] :
    r.Has (fun i => (d i).right (S i) (J i) (R i) (j i) (t i) (b i)) := by
  apply dirCases (fun i v => r.rep i ((d i).right (S i) (J i) (R i) (j i) v (b i))) ht
  · intro κ π y hy
    have u := short (r := r.reindex π) (n := n ∘ π)
      (j := fun i => j (π i)) (s.reindex π) (hj.reindex π)
    exact u.topRight (m.reindex π) (b := fun i => b (π i)) (t := y)
      (hb.reindex π) hy
  · intro κ π y hy
    have u := short (r := r.reindex π) (n := n ∘ π)
      (j := fun i => j (π i)) (s.reindex π) (hj.reindex π)
    exact u.botRight (m.reindex π) (b := fun i => b (π i)) (w := y)
      (hj.reindex π) (hb.reindex π) hy
  · intro κ π y hy
    exact Short.lastRight (m.reindex π) (n := n ∘ π) (j := fun i => j (π i))
      (S := S ∘ π) (J := J ∘ π) (R := R ∘ π)
      (b := fun i => b (π i)) (v := y) (hb.reindex π) hy

end Inputs
end
end Sudoku.Frontier.Offset.Kernel
