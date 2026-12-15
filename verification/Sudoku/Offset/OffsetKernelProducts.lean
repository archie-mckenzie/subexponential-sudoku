import Sudoku.Offset.OffsetKernelVectors
import Sudoku.Offset.OffsetKernelMatrixOps
import Sudoku.Offset.OffsetKernelEdge
import Sudoku.Offset.OffsetKernelSlack

/-! All five slot-space products used by a query. The two variable-length
products have a common implementation with and without the omitted bit. -/
namespace Sudoku.Frontier.Offset.Kernel
open SimplexTaperPacket SimplexCall
noncomputable section
set_option maxHeartbeats 1000000
variable {ι : Type} {B : ι → ℕ} {x : ι → Bits}
  {K : ι → Type} [∀ i, CommRing (K i)]
  {u h S J R : ι → ℕ} {r : Scalar B x K}

theorem Shape.eval (s : Shape B x u h S J R)
    {M : ∀ i, Matrix (Slots u h S J i) (Slots u h S J i) (K i)}
    {z w : ∀ i, Slots u h S J i}
    (hm : Mat r s.dom M) (hz : Fast B x (fun i => slot (z i)))
    (hw : Fast B x (fun i => slot (w i))) :
    r.Has (fun i => M i (z i) (w i)) :=
  Mat.get (r := r) (d := s.dom) (M := M) (z := z) (w := w)
    hm (s.encode (a := z) hz) (s.encode (a := w) hw)

structure Products (s : Shape B x u h S J R) (r : Scalar B x K) : Prop where
  first : ∀ {a v : ∀ i, Fin (u i) → K i}, Values r a → Values r v →
    Mat r s.dom (fun i => base (h i) (S i) (J i) (a i) (v i))
  middle : ∀ {g : ∀ i, Fin (u i) → Fin (h i)} {p : ∀ i, Fin (u i) → K i},
    Groups B x g → Values r p → Mat r s.dom (fun i => gauge (S i) (J i) (g i) (p i))

structure Short {n : ι → ℕ} (s : Shape B x (fun i => n i+1) h S J R)
    (r : Scalar B x K) (j : ∀ i, Fin (n i+1)) : Prop where
  first : ∀ {a v : ∀ i, Fin (n i+1) → K i}, Values r a → Values r v →
    Mat r s.dom (fun i => baseRest (h i) (S i) (J i) (j i) (a i) (v i))
  middle : ∀ {g : ∀ i, Fin (n i+1) → Fin (h i)} {p : ∀ i, Fin (n i+1) → K i},
    Groups B x g → Values r p →
      Mat r s.dom (fun i => gaugeRest (S i) (J i) (j i) (g i) (p i))

variable {P F : ι → Type} {p : Port P} {f : Port F}
  {z : ∀ i, P i × Slots u h S J i} {q : ∀ i, F i × Slots u h S J i}

theorem Products.mat {d : Datum K P F u h} (m : Inputs r p f d) {s : Shape B x u h S J R}
    (g : Products s r)
    (hz : Fast B x (fun i => pair (p i (z i).1) (slot (z i).2)))
    (hq : Fast B x (fun i => pair (f i (q i).1) (slot (q i).2))) :
    r.Has (fun i => (d i).mat (S i) (J i) (R i) (z i) (q i)) := by
  have a := g.first m.a (m.readV hz.fst)
  have b := g.middle m.g (taper s m.a)
  have c := s.shift (m.readW hz.fst)
  have e := g.middle m.g (negative s.hu (taper s m.a))
  have v := Mat.mul (Mat.mul (Mat.mul a b) c) e
  exact r.mul (m.readU hz.fst hq.fst) (Mat.get v (s.encode hz.snd) (s.encode hq.snd))

namespace Short
variable {n : ι → ℕ} {d : Datum K P F (fun i => n i+1) h}
    {s : Shape B x (fun i => n i+1) h S J R}
    {j : ∀ i, Fin (n i+1)} (g : Short s r j) (m : Inputs r p f d)


include g m
theorem front {z : ∀ i, P i} (hz : Fast B x (fun i => p i (z i))) :
    Mat r s.dom (fun i => (d i).front (S i) (J i) (R i) (j i) (z i)) :=
  Mat.mul (g.first m.a (m.readV hz)) (g.middle m.g (taper s m.a))

theorem tail : Mat r s.dom (fun i => (d i).tail (S i) (J i) (R i) (j i)) :=
  g.middle m.g (negative s.hu (taper s m.a))

omit g in
theorem edge {z : ∀ i, P i} (hj : Idx B x j) (hz : Fast B x (fun i => p i (z i))) :
    Mat r s.dom (fun i => (d i).edge (S i) (J i) (j i) (z i)) :=
  s.edge (m.readW hz) hj (m.g.get (j := j) hj)

end Short
end
end Sudoku.Frontier.Offset.Kernel
