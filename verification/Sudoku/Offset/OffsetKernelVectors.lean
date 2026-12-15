import Sudoku.Offset.OffsetKernelInput

/-! Per-coordinate streamed arithmetic on the two gauge coefficients and
the delayed correction weight. -/
namespace Sudoku.Frontier.Offset.Kernel
open SimplexTaperPacket SimplexCall
noncomputable section
variable {ι : Type} {B : ι → ℕ} {x : ι → Bits}
  {P F K : ι → Type} [∀ i, CommRing (K i)]
  {u h S J R : ι → ℕ}
  {r : Scalar B x K} {a : ∀ i, Fin (u i) → K i}

theorem negative (hu : Num B x u) (ha : Values r a) :
    Values r (fun i => -(a i)) := by
  let π := fun j : Σ i, Fin (u i) => j.1
  let q := r.pull π (ctx hu)
  have val : q.Has (fun j => a j.1 j.2) :=
    ((ctx hu).trans (ha.reindex π)).get (n := u ∘ π) (j := fun j => j.2) (ctxIdx hu)
  apply Fast.vec _ hu
  apply (q.sub (a := fun _ => 0) q.zero val).congr
  intro j
  simp only [Pi.neg_apply,zero_sub]
  rfl

theorem taper (s : Shape B x u h S J R) (ha : Values r a) :
    Values r (fun i j => a i j - a i j ^ R i) := by
  let π := fun j : Σ i, Fin (u i) => j.1
  let q := r.pull π (ctx s.hu)
  have val : q.Has (fun j => a j.1 j.2) :=
    ((ctx s.hu).trans (ha.reindex π)).get (n := u ∘ π) (j := fun j => j.2) (ctxIdx s.hu)
  exact Fast.vec _ s.hu (q.sub val (q.pow val ((ctx s.hu).trans (s.hR.reindex π))))

namespace Inputs
variable {p : Port P} {f : Port F} {n : ι → ℕ}
  {d : Datum K P F (fun i => n i + 1) h}
  (m : Inputs r p f d) (s : Shape B x (fun i => n i + 1) h S J R)
  {j : ∀ i, Fin (n i+1)} (hj : Idx B x j)
include m s hj

theorem coefficient : r.Has (fun i => (d i).taper (R i) (j i)) :=
  (taper s m.a).get (j := j) hj

theorem delayed {z : ∀ i, P i} (hz : Fast B x (fun i => p i (z i))) :
    r.Has (fun i => (d i).delayed (R i) (j i) (z i)) := by
  have a : r.Has (fun i => (d i).a (j i)) := m.a.get (j := j) hj
  have v : r.Has (fun i => (d i).v (z i) (j i)) := (m.readV hz).get (j := j) hj
  have g := m.g.get (j := j) hj
  have w : r.Has (fun i => (d i).w (z i) ((d i).g (j i))) :=
    (m.readW hz).get (j := fun i => (d i).g (j i)) g
  exact r.add (r.mul (r.pow a s.hR) v) (r.mul (m.coefficient s hj) (r.sub v w))

end Inputs
end
end Sudoku.Frontier.Offset.Kernel
