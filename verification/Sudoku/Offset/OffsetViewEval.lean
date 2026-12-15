import Sudoku.Offset.OffsetJobView
import Sudoku.Offset.OffsetResidueModulus
import Sudoku.Offset.OffsetJobStepPoint
import Sudoku.Offset.OffsetHermite
import Sudoku.Offset.OffsetHermiteInputs

/-! Change of scalar representation at an interpolation node, including
the explicit modulus computation and the new precision vector. -/
namespace Sudoku.Frontier.Offset.Runner
open SimplexCall SimplexSize SimplexJets
noncomputable section
variable {ι : Type} {s v : ι → ℕ} {x : ι → Bits}
abbrev Next (s v : ι → ℕ) := Jobs (fun i => s i+1) (fun i => v i+1)
variable {a : Next s v} (h : View a x)

namespace View
include h

theorem modulus : Fast (fee a) x (fun i => unary (a i).p.modulus) :=
  (Size.factorial h.side (fun i => (a i).p.ready)
    (Size.small_cubic (fun i => (a i).p.b))).modulus h.modIndex

theorem extendLevels (hH : Fast (fee a) x (fun i => unary (a i).H)) :
    Fast (fee a) x (fun i =>
      vec ((a i).H :: (a i).hs).length (fun j => unary (((a i).H :: (a i).hs).get j))) := by
  apply (hH.pair h.levels).congr
  intro i
  simp [vec,List.finRange_succ,pair,List.flatMap_map]

theorem rep_jet (i : ι) (z : (a i).Jet) :
    h.ring.jetRep (fun j => (a j).H) i z =
      (a i).p.code ((a i).H :: (a i).hs) z := by
  rw [Scalar.jetRep,h.rep]
  rfl

theorem atKernel {j : ∀ i, Fin (v i + 1)}
    (hH : Fast (fee a) x (fun i => unary (a i).H))
    (hj : Fast (fee a) x (fun i => unary (j i).val)) :
    Kernel.Inputs (h.ring.jet hH) (packets a) (tags a)
      (fun i => (a i).specialized (j i)) :=
  h.kernel.dataAt (k := j) h.modulus hH (Size.kOf h.side) h.axes
    (Size.h h.side (fun i => (a i).p.ready)) hj

theorem interpolate (hH : Fast (fee a) x (fun i => unary (a i).H))
    (samples : Fast (fun j : Σ i, Fin (v i + 1) => fee a j.1)
      (fun j => pair (x j.1) (unary j.2.val))
      (fun j => (a j.1).p.code ((a j.1).H :: (a j.1).hs)
        (jet (a j.1).H (Hermite.point (a j.1).K j.2) (a j.1).poly))) :
    Fast (fee a) x (fun i => (a i).out) := by
  have r := Hermite.recover h.ring (u := fun i => u (a i).p.k) (j := fun i => (a i).p.j)
    (fun i => (a i).p.embed (a i).hs) h.modulus hH h.axes
    (fun i => (a i).lev.hv) (fun i => (a i).poly) (fun i => (a i).degree)
    (samples.congr (fun j => (h.rep_jet j.1 _).symm))
  exact r.congr fun i => by simp only [h.rep,(a i).origin,Job.out]

end View
end
end Sudoku.Frontier.Offset.Runner
