import Sudoku.Offset.OffsetFinishRead
import Sudoku.Offset.OffsetFinishSum
import Sudoku.Offset.OffsetJobStep
import Sudoku.Offset.OffsetViewPull
import Sudoku.Offset.OffsetBorderJobChild
import Sudoku.Offset.OffsetBorderJobSign

/-! Reconstitute parent values using the actual vector of child results.
Only the requested two entries are read in a summand. The polynomial and
the quantified assignments enter the correctness statement only. -/
namespace Sudoku.Frontier.Offset.Runner.View
open SimplexJets
noncomputable section
open scoped Classical
attribute [local irreducible] Size.T
variable {ι : Type} {s v : ι → ℕ} {x : ι → Bits} {a : Next s v}

set_option maxHeartbeats 1500000 in
theorem summand (h : View a x)
    (hv : Fast (fee a) x (fun i => (a i).answers))
    (j : ∀ i, Fin (v i+1)) (l : ∀ i, (a i).leftTerm) (q : ∀ i, (a i).rightTerm)
    (hj : Fast (fee a) x (fun i => unary (j i).val))
    (hl : Fast (fee a) x (fun i => pos (a i).leftOrder (l i)))
    (hq : Fast (fee a) x (fun i => pos (a i).rightOrder (q i))) :
    (h.ring.jet h.precision).Has (fun i =>
      (a i).leftSign (j i) (l i) * (a i).rightSign (j i) (q i) *
      (show (a i).Jet from ((a i).child (j i,l i,q i,false)).value) * (show (a i).Jet from ((a i).child (j i,l i,q i,true)).value)) := by
  let r := h.ring.jet h.precision
  have read (b : Bool) : r.Has (fun i => ((a i).child (j i,l i,q i,b)).value) :=
    h.readAnswer h.precision hv (fun i => (j i,l i,q i,b)) (h.encode (j := j) (p := l) (q := q) (b := fun _ => b)
      hj hl hq (Fast.const hj.1 [b]))
  have signL := h.leftSign h.precision l hl j
  have signR := h.rightSign h.precision q hq j
  exact r.mul (r.mul (r.mul signL signR) (read false)) (read true)

set_option maxHeartbeats 1800000 in
theorem sample (h : View a x)
    (hv : Fast (fee a) x (fun i => (a i).answers))
    (j : ∀ i, Fin (v i+1)) (hj : Fast (fee a) x (fun i => unary (j i).val)) :
    Fast (fee a) x (fun i => (a i).p.code ((a i).H :: (a i).hs)
      (jet (a i).H (Hermite.point (a i).K (j i)) (a i).poly)) := by
  let L := fun i => (a i).leftOrder
  let Q := fun i => (a i).rightOrder
  let Z := fun i (l : (a i).leftTerm) (q : (a i).rightTerm) =>
    (a i).leftSign (j i) l * (a i).rightSign (j i) q *
      (show (a i).Jet from ((a i).child (j i,l,q,false)).value) * (show (a i).Jet from ((a i).child (j i,l,q,true)).value)
  have ctx := doubleCtx L Q h.termCounts.1 h.termCounts.2
  let π : Both (fun i => (a i).leftTerm) (fun i => (a i).rightTerm) → ι := Sigma.fst
  have hz := (h.pull π ctx.fst.fst).summand (ctx.fst.fst.trans (hv.reindex π))
    (fun k => j k.1) (fun k => k.2.1) (fun k => k.2.2)
    (ctx.fst.fst.trans (hj.reindex π)) ctx.fst.snd ctx.snd
  have t := doubleSum (h.ring.jet h.precision) L Q h.termCounts.1 h.termCounts.2 Z hz
  apply t.congr
  intro i
  rw [(a i).point_eq]
  exact h.rep_jet i _

set_option maxHeartbeats 700000 in
theorem finish (h : View a x) (hv : Fast (fee a) x (fun i => (a i).answers)) :
    Fast (fee a) x (fun i => (a i).out) := by
  apply h.interpolate h.precision
  let π : (Σ i, Fin (v i+1)) → ι := Sigma.fst
  have ctx := Scalar.extendFin h.axes
  exact (h.pull π ctx.fst).sample (ctx.fst.trans (hv.reindex π)) (fun i => i.2) ctx.snd

end
end Sudoku.Frontier.Offset.Runner.View
