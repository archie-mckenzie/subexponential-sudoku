import Sudoku.Offset.OffsetBorderChild
import Sudoku.Offset.OffsetBorderJob
import Sudoku.Offset.OffsetJobStepEnum

/-! Address and retrieve recursive children directly from a job input.
The interpolation node and both term ranks are unary. The branch label
is a single bit. -/
namespace Sudoku.Frontier.Offset.Runner.View
open scoped Classical
set_option maxHeartbeats 1300000
variable {ι : Type} {s v : ι → ℕ} {x : ι → Bits}
  {a : ∀ i, Job (s i + 1) (v i + 1)} (h : View a x)

include h

theorem arity : Fast (fee a) x (fun i => unary (Fintype.card (a i).Id)) :=
  Border.child_card (X := fun i => (a i).leftTerm) (Y := fun i => (a i).rightTerm)
    (n := fun i => v i + 1) h.axes h.termCounts.1 h.termCounts.2

theorem split (c : ∀ i, (a i).Id)
    (hc : Fast (fee a) x (fun i => pos (a i).children (c i))) :
    Fast (fee a) x (fun i => unary (c i).1.val) ∧
    Fast (fee a) x (fun i => pos (a i).leftOrder (c i).2.1) ∧
    Fast (fee a) x (fun i => pos (a i).rightOrder (c i).2.2.1) ∧
    Fast (fee a) x (fun i => [(c i).2.2.2]) :=
  Border.child_decode (X := fun i => (a i).leftTerm) (Y := fun i => (a i).rightTerm)
    (n := fun i => v i + 1) (fun i => (a i).leftOrder) (fun i => (a i).rightOrder)
    c h.termCounts.1 h.termCounts.2 hc

theorem encode {j : ∀ i, Fin (v i + 1)}
    {p : ∀ i, (a i).leftTerm} {q : ∀ i, (a i).rightTerm} {b : ι → Bool}
    (hj : Fast (fee a) x (fun i => unary (j i).val))
    (hp : Fast (fee a) x (fun i => pos (a i).leftOrder (p i)))
    (hq : Fast (fee a) x (fun i => pos (a i).rightOrder (q i)))
    (hb : Fast (fee a) x (fun i => [b i])) :
    Fast (fee a) x (fun i => pos (a i).children (j i,p i,q i,b i)) :=
  Border.child_encode (X := fun i => (a i).leftTerm) (Y := fun i => (a i).rightTerm)
    (n := fun i => v i + 1) (fun i => (a i).leftOrder) (fun i => (a i).rightOrder)
    (j := j) (p := p) (q := q) (b := b) h.termCounts.1 h.termCounts.2 hj hp hq hb

end Sudoku.Frontier.Offset.Runner.View
