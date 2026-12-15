import Sudoku.Offset.OffsetJobSize
import Sudoku.Offset.OffsetStoreBase
import Sudoku.Offset.OffsetStoreArray

/-! The fixed collection of dimensions needed before constructing the
arithmetic operations for a node. All dimensions travel as unary words. -/
namespace Sudoku.Frontier.Offset.Runner
open Store Fintype
noncomputable section
attribute [local irreducible] Size.T Plan.code
set_option Elab.async false

def Job.header {s v : ℕ} (a : Job s v) : Bits :=
  pair (pair (pair (unary a.p.b) (unary a.p.j)) (pair (unary s) (unary v)))
    (pair (pair (unary a.hs.length) (vec a.hs.length (fun j => unary (a.hs.get j))))
      (pair (unary (card a.p.P)) (unary (card a.p.F))))

variable {ι : Type} {s v : ι → ℕ} {x : ι → Bits}

theorem View.save_header {a : Jobs s v} (h : View a x) :
    Fast (fee a) x (fun i => (a i).header) :=
  ((h.side.pair h.modIndex).pair (h.remaining.pair h.axes)).pair
    ((h.len.pair h.levels).pair (h.countP.pair h.countF))

theorem Job.small_header (a : Jobs s v) :
    Small (fee a) (fun i => (a i).header.length) := by
  have z := sizes a
  have ht := Small.vec (fun i j => unary ((a i).hs.get j)) z.length (smallUnary z.precision)
  exact (((smallUnary z.side).pair (smallUnary z.j)).pair ((smallUnary z.s).pair
    (smallUnary z.v))).pair (((smallUnary z.length).pair ht).pair
      ((smallUnary z.cardP).pair (smallUnary z.cardF)))

end
end Sudoku.Frontier.Offset.Runner
