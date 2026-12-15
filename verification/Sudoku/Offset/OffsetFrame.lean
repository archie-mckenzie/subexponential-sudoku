import Sudoku.Offset.OffsetFast
import Sudoku.Offset.OffsetPair

namespace Sudoku.Frontier.Offset.Fast
variable {ι : Type} {B : ι → ℕ} {x y z : ι → Bits}

theorem pair (h : Fast B x y) (g : Fast B x z) :
    Fast B x (fun i => Offset.pair (y i) (z i)) :=
  ((h.size.cat (const h.1 [false])).cat h).cat g

theorem fst (h : Fast B x (fun i => Offset.pair (y i) (z i))) :
    Fast B x y := (h.expr fstExpr).congr fun _ => fst_eval _ _

theorem snd (h : Fast B x (fun i => Offset.pair (y i) (z i))) :
    Fast B x z := (h.expr sndExpr).congr fun _ => snd_eval _ _

theorem eq (h : Fast B x y) (g : Fast B x z) :
    Fast B x (fun i => [decide (y i = z i)]) :=
  ((h.pair g).expr eqExpr).congr fun _ => eq_eval _ _
end Sudoku.Frontier.Offset.Fast
