import Sudoku.Offset.OffsetJob
import Sudoku.Offset.OffsetLeafBase
import Sudoku.Offset.OffsetKernelInput
import Sudoku.Offset.OffsetSizeBudget

/-! Input representation of a recursive call. It includes tables of local
choices, never a table indexed by their global Cartesian product. -/
namespace Sudoku.Frontier.Offset.Runner
open SimplexCall
noncomputable section

variable {ι : Type} {s v : ι → ℕ}
abbrev Jobs (s v : ι → ℕ) := ∀ i, Job (s i) (v i)
abbrev fee (a : Jobs s v) := fun i => Size.T (a i).p.b
abbrev pos {X : Type} [Fintype X] (e : Enum X) (x : X) := unary (Leaf.rank e x)
abbrev Rows (a : Jobs s v) := Σ i, (a i).I
abbrev ReadsAt (a : Jobs s v) := Σ i, Pick (a i).p.W × (a i).I
abbrev packets (a : Jobs s v) := fun i => pos (a i).p.ep
abbrev tags (a : Jobs s v) := fun i => pos (a i).p.ef

structure View (a : Jobs s v) (x : ι → Bits) where
  ring : Scalar (fee a) x (fun i => (a i).K)
  rep : ring.rep = fun i => (a i).rep
  side : Fast (fee a) x (fun i => unary (a i).p.b)
  modIndex : Fast (fee a) x (fun i => unary (a i).p.j)
  remaining : Fast (fee a) x (fun i => unary (s i))
  axes : Fast (fee a) x (fun i => unary (v i))
  len : Fast (fee a) x (fun i => unary (a i).hs.length)
  levels : Fast (fee a) x (fun i => vec (a i).hs.length (fun j => unary ((a i).hs.get j)))
  countP : Fast (fee a) x (fun i => unary (Fintype.card (a i).p.P))
  countF : Fast (fee a) x (fun i => unary (Fintype.card (a i).p.F))
  kernel : Kernel.Inputs ring (packets a) (tags a) (fun i => (a i).d)
  data : Leaf.Data ring (fun i => (a i).p.ex) (fun i => (a i).p.eo) (fun i => (a i).ei)
    (fun i => (a i).route.active) (fun i => (a i).route.site) (fun i => (a i).t)
  left : Leaf.MatrixData ring (fun i => (a i).p.eo) (fun i => (a i).ei) (fun i => (a i).ea)
    (fun i => (a i).route.site) (fun i => (a i).L)
  right : Leaf.MatrixData ring (fun i => (a i).p.eo) (fun i => (a i).ei) (fun i => (a i).ed)
    (fun i => (a i).route.site) (fun i => (a i).R)
  words : Fast (fun j : Σ i, (a i).p.W.X => fee a j.1)
    (fun j => pair (x j.1) (pos (a j.1).p.ex j.2))
    (fun j => Kernel.word ((a j.1).route.word j.2))
  column : Fast (fun j : Rows a => fee a j.1)
    (fun j => pair (x j.1) (pos (a j.1).ei j.2))
    (fun j => let z := (a j.1).route.col j.2
              pair (tags a j.1 z.1) (Kernel.slot z.2))
  request : Fast (fun j : ReadsAt a => fee a j.1)
    (fun j => pair (x j.1) (pair (pos (a j.1).ei j.2.2)
      (pos ((a j.1).p.eo ((a j.1).route.site j.2.2))
        (j.2.1 ((a j.1).route.site j.2.2)))))
    (fun j => let z := (a j.1).route.addr j.2.1 j.2.2
              pair (packets a j.1 z.1) (Kernel.slot z.2))
end
end Sudoku.Frontier.Offset.Runner
