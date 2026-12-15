import Sudoku.Offset.OffsetStoreBase
import Sudoku.Offset.OffsetJobSize
import Sudoku.Offset.OffsetJobView

/-! Serialization of the route of a determinant call. The selected request
in a row depends only on a single local choice. Its table therefore has
one vector of local options per row, even when the number of global
assignments is too large to enumerate. -/
namespace Sudoku.Frontier.Offset.Runner
open SimplexCall SimplexTaperPacket SimplexTaperShellPoly Fintype
noncomputable section
attribute [local irreducible] Size.T Plan.code
set_option maxHeartbeats 150000
set_option Elab.async false

namespace Job
section Columns
variable {s v : ℕ} (a : Job s v)

def wordAt (j : Fin (card a.p.W.X)) := Kernel.word (a.route.word (a.p.ex j))

def columnAt (j : Fin (card a.I)) : Bits :=
  let z := a.route.col (a.ei j)
  pair (pos a.p.ef z.1) (Kernel.slot z.2)

abbrev rowSite (j : Fin (card a.I)) := a.route.site (a.ei j)

abbrev choicesAt (j : Fin (card a.I)) := card (a.p.W.OptionAt (a.rowSite j))

def packetAt (j : Fin (card a.I)) (k : Fin (a.choicesAt j)) : Bits :=
  let u := a.rowSite j
  let z := a.route.addr (single a.p.W u (a.p.eo u k)) (a.ei j)
  pair (pos a.p.ep z.1) (Kernel.slot z.2)

def optionsAt (j : Fin (card a.I)) := vec (a.choicesAt j) (a.packetAt j)

def routing : Bits :=
  pair (vec (card a.p.W.X) a.wordAt)
    (pair (vec (card a.I) a.columnAt) (vec (card a.I) a.optionsAt))

theorem get_packet (j : Fin (card a.I)) (u : Pick a.p.W) :
    a.packetAt j ((a.p.eo (a.rowSite j)).symm (u (a.rowSite j))) =
      let z := a.route.addr u (a.ei j)
      pair (pos a.p.ep z.1) (Kernel.slot z.2) := by
  have e : a.route.addr (single a.p.W (a.rowSite j) (u (a.rowSite j))) (a.ei j) =
      a.route.addr u (a.ei j) := a.route.read _ _ _ (single_apply ..)
  simp only [packetAt, Equiv.apply_symm_apply, e]

end Columns

end Job
end
end Sudoku.Frontier.Offset.Runner
