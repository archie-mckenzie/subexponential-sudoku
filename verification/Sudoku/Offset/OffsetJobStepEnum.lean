import Sudoku.Offset.OffsetJobStepBase
import Sudoku.Offset.OffsetKernelIndexED
import Sudoku.Offset.OffsetBorderMatchBase
import Sudoku.Offset.OffsetBorderAux
import Sudoku.Offset.OffsetBorderEnum
import Sudoku.Offset.OffsetBorderChild

/-! A four-coordinate address consists of a point, the two independent
ordered terms, and one branch color. -/
namespace Sudoku.Frontier.Offset.Runner.Job
open SimplexCall SimplexRate SimplexSize SimplexBlockSplit
open scoped Classical
noncomputable section
variable {s v : ℕ} (a : Job (s+1) (v+1))

def dirs : Enum a.Dir := Kernel.ed a.p.ep a.p.ef (v+1) (h a.p.k) (S 64 a.p.k) (J a.p.k)

abbrev color (i : Fin (v+1)) := a.route.shade i ∘ a.route.site
abbrev matchL (T : Finset a.Dir) := Border.matching (Border.aux a.ea a.dirs T)
abbrev matchR (T : Finset a.Dir) := Border.matching (Border.aux a.ed a.dirs T)

set_option maxHeartbeats 1800000

def asEnum {X : Type} [Fintype X] {n : ℕ} (e : Fin n ≃ X) : Enum X :=
  (finCongr ((Fintype.card_congr e).symm.trans (Fintype.card_fin _))).trans e

abbrev leftOrder : Enum a.leftTerm := asEnum (Border.order a.ea a.dirs a.freq a.H)
abbrev rightOrder : Enum a.rightTerm := asEnum (Border.order a.ed a.dirs a.freq a.H)
def children := Border.childOrder (X := a.leftTerm) (Y := a.rightTerm)
  (v+1) a.leftOrder a.rightOrder

end
end Sudoku.Frontier.Offset.Runner.Job
