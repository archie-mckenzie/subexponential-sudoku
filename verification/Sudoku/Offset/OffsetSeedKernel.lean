import Sudoku.Offset.OffsetSeedRing
import Sudoku.Offset.OffsetSeedKernelCore

/-! The five kernel fields of the initial call are computed from the
forward mask and the unary modulus index. -/
namespace Sudoku.Frontier.Offset.Seed
open OffsetModuli SimplexSize SimplexResidueRoot
noncomputable section

variable (gate : G)
include gate

theorem countP : Fast T input (fun q => unary (Fintype.card (packs q.1))) :=
  let hb := side_read gate
  (packetPort (Size.u hb ok) (Size.words hb ok)
    (Size.K hb ok cubic) (Size.load hb ok cubic)).card

theorem countF : Fast T input (fun q => unary (Fintype.card (tags q.1))) :=
  let hb := side_read gate
  (tagPort (Size.K hb ok cubic) (Size.B hb ok cubic)).card

private theorem groups :
    Kernel.Groups T input (fun q => group (k q)) := by
  have hu := Size.u (side_read gate) ok
  have t := Kernel.arg hu
  apply Fast.vec _ hu
  exact t.snd.div (t.fst.trans ((Size.r (side_read gate)).reindex Sigma.fst))

theorem inputs {d : ∀ y : Site, LayoutAt y}
    (tab : Layout.Tables (fun y => Size.T (side y)) word d) :
    Kernel.Inputs (ring gate) (fun q => Runner.pos (ep q.1)) (fun q => Runner.pos (ef q.1))
      (fun q => (dataZ (d q.1) (group (k q))).change (mapAt q.1 q.2.val)) := by
  have hb := side_read gate
  have t : Layout.Tables T input (fun q => d q.1) :=
    (tab.reindex (fun q : Test => q.1)).change (input_fast gate).fst
  exact inputsCore (T := T) (x := input) (R := R)
    (b := b) (p := fun q => n q - b q^4)
    (u := fun q => u (k q)) (h := fun q => h (k q))
    (S := fun q => S 64 (k q)) (J := fun q => J (k q))
    (K := fun q => K 64 (k q)) (D := fun q => B 64 (k q) (b q))
    (H := fun q => SimplexRateRoot.load 64 (k q) (b q))
    (d := fun q => d q.1)
    t (Size.K hb ok cubic) (Size.B hb ok cubic) (Size.load hb ok cubic)
    ((hb.pow 4).add (Size.pad hb ok cubic)) (Size.u hb ok)
    (Size.words hb ok) (Size.h hb ok)
    (fun q => group (k q)) (fun q => mapAt q.1 q.2.val)
    (ring gate) (inner gate) (groups gate)

end
end Sudoku.Frontier.Offset.Seed
