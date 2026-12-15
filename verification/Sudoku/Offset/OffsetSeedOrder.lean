import Sudoku.Offset.OffsetModuliProblem
import Sudoku.Offset.OffsetKernelSlotWord
import Sudoku.Offset.OffsetLayoutTables
import Sudoku.Offset.OffsetLeafBase
import Sudoku.Offset.SimplexSmall

/-! Arithmetic orders of the rows, owners, packets and tags. -/
namespace Sudoku.Frontier.Offset.Seed
open OffsetModuli SimplexSize SimplexRateRoot
open SimplexSearch (ready)
open SimplexTaperPacket (Word)
open Leaf (Order rank)
noncomputable section

abbrev Site := Live ready
abbrev Test := Query ready
abbrev κ (y : Site) := kOf (side y)
abbrev rows (y : Site) := Cell (side y) ⊕ Pad 64 (κ y) (side y)
abbrev packs (y : Site) := Pack 64 (κ y) (side y)
abbrev tags (y : Site) := Tag 64 (κ y) (side y)

def ei (y : Site) : Order (rows y) :=
  (finCongr (by simp [rows,Pad]; ring)).trans (Layout.idx (side y) (M 64 (κ y) (side y) - (side y)^4)).symm

def ex (y : Site) : Order (Word (u (κ y))) :=
  (finCongr (by simp [Word])).trans (Kernel.wordEquiv (u (κ y)))

def finOrder (n : ℕ) : Order (Fin n) := finCongr (Fintype.card_fin n)

def ep (y : Site) : Order (packs y) :=
  Kernel.Domain.productEnum (ex y) (Kernel.Domain.productEnum (finOrder _) (finOrder _))

def ef (y : Site) : Order (tags y) :=
  Kernel.Domain.productEnum (finOrder _) (finOrder _)

theorem ei_rank (y : Site) (r : rows y) : rank (ei y) r =
    (Layout.idx (side y) (M 64 (κ y) (side y) - (side y)^4) r).val := rfl

theorem ex_rank (y : Site) (w : Word (u (κ y))) : rank (ex y) w =
    ((Kernel.wordEquiv (u (κ y))).symm w).val := rfl

theorem ep_rank (y : Site) (p : packs y) : rank (ep y) p =
    ((Kernel.wordEquiv (u (κ y))).symm p.1).val +
      2^(u (κ y)) * (p.2.1.val + (2*K 64 (κ y))*p.2.2.val) := by
  simp [rank,ep,Kernel.Domain.productEnum,ex,Word,finOrder,finProdFinEquiv,Nat.mul_comm]

theorem ef_rank (y : Site) (t : tags y) : rank (ef y) t =
    t.1.val + K 64 (κ y)*t.2.val := by
  simp [rank,ef,Kernel.Domain.productEnum,finOrder,finProdFinEquiv,Nat.mul_comm]

end
end Sudoku.Frontier.Offset.Seed
