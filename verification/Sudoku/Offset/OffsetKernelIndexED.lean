import Sudoku.Offset.OffsetKernelIndexSum
import Sudoku.Offset.OffsetKernelIndexFilter
import Sudoku.Offset.OffsetKernelSlot

/-! Numbering of directions. The order is top, bottom, then late,
with each strip using the filtered order of slots. -/
namespace Sudoku.Frontier.Offset.Kernel
open SimplexTaperPacket SimplexCall SimplexTaperSize
noncomputable section

def inStrip (u h S J k : ℕ) (a : Slot u h S J) : Bool :=
  decide (weight a.2.val none = k)

def stripIso (u h S J k : ℕ) :
    {a : Slot u h S J // inStrip u h S J k a = true} ≃ ↥(slotStrip u h S J k) :=
  Equiv.subtypeEquivRight (fun a => by
    rw [slotStrip_mem, inStrip, decide_eq_true_eq])

def stripEnum (u h S J k : ℕ) :
    Fin (Fintype.card ↥(slotStrip u h S J k)) ≃ ↥(slotStrip u h S J k) :=
  Domain.transferEnum (filterEnum (slotEnum u h S J) (inStrip u h S J k))
    (stripIso u h S J k)

def ed {P F : Type} [Fintype P] [Fintype F]
    (ep : Fin (Fintype.card P) ≃ P) (ef : Fin (Fintype.card F) ≃ F) (u h S J : ℕ) :
    Fin (Fintype.card (Directions P F u h S J)) ≃ Directions P F u h S J :=
  Domain.sumEnum
    (Domain.sumEnum
      (Domain.productEnum ef (stripEnum u h S J 0))
      (Domain.productEnum ep (stripEnum u h S J J)))
    (Domain.productEnum ef (slotEnum u h S J))
end
end Sudoku.Frontier.Offset.Kernel
