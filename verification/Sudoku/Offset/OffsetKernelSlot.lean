import Sudoku.Offset.OffsetKernelSlotKey

/-! Enumerating the word and shell indices of each kernel block. -/
namespace Sudoku.Frontier.Offset.Kernel
open SimplexTaperPacket SimplexTaperShellPoly
noncomputable section
variable {ι : Type} {B : ι → ℕ} {x : ι → Bits} {u h S J : ι → ℕ}

def slotEnum (u h S J : ℕ) : Fin (Fintype.card (Slot u h S J)) ≃ Slot u h S J :=
  Domain.productEnum
    ((finCongr (show Fintype.card (Word u) = 2^u by simp [Word])).trans (wordEquiv u))
    (keyEquiv h S J)

def slots (hu : Fast B x (fun i => unary (u i))) (hh : Fast B x (fun i => unary (h i)))
    (hS : Fast B x (fun i => unary (S i))) (hJ : Fast B x (fun i => unary (J i)))
    (su : Small B (fun i => 2^u i)) (sh : Small B (fun i => (S i+1)^h i)) :
    Domain B x (fun i => Slot (u i) (h i) (S i) (J i)) :=
  (words hu su).product (keys hh hS hJ sh)

theorem atSlot (hu : Fast B x (fun i => unary (u i))) (hh : Fast B x (fun i => unary (h i)))
    (hS : Fast B x (fun i => unary (S i))) (hJ : Fast B x (fun i => unary (J i)))
    (su : Small B (fun i => 2^u i)) (sh : Small B (fun i => (S i+1)^h i))
    {v : ∀ i, Fin (Fintype.card (Slot (u i) (h i) (S i) (J i)))}
    (hv : Fast B x (fun i => unary (v i).val)) :
    Fast B x (fun i => slot (slotEnum (u i) (h i) (S i) (J i) (v i))) :=
  ((Fast.refl hv.1).pair hv).trans
    ((slots hu hh hS hJ su sh).atIdx.reindex fun i => ⟨i,v i⟩)
end
end Sudoku.Frontier.Offset.Kernel
