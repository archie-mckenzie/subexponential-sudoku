import Sudoku.Offset.OffsetSizeBudget
import Sudoku.Offset.OffsetModuliProblem
import Sudoku.Offset.OffsetWordEquiv

/-! The legal option interface uses a compact unary index at each site.
A query for a grid entry receives only the index for its own site. -/
namespace Sudoku.Frontier.OffsetCatalog
open Offset OffsetPre OffsetModuli SimplexSize InputIndices SimplexBandCatalog
open SimplexTaperPacket (Word)
open SimplexOffsetDegrees (label)
open SimplexSearch (ready)
open DigitMask (blank)
open scoped Classical
noncomputable section

abbrev SiteAt (y : Live ready) := Word (u (kOf (side y)))
abbrev Options (y : Live ready) (s : SiteAt y) :=
  Bundle (blank (side y)) ∅ ∅ (start (side y) (word y) ∩ Finset.univ)
    (label (SiteAt y)) s

structure Compiled where
  e : ∀ y : Live ready, ∀ s : SiteAt y, Fin (Fintype.card (Options y s)) ≃ Options y s
  count : ∀ {ι : Type} {y : ι → Live ready} {x : ι → Bits} (s : ∀ i, SiteAt (y i)),
    Fast (fun i => Size.T (side (y i))) x (fun i => word (y i)) →
    Fast (fun i => Size.T (side (y i))) x (fun i => unary ((Kernel.wordEquiv _).symm (s i)).val) →
    Fast (fun i => Size.T (side (y i))) x (fun i => unary (Fintype.card (Options (y i) (s i))))
  grid : ∀ {ι : Type} {y : ι → Live ready} {x : ι → Bits}
      (a : ∀ i, CatalogAt (y i).val) (c : ∀ i, Cell (side (y i))),
    Fast (fun i => Size.T (side (y i))) x (fun i => word (y i)) →
    Fast (fun i => Size.T (side (y i))) x (fun i => unary (cellEquiv _ (c i)).val) →
    Fast (fun i => Size.T (side (y i))) x (fun i => unary
      ((e (y i) _).symm (a i (label (SiteAt (y i)) (c i).1.1))).val) →
    Fast (fun i => Size.T (side (y i))) x (fun i => unary
      (coordEquiv _ (SimplexBandCatalog.grid (a i) (c i))).val)

def Compiled.z (g : Compiled) (y : Live ready) : CatalogAt y.val :=
  fun s => g.e y s ⟨0,Fintype.card_pos_iff.mpr ⟨y.property.some s⟩⟩

@[simp] theorem Compiled.z_rank (g : Compiled) (y : Live ready) (s : SiteAt y) :
    ((g.e y s).symm (g.z y s)).val = 0 := by
  simp only [z,Equiv.symm_apply_apply]
end
end Sudoku.Frontier.OffsetCatalog
