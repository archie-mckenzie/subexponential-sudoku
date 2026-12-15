import Sudoku.Offset.OffsetSeedLocalTarget
import Sudoku.Offset.OffsetLayoutPacketFast

open scoped Classical
set_option maxHeartbeats 120000
set_option maxRecDepth 290

/-! The address given to the recursive kernels contains the ordinal
of the packet and the owner word paired with the destination key. -/
namespace Sudoku.Frontier.Offset.Seed
open OffsetModuli SimplexSize SimplexCallRoot
open OffsetCatalog (SiteAt)
open Leaf (rank)
noncomputable section
namespace Local

variable {ι : Type} {y : ι → Site} {x : ι → Bits}

theorem numRows (hw : Fast (fun i => cost (y i)) x (fun i => word (y i))) :
    Fast (fun i => cost (y i)) x (fun i => unary ((side (y i))^4 + pad (y i))) := by
  have hb := sideFrom hw
  exact (hb.pow 4).add (Size.pad hb (fun i => good (y i)) (Size.small_cubic _))

theorem ownerWord (d : ∀ y : Site, LayoutAt y) (tables : access d)
    (r : ∀ i, rows (y i))
    (hw : Fast (fun i => cost (y i)) x (fun i => word (y i)))
    (hr : Fast (fun i => cost (y i)) x (fun i => unary (enum (y i) (r i)).val)) :
    Fast (fun i => cost (y i)) x (fun i => Kernel.word ((d (y i)).owner (r i))) := by
  have id := readOwner d tables r hw hr
  have hb := sideFrom hw
  have ok := fun i => good (y i)
  have h := Kernel.atWord (Size.u hb ok) (Size.words hb ok).small
    (v := fun i => (Kernel.wordEquiv _).symm ((d (y i)).owner (r i))) id
  exact h.congr fun i => by rw [Equiv.apply_symm_apply]

theorem packetRank (p : ∀ i, packs (y i))
    (hw : Fast (fun i => cost (y i)) x (fun i => word (y i)))
    (hp : Fast (fun i => cost (y i)) x (fun i => Layout.packetBits (p i))) :
    Fast (fun i => cost (y i)) x (fun i => unary (rank (ep (y i)) (p i))) := by
  have hb := sideFrom hw
  have ok := fun i => good (y i)
  have hK := Size.K hb ok (Size.small_cubic _)
  have n := Size.words hb ok
  have v := Kernel.rankWord (Size.u hb ok) n.small (w := fun i => (p i).1) hp.fst
  have len := (Fast.const hw.1 (unary 2)).mul hK
  have position := hp.snd.fst.add (len.mul hp.snd.snd)
  exact (v.add (n.mul position)).congr fun i => by rw [ep_rank]

theorem address (g : OffsetCatalog.Compiled) (d : ∀ y : Site, LayoutAt y)
    (prep : ∀ y, (d y).Prepared (allowed y)) (tables : access d)
    (a : ∀ i, CatalogAt (y i).val) (r : ∀ i, rows (y i))
    (hw : Fast (fun i => cost (y i)) x (fun i => word (y i)))
    (hr : Fast (fun i => cost (y i)) x (fun i => unary (enum (y i) (r i)).val))
    (ha : Fast (fun i => cost (y i)) x (fun i =>
      unary (pickRank g (y i) (a i) ((d (y i)).owner (r i))))) :
    Fast (fun i => cost (y i)) x (fun i =>
      let z := SimplexTaperPacketNative.input (d (y i)) _ (permitted (prep (y i)) (a i)) (r i)
      pair (unary (rank (ep (y i)) z.1)) (Kernel.slot z.2)) := by
  let request := fun i => (d (y i)).pick _ (permitted (prep (y i)) (a i)) (r i)
  let packet := fun i => (d (y i)).packet (request i)
  have id := target g d prep a r hw hr ha
  have hb := sideFrom hw
  have ok := fun i => good (y i)
  have data := (tables.reindex y).change hw
  have v := ownerWord d tables r hw hr
  have hp := Layout.fastPacket (fun i => enum (y i)) (fun i => d (y i)) request
    (fun i => data.token i (request i)) (Size.K hb ok (Size.small_cubic _)) (numRows hw)
    (Size.u hb ok) (Size.words hb ok) data.position data.coord data.owners id v
  have key := data.slots.get (j := fun i => enum (y i) (demand (a i) (r i))) id
  apply ((packetRank packet hw hp).pair (v.pair key.snd)).congr
  intro i
  simp only [enum,pad,Equiv.symm_apply_apply]
  rfl

end Local
end
end Sudoku.Frontier.Offset.Seed
