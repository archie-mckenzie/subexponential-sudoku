import Sudoku.Offset.OffsetSeedLocalPacket

open scoped Classical
set_option maxHeartbeats 120000
set_option maxRecDepth 290

/-! All root queries are indexed by the sparse mask, a modulus trial,
a row and the local choice of its owner. The size bound uses the count
of options at that site alone. -/
namespace Sudoku.Frontier.Offset.Seed
open OffsetModuli SimplexSize SimplexCallRoot
open OffsetCatalog (SiteAt Options)
open Leaf (rank)
noncomputable section
namespace Local

variable {ι : Type} (q : ι → Test)

theorem base : Small (fun i => cost (q i).1) (fun i => (input (q i)).length) := by
  have n := (Size.small_side (fun i => side (q i).1)).pow 6
  apply Small.pair
  · exact n.mono fun i => (q i).1.val.property.2.1.le
  · simp only [unary_length]
    exact n.mono fun i => Nat.le_of_lt_succ (q i).2.isLt

theorem rowSmall (r : ∀ i, rows (q i).1) :
    Small (fun i => cost (q i).1) (fun i => (unary (rank (ei (q i).1) (r i))).length) := by
  have h : Fast (fun i => cost (q i).1) (fun i => input (q i)) (fun i => input (q i)) :=
    Fast.refl (base q)
  have n := (numRows (y := fun i => (q i).1) h.fst).small
  exact n.mono fun i => by rw [unary_length,ei_rank]; exact (enum (q i).1 (r i)).isLt.le

theorem siteSmall (s : ∀ i, SiteAt (q i).1) :
    Small (fun i => cost (q i).1) (fun i => (unary (rank (ex (q i).1) (s i))).length) := by
  have h : Fast (fun i => cost (q i).1) (fun i => input (q i)) (fun i => input (q i)) :=
    Fast.refl (base q)
  have n := (Size.words (sideFrom (y := fun i => (q i).1) h.fst)
    (fun i => good (q i).1)).small
  exact n.mono fun i => by
    rw [unary_length,ex_rank]
    exact ((Kernel.wordEquiv _).symm (s i)).isLt.le

theorem optionSmall (g : OffsetCatalog.Compiled) (s : ∀ i, SiteAt (q i).1)
    (v : ∀ i, Options (q i).1 (s i)) :
    Small (fun i => cost (q i).1) (fun i => (unary (rank (g.e (q i).1 (s i)) (v i))).length) := by
  have h := Fast.refl ((base q).pair (siteSmall q s))
  have n := (g.count (y := fun i => (q i).1) s h.fst.fst h.snd).small
  exact n.mono fun i => by
    rw [unary_length]
    exact ((g.e (q i).1 (s i)).symm (v i)).isLt.le

abbrev RIndex := Σ q : Test, rows q.1
abbrev AIndex := Σ q : Test, CatalogAt q.1.val × rows q.1
abbrev WIndex := Σ q : Test, Σ s : SiteAt q.1, Options q.1 s
end Local

theorem owner (d : ∀ y : Site, LayoutAt y) (tables : Local.access d) :
    Fast (fun j : Local.RIndex => Size.T (side j.1.1))
      (fun j => pair (input j.1) (unary (rank (ei j.1.1) j.2)))
      (fun j => unary (rank (ex j.1.1) ((d j.1.1).owner j.2))) := by
  let q := fun j : Local.RIndex => j.1
  have h := Fast.refl ((Local.base q).pair (Local.rowSmall q (fun j => j.2)))
  exact Local.readOwner d tables (y := fun j => (q j).1) (fun j => j.2) h.fst.fst h.snd

theorem request (g : OffsetCatalog.Compiled) (d : ∀ y : Site, LayoutAt y)
    (prep : ∀ y, (d y).Prepared (allowed y)) (tables : Local.access d) :
    Fast (fun j : Local.AIndex => Size.T (side j.1.1))
      (fun j => pair (input j.1) (pair (unary (rank (ei j.1.1) j.2.2))
        (unary (rank (g.e j.1.1 _) (j.2.1 ((d j.1.1).owner j.2.2))))))
      (fun j => let z := SimplexTaperPacketNative.input (d j.1.1) _
                   (permitted (prep j.1.1) j.2.1) j.2.2
                pair (unary (rank (ep j.1.1) z.1)) (Kernel.slot z.2)) := by
  let q := fun j : Local.AIndex => j.1
  let s := fun j : Local.AIndex => (d j.1.1).owner j.2.2
  have sr := Local.rowSmall q (fun j => j.2.2)
  have sa := Local.optionSmall q g s (fun j => j.2.1 (s j))
  have h := Fast.refl ((Local.base q).pair (sr.pair sa))
  exact Local.address g d prep tables (y := fun j => (q j).1)
    (fun j => j.2.1) (fun j => j.2.2) h.fst.fst h.snd.fst h.snd.snd

end
end Sudoku.Frontier.Offset.Seed
