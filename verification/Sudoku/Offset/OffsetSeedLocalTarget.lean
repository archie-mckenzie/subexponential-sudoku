import Sudoku.Offset.OffsetSeedOrder
import Sudoku.Offset.OffsetCatalogAPI
import Sudoku.Offset.OffsetLayoutData
import Sudoku.Offset.OffsetModuliResponse
import Sudoku.Offset.OffsetTest
import Sudoku.Offset.OffsetSize

open scoped Classical
set_option maxHeartbeats 120000
set_option maxRecDepth 290

/-! Computing the requested target from a local catalogue entry.
A padded row asks for itself. On an ordinary row the two low digits give
the column, and the selected band assignment determines its symbol. -/
namespace Sudoku.Frontier.Offset.Seed
open OffsetModuli SimplexSize SimplexCallRoot InputIndices
open OffsetCatalog (SiteAt)
open SimplexSearch (ready)
open Leaf (rank)
noncomputable section
namespace Local

abbrev cost (y : Site) := Size.T (side y)
abbrev pad (y : Site) := M 64 (κ y) (side y) - (side y)^4
abbrev enum (y : Site) := Layout.idx (side y) (pad y)
abbrev access (d : ∀ y : Site, LayoutAt y) := Layout.Extended cost word d
abbrev pickRank (g : OffsetCatalog.Compiled) (y : Site) (a : CatalogAt y.val) (s : SiteAt y) :=
  rank (g.e y s) (a s)

theorem good (y : Site) : ready (side y) := y.val.property.1

variable {ι : Type} {y : ι → Site} {x : ι → Bits}

theorem sideFrom (hw : Fast (fun i => cost (y i)) x (fun i => word (y i))) :
    Fast (fun i => cost (y i)) x (fun i => unary (side (y i))) := by
  exact (hw.size.nthRoot 6 (by decide)).congr fun i => by
    rw [word,(y i).val.property.2.1, Nat.nthRoot_pow (by decide : (6:ℕ) ≠ 0)]

theorem targetCell (g : OffsetCatalog.Compiled) (d : ∀ y : Site, LayoutAt y)
    (prep : ∀ y, (d y).Prepared (allowed y))
    (a : ∀ i, CatalogAt (y i).val) (c : ∀ i, Cell (side (y i)))
    (hw : Fast (fun i => cost (y i)) x (fun i => word (y i)))
    (hc : Fast (fun i => cost (y i)) x (fun i => unary (cellEquiv _ (c i)).val))
    (ha : Fast (fun i => cost (y i)) x (fun i =>
      unary (pickRank g (y i) (a i) ((d (y i)).owner (.inl (c i)))))) :
    Fast (fun i => cost (y i)) x (fun i =>
      unary (enum (y i) (demand (a i) (.inl (c i)))).val) := by
  have hb := (sideFrom hw).pow 2
  have digit := g.grid (y := y) a c hw hc (ha.congr fun i => by rw [(prep _).labels]; rfl)
  apply (digit.add (hb.mul (hc.mod hb))).congr
  intro i
  rw [cellEquiv_val, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (coordEquiv _ _).isLt]
  rfl

theorem target (g : OffsetCatalog.Compiled) (d : ∀ y : Site, LayoutAt y)
    (prep : ∀ y, (d y).Prepared (allowed y))
    (a : ∀ i, CatalogAt (y i).val) (r : ∀ i, rows (y i))
    (hw : Fast (fun i => cost (y i)) x (fun i => word (y i)))
    (hr : Fast (fun i => cost (y i)) x (fun i => unary (enum (y i) (r i)).val))
    (ha : Fast (fun i => cost (y i)) x (fun i =>
      unary (pickRank g (y i) (a i) ((d (y i)).owner (r i))))) :
    Fast (fun i => cost (y i)) x (fun i =>
      unary (enum (y i) (demand (a i) (r i))).val) := by
  apply Fast.test (hr.lt ((sideFrom hw).pow 4))
  · let I := {i : ι // decide ((enum (y i) (r i)).val < (side (y i))^4) = true}
    have h (i : I) : ∃ c, r i.val = .inl c := by
      have hlt := of_decide_eq_true i.property
      cases h : r i.val with
      | inl c => exact ⟨c,rfl⟩
      | inr p =>
        rw [h,enum,Layout.idx_pad] at hlt
        omega
    choose c hc using h
    let π : I → ι := Subtype.val
    apply (targetCell g d prep (y := y ∘ π) (x := x ∘ π) (fun i => a i.val) c (hw.reindex π)
      ((hr.reindex π).congr fun i => by simp only [Function.comp_apply,π,hc,enum,Layout.idx_cell])
      ((ha.reindex π).congr fun i => by simp only [Function.comp_apply,π,hc])).congr
    intro i
    simp only [Function.comp_apply,π,hc]
  · apply (hr.reindex Subtype.val).congr
    intro i
    simp only [Function.comp_apply]
    have hge := of_decide_eq_false i.property
    cases h : r i.val with
    | inl c =>
      rw [h,enum,Layout.idx_cell] at hge
      exact (hge (cellEquiv _ c).isLt).elim
    | inr p => rfl

theorem readOwner (d : ∀ y : Site, LayoutAt y) (tables : access d)
    (r : ∀ i, rows (y i))
    (hw : Fast (fun i => cost (y i)) x (fun i => word (y i)))
    (hr : Fast (fun i => cost (y i)) x (fun i => unary (enum (y i) (r i)).val)) :
    Fast (fun i => cost (y i)) x (fun i =>
      unary (rank (ex (y i)) ((d (y i)).owner (r i)))) := by
  have h := (tables.reindex y).change hw
  apply (h.owner.get (j := fun i => enum (y i) (r i)) hr).congr
  intro i
  simp only [enum,Equiv.symm_apply_apply,ex_rank,pad]

end Local
end
end Sudoku.Frontier.Offset.Seed
