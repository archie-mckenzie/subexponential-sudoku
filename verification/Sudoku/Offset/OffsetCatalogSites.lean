import Sudoku.Offset.OffsetCatalogAPI
import Sudoku.Offset.OffsetCatalogFast
import Sudoku.Offset.OffsetLayoutLabel

/-! Enumerate all sites at their arithmetic ranks. A full tuple of their
choices is never built to perform the emptiness test. -/
namespace Sudoku.Frontier.OffsetCatalog
open Offset OffsetPre OffsetModuli SimplexSize InputIndices SimplexBandCatalog
open SimplexTaperPacket (Word)
open SimplexOffsetDegrees (label)
open SimplexSearch (ready)
open Kernel (wordEquiv)
open scoped Classical
noncomputable section

abbrev R := Sparse ready
abbrev b (r : R) := r.val.1
abbrev w (r : R) := r.val.2
abbrev axes (r : R) := u (kOf (b r))
abbrev Ix := Σ r : R, Word (axes r)
abbrev siteInput (t : Ix) := pair (w t.1) (unary ((wordEquiv _).symm t.2).val)
abbrev siteBudget (t : Ix) := Size.T (b t.1)

theorem readyAt (r : R) : ready (b r) := r.property.1

theorem sideFast : Fast (fun r : R => Size.T (b r)) w (fun r => unary (b r)) := by
  have h : Small (fun r : R => Size.T (b r)) (fun r => (w r).length) :=
    ((Size.small_side b).pow 6).mono fun r => r.property.2.1.le
  exact ((Fast.refl h).size.nthRoot 6 (by decide)).congr fun i => by
    rw [show (w i).length = b i^6 from i.property.2.1,Nat.nthRoot_pow (by decide : (6:ℕ) ≠ 0)]

theorem words : Fast (fun r : R => Size.T (b r)) w (fun r => unary (2^axes r)) :=
  Size.words sideFast readyAt

def owner (t : Ix) : Site (b t.1) (axes t.1) where
  lab := label _
  x := t.2
  r := (wordEquiv _).symm t.2
  enough := (Nat.pow_le_pow_right (by decide : 0 < 2)
    (show axes t.1 ≤ 16*axes t.1 by omega)).trans
      (side_lower (log_bounds (readyAt t.1).1).1)
  cyclic i := by
    have h := Offset.Layout.label_iff i ((wordEquiv _).symm t.2)
    rw [Equiv.apply_symm_apply] at h
    exact h

theorem context : Fast siteBudget siteInput siteInput := by
  let π : Ix → R := Sigma.fst
  have size : Small siteBudget (fun t => (unary ((wordEquiv _).symm t.2).val).length) :=
    (words.small.reindex π).mono fun t => by
      rw [unary_length]; exact ((wordEquiv _).symm t.2).isLt.le
  exact Fast.refl ((sideFast.1.reindex π).pair size)

theorem access : Access siteBudget siteInput owner :=
  ⟨context.fst.trans (sideFast.reindex (fun t : Ix => t.1)),
   context.fst.trans (words.reindex (fun t : Ix => t.1)),
   context.snd,
   (Size.small_site b readyAt).reindex (fun t : Ix => t.1)⟩

abbrev Menu (t : Ix) := (owner t).Options (w t.1)
abbrev count (t : Ix) := Fintype.card (Menu t)
abbrev Entry := Σ t, Fin (count t)
abbrev Ordering := ∀ t, Fin (count t) ≃ Menu t
abbrev entryInput (j : Entry) := pair (siteInput j.1) (unary j.2.val)

theorem enumerated :
    ∃ e : Ordering, Fast siteBudget siteInput (fun t => unary (count t)) ∧
    Fast (fun j : Entry => siteBudget j.1) entryInput
      (fun j => unary ((owner j.1).key (w j.1.1) (e j.1 j.2)).val) :=
  access.catalog context.fst (fun i => i.1.property.2.1)

def order : Ordering := Classical.choose enumerated
theorem countFast : Fast siteBudget siteInput (fun t => unary (count t)) :=
  (Classical.choose_spec enumerated).1

theorem keyFast :
    Fast (fun j : Entry => siteBudget j.1) entryInput
      (fun j => unary ((owner j.1).key (w j.1.1) (order j.1 j.2)).val) :=
  (Classical.choose_spec enumerated).2

theorem simultaneous (r : R) :
    (∀ j, 0 < count ⟨r,wordEquiv (axes r) j⟩) ↔ Nonempty (CatalogAt r) := by
  constructor
  · intro h
    have all (s : Word (axes r)) : Nonempty (Menu ⟨r,s⟩) := by
      obtain ⟨j,rfl⟩ := (wordEquiv _).surjective s
      exact Fintype.card_pos_iff.mp (h j)
    exact ⟨fun s => (all s).some⟩
  · rintro ⟨a⟩ j
    exact Fintype.card_pos_iff.mpr ⟨a _⟩

theorem nonempty :
    Fast (fun r : Sparse ready => Size.T r.val.1) (fun r => r.val.2)
      (fun r => [decide (Nonempty (CatalogAt r))]) := by
  let f := fun j : Σ r : R, Fin (2^axes r) => (⟨j.1,wordEquiv _ j.2⟩ : Ix)
  have m := (countFast.reindex f)
  have n := (indexed_input words).congr (z := siteInput ∘ f) fun j => by
    simp only [Function.comp_apply,siteInput,f,Equiv.symm_apply_apply]
  have q := n.trans m
  have test := (Fast.const q.1 (unary 0)).lt q
  apply (Fast.allFin (fun r j => decide (0 < count ⟨r,wordEquiv (axes r) j⟩)) words test).congr
  intro r
  congr 1
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq,simultaneous]
end
end Sudoku.Frontier.OffsetCatalog
