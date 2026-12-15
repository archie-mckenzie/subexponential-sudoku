import Sudoku.Offset.OffsetCatalogSites

/-! From a site rank and a local option rank to the symbol at the
requested cell. The packed integer can be as long as the per-site
catalogue. It never includes options at a different site. -/
namespace Sudoku.Frontier.OffsetCatalog
open Offset OffsetPre OffsetModuli SimplexSize InputIndices SimplexBandCatalog
open SimplexTaperPacket (Word)
open SimplexOffsetDegrees (label)
open SimplexSearch (ready)
open Kernel (wordEquiv)
open scoped Classical
noncomputable section

def numbering (y : Live ready) (s : SiteAt y) :
    Fin (Fintype.card (Options y s)) ≃ Options y s := order ⟨y.val,s⟩

variable {ι : Type} {y : ι → Live ready} {x : ι → Bits}

theorem compile_count (s : ∀ i, SiteAt (y i))
    (hw : Fast (fun i => Size.T (side (y i))) x (fun i => word (y i)))
    (hs : Fast (fun i => Size.T (side (y i))) x (fun i => unary ((wordEquiv _).symm (s i)).val)) :
    Fast (fun i => Size.T (side (y i))) x (fun i => unary (Fintype.card (Options (y i) (s i)))) :=
  (hw.pair hs).trans (countFast.reindex fun i : ι => (⟨(y i).val,s i⟩ : Ix))

private theorem cellLoc {n : ℕ} (c : Cell n) :
    let t := (cellEquiv n c).val
    t % n^2 = (coordEquiv n c.2).val ∧ t / n^2 / n = c.1.1.val ∧ t / n^2 % n = c.1.2.val := by
  have hn : 0 < n := Nat.zero_lt_of_lt c.1.1.isLt
  simp only [cellEquiv_val, Nat.add_mul_mod_self_left,
    Nat.add_mul_div_left _ _ (by positivity : 0 < n^2), Nat.mod_eq_of_lt (coordEquiv n c.2).isLt,
    Nat.div_eq_of_lt (coordEquiv n c.2).isLt,Nat.zero_add]
  simp [Nat.add_mul_div_left _ _ hn,Nat.div_eq_of_lt c.1.2.isLt,Nat.mod_eq_of_lt c.1.2.isLt]

private theorem labelRank {r : R} (i : Fin (b r)) :
    i.val % (2^axes r) = ((wordEquiv _).symm (label (Word (axes r)) i)).val :=
  (Offset.Layout.label_iff i _).mp (Equiv.apply_symm_apply _ _).symm

set_option maxHeartbeats 1000000 in
theorem compile_grid (a : ∀ i, CatalogAt (y i).val) (c : ∀ i, Cell (side (y i)))
    (hw : Fast (fun i => Size.T (side (y i))) x (fun i => word (y i)))
    (hc : Fast (fun i => Size.T (side (y i))) x (fun i => unary (cellEquiv _ (c i)).val))
    (ha : Fast (fun i => Size.T (side (y i))) x (fun i => unary
      ((numbering (y i) _).symm (a i (label (SiteAt (y i)) (c i).1.1))).val)) :
    Fast (fun i => Size.T (side (y i))) x (fun i => unary
      (coordEquiv _ (SimplexBandCatalog.grid (a i) (c i))).val) := by
  let f := fun i => (y i).val
  let site := fun i => label (SiteAt (y i)) (c i).1.1
  let idx := fun i => (⟨f i,site i⟩ : Ix)
  let p := fun i => (owner (idx i)).key (word (y i)) (a i (site i))
  let entry := fun i => (⟨idx i,(order (idx i)).symm (a i (site i))⟩ : Entry)
  have hb := hw.trans (sideFast.reindex f)
  have q := hb.pow 2
  have col := (hc.mod q).congr (z := fun i => unary (coordEquiv _ (c i).2).val)
    (fun i => congrArg unary (cellLoc (c i)).1)
  have ar := hc.div q
  have band := (ar.div hb).congr (z := fun i => unary (c i).1.1.val)
    (fun i => congrArg unary (cellLoc (c i)).2.1)
  have localRow := (ar.mod hb).congr (z := fun i => unary (c i).1.2.val)
    (fun i => congrArg unary (cellLoc (c i)).2.2)
  have cnt := hw.trans (words.reindex f)
  have rank := (band.mod cnt).congr (z := fun i => unary ((wordEquiv _).symm (site i)).val)
    (fun i => congrArg unary (labelRank (r := f i) (c i).1.1))
  have context := hw.pair rank
  have accessHere := access.pull idx context
  have code := ((context.pair ha).trans (keyFast.reindex entry)).congr
    (z := fun i => unary (p i).val) (fun i =>
      congrArg (fun d : Menu (idx i) => unary ((owner (idx i)).key (word (y i)) d).val)
        ((order (idx i)).apply_symm_apply (a i (site i))))
  let j := fun i => (owner (idx i)).index (c i).1.1 rfl
  let zz := fun i => ((c i).1.2,(c i).2)
  have result := accessHere.digit (p := p) (j := j) (z := zz) code
    (band.div cnt) localRow col
  apply result.congr
  intro i
  rw [Site.raw_digit]
  exact congrArg unary ((owner (idx i)).read_digit (word (y i)) (a i (site i)) (c i) rfl).symm

def compile : Compiled where
  e := numbering
  count := compile_count
  grid := compile_grid

end
end Sudoku.Frontier.OffsetCatalog
