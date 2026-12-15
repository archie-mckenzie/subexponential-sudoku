import Sudoku.Offset.OffsetSeedLocalMarker
import Sudoku.Offset.OffsetSeedLocalRequest

open scoped Classical
set_option Elab.async false
set_option maxHeartbeats 65000
set_option maxRecDepth 290

/-! Each option's weight is the product of the markers on rows owned by
its site. At a row with another owner the program returns one without
attempting to decode an option of the wrong type. -/
namespace Sudoku.Frontier.Offset.Seed
open OffsetModuli SimplexSize SimplexCallRoot SimplexResidueRoot
open OffsetCatalog (SiteAt Options)
open Finset
open Leaf (rank)
noncomputable section
namespace Local

def atOption {W : SimplexCall.Pool} (s : W.X) (v : W.OptionAt s) :
    SimplexCall.Pick W := Function.update W.base s v

theorem atOption_self {W : SimplexCall.Pool} (s : W.X) (v : W.OptionAt s) :
    atOption (W := W) s v s = v := Function.update_self ..

def keep {W : SimplexCall.Pool} {L : Type} [One L]
    (x s : W.X) (v : L) := if x = s then v else 1

theorem keep_eq {W : SimplexCall.Pool} {L : Type} [One L] {x s : W.X}
    (h : x = s) (v : L) : keep (W := W) x s v = v := ite_eq_left h

theorem keep_ne {W : SimplexCall.Pool} {L : Type} [One L] {x s : W.X}
    (h : x ≠ s) (v : L) : keep (W := W) x s v = 1 := ite_eq_right h

theorem by_owner {W : SimplexCall.Pool} {I L : Type} [Fintype I] [CommRing L]
    {n : ℕ} (e : I ≃ Fin n) (site : I → W.X) (s : W.X) (v : W.OptionAt s)
    (f : SimplexCall.Pick W → I → L) :
    (∏ j, keep (W := W) (site (e.symm j)) s (f (atOption (W := W) s v) (e.symm j))) =
    ∏ i ∈ univ.filter (fun i => site i = s), f (Function.update W.base s v) i := by
  rw [prod_filter]
  exact Equiv.prod_comp e.symm (fun i =>
    if site i = s then f (atOption (W := W) s v) i else 1)

variable (g : OffsetCatalog.Compiled) (d : ∀ y : Site, LayoutAt y)
    (prep : ∀ y, (d y).Prepared (allowed y)) (tables : access d) (gate : G)

def fill (y : Site) (s : SiteAt y) (v : Options y s) : CatalogAt y.val :=
  atOption (W := pool (g.z y)) s v

theorem fill_rank (y : Site) (s t : SiteAt y) (v : Options y s) (h : t = s) :
    rank (g.e y s) v = pickRank g y (fill g y s v) t := by
  subst t
  exact congrArg (rank (g.e y s)) (atOption_self (W := pool (g.z y)) s v).symm

theorem sameOwner (y : Site) (s t : SiteAt y) :
    rank (ex y) s = rank (ex y) t ↔ s = t := by
  unfold rank
  rw [← Fin.ext_iff,Equiv.apply_eq_iff_eq]

def factor (q : Test) (s : SiteAt q.1) (v : Options q.1 s) (r : rows q.1) : R q :=
  keep (W := pool (g.z q.1)) ((d q.1).owner r) s
    (mapAt q.1 q.2.val (markerZ (d q.1) _ (permitted (prep q.1) (fill g q.1 s v)) r))

theorem product (q : Test) (s : SiteAt q.1) (v : Options q.1 s) :
    (∏ j, factor g d prep q s v ((enum q.1).symm j)) =
    reducedWeights (prep q.1) (g.z q.1) (mapAt q.1 q.2.val) s v := by
  let f := fun (a : CatalogAt q.1.val) (r : rows q.1) =>
    mapAt q.1 q.2.val (markerZ (d q.1) _ (permitted (prep q.1) a) r)
  exact by_owner (W := pool (g.z q.1)) (L := R q) (enum q.1) (d q.1).owner s v f

end Local
end
end Sudoku.Frontier.Offset.Seed
