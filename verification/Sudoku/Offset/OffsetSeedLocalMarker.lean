import Sudoku.Offset.OffsetSeedLocalTarget
import Sudoku.Offset.OffsetLayoutPacketFast
import Sudoku.Offset.OffsetSeedRing
import Sudoku.Offset.OffsetScalarPull
import Sudoku.Offset.OffsetScalarOps

open scoped Classical
set_option maxHeartbeats 120000
set_option maxRecDepth 290

/-! The two marker exponents come from the destination: its Hamming
weight and the square of its code plus the offset correction. -/
namespace Sudoku.Frontier.Offset.Seed.Local
open OffsetModuli SimplexSize SimplexCallRoot SimplexResidueRoot
open Polynomial
noncomputable section

variable {ι : Type} {x : ι → Bits} {y : ι → Site}

private theorem wt {B m : ι → ℕ} (w : ∀ i, SimplexOffsetBits.Word (m i))
    (hm : Fast B x (fun i => unary (m i))) (hw : Fast B x (fun i => Kernel.word (w i))) :
    Fast B x (fun i => unary (SimplexOffsetBits.wt (w i))) := by
  have a := Kernel.arg hm
  have z := a.fst.trans (hw.reindex (fun j : Σ i, Fin (m i) => j.1))
  exact Fast.countFin w hm (z.get (j := fun j => j.2) a.snd)

theorem powers (d : ∀ y : Site, LayoutAt y) (tables : access d)
    (r : ∀ i, SimplexOffsetPacking.Request (d (y i)).owners)
    (hw : Fast (fun i => cost (y i)) x (fun i => word (y i)))
    (hr : Fast (fun i => cost (y i)) x (fun i => unary (enum (y i) (r i).1).val)) :
    Fast (fun i => cost (y i)) x (fun i => unary ((d (y i)).primary (r i).1)) ∧
    Fast (fun i => cost (y i)) x (fun i => unary (2*(d (y i)).layout.rowDegree (r i))) := by
  have hb := sideFrom hw
  have ok := fun i => good (y i)
  have data := (tables.reindex y).change hw
  let tgt := fun i => enum (y i) (r i).1
  let f := fun i => (d (y i)).f ((enum (y i)).symm (tgt i))
  let code := fun i => ((d (y i)).code (f i).1.1).val
  have hs := data.position.get (j := tgt) hr
  have hK := Size.K hb ok (Size.small_cubic _)
  have two := Fast.const hw.1 (unary 2)
  have hc : Fast (fun i => cost (y i)) x (fun i => unary (code i)) := hs.fst
  have hoff : Fast (fun i => cost (y i)) x (fun i =>
      unary ((d (y i)).packet (r i)).2.1.val) := by
    apply ((hs.snd.fst.add hK).sub hc).congr
    intro i
    simp only [(d (y i)).ho,code,f,tgt,enum,pad,Equiv.symm_apply_apply]
  constructor
  · apply (wt (fun i => (f i).1.1.1) (Size.u hb ok) (data.coord.get (j := tgt) hr)).congr
    intro i
    simp only [f,tgt,Equiv.symm_apply_apply]
    rfl
  · apply (two.mul ((hc.pow 2).add ((two.mul hc).mul hoff))).congr
    intro i
    simp only [code,f,tgt,Equiv.symm_apply_apply]
    rfl

variable {q : ι → Test}

theorem monomial (gate : G)
    (hx : Fast (fun i => T (q i)) x (fun i => input (q i))) {m n : ι → ℕ}
    (hm : Fast (fun i => T (q i)) x (fun i => unary (m i)))
    (hn : Fast (fun i => T (q i)) x (fun i => unary (n i))) :
    Fast (fun i => T (q i)) x (fun i => (ring gate).rep (q i)
      (mapAt (q i).1 (q i).2.val (X ^ m i * C (X ^ n i)))) := by
  let s := (ring gate).pull q hx
  have ha : s.Has (fun i => mapAt (q i).1 (q i).2.val X) :=
    hx.trans ((outer gate).reindex q)
  have hc : s.Has (fun i => mapAt (q i).1 (q i).2.val (C X)) :=
    hx.trans ((inner gate).reindex q)
  apply (s.mul (s.pow ha hm) (s.pow hc hn)).congr
  intro i
  rw [map_mul,map_pow, map_pow, map_pow]
  rfl

theorem marker (g : OffsetCatalog.Compiled) (d : ∀ y : Site, LayoutAt y)
    (prep : ∀ y, (d y).Prepared (allowed y)) (tables : access d) (gate : G)
    (a : ∀ i, CatalogAt (q i).1.val) (r : ∀ i, rows (q i).1)
    (hx : Fast (fun i => T (q i)) x (fun i => input (q i)))
    (hr : Fast (fun i => T (q i)) x (fun i => unary (enum (q i).1 (r i)).val))
    (ha : Fast (fun i => T (q i)) x (fun i =>
      unary (pickRank g (q i).1 (a i) ((d (q i).1).owner (r i))))) :
    Fast (fun i => T (q i)) x (fun i => (ring gate).rep (q i)
      (mapAt (q i).1 (q i).2.val
        (markerZ (d (q i).1) _ (permitted (prep (q i).1) (a i)) (r i)))) := by
  let y := fun i => (q i).1
  have id := target (y := y) g d prep a r hx.fst hr ha
  have p := powers (y := y) d tables
    (fun i => (d (y i)).pick _ (permitted (prep (y i)) (a i)) (r i)) hx.fst id
  exact monomial (q := q) gate hx p.1 p.2

end
end Sudoku.Frontier.Offset.Seed.Local
