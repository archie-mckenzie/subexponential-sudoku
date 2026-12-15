import Sudoku.Offset.OffsetPreLoad
import Sudoku.Offset.SimplexBandCatalog

/-! A candidate band can be checked with three finite scans. First read the
placement mask at its chosen digits. Then test that every symbol occurs in
each row and box. These maps are endomorphisms of a finite type, so hitting
all the symbols already guarantees that each occurs exactly once. -/
namespace Sudoku.Frontier.OffsetCatalog

open Offset OffsetPre InputIndices SimplexBandCatalog
noncomputable section
open scoped Classical

variable {ι : Type} {T b : ι → ℕ} {x w : ι → Bits} {i : ∀ t, Fin (b t)}

private theorem covers {m : ℕ} (q : Coord m → Symbol m) :
    (∀ s : Fin (m^2), ∃ c : Fin (m^2),
      (coordEquiv m (q ((coordEquiv m).symm c))).val = s.val) ↔
      ∀ s, ∃! c, q c = s := by
  rw [← Function.bijective_iff_existsUnique]
  constructor
  · intro h
    have hs : Function.Surjective q := by
      intro v
      obtain ⟨c,hc⟩ := h (coordEquiv m v)
      exact ⟨_, (coordEquiv m).injective (Fin.ext hc)⟩
    exact ⟨Finite.injective_iff_surjective.mpr hs,hs⟩
  · intro h s
    obtain ⟨c,hc⟩ := h.2 ((coordEquiv m).symm s)
    exact ⟨coordEquiv m c, by rw [Equiv.symm_apply_apply,hc,Equiv.apply_symm_apply]⟩

private theorem checkHouse (q : ∀ t, Coord (b t) → Symbol (b t))
    (hb : Fast T x (fun t => unary (b t)))
    (hq : Fast (fun j : Σ t, Fin (b t ^ 2) => T j.1)
      (fun j => pair (x j.1) (unary j.2.val))
      (fun j => unary (coordEquiv (b j.1) (q j.1 ((coordEquiv (b j.1)).symm j.2))).val)) :
    Fast T x (fun t => [decide (∀ s, ∃! c, q t c = s)]) := by
  let π := fun j : Σ t, Fin (b t ^ 2) => j.1
  let test t (s c : Fin (b t ^ 2)) := decide
    ((coordEquiv (b t) (q t ((coordEquiv (b t)).symm c))).val = s.val)
  have row := indexed_input (hb.pow 2)
  have n := row.fst.trans ((hb.pow 2).reindex π)
  have inner := indexed_input n
  let send := fun j : Σ j : Σ t, Fin (b t ^ 2), Fin (b j.1 ^ 2) =>
    (⟨j.1.1,j.2⟩ : Σ t, Fin (b t ^ 2))
  have digit := (inner.fst.fst.pair inner.snd).trans (hq.reindex send)
  have anySymbol := Fast.anyFin (fun j : Σ t, Fin (b t ^ 2) => test j.1 j.2) n (digit.natEq inner.fst.snd)
  apply (Fast.allFin (fun t s => decide (∃ c, test t s c = true)) (hb.pow 2) anySymbol).congr
  intro t
  congr 1
  apply Bool.eq_iff_iff.mpr
  simp only [test,decide_eq_true_eq]
  exact covers (q t)

private theorem first_coord {m : ℕ} (v : Fin (m^2)) :
    v.val / m = ((coordEquiv m).symm v).1.val := by
  change v.val / m = v.val / m
  rfl

private theorem second_coord {m : ℕ} (v : Fin (m^2)) :
    v.val % m = ((coordEquiv m).symm v).2.val := by
  change v.val % m = v.val % m
  rfl

set_option maxHeartbeats 850000 in
theorem validFast (p : ∀ t, Band (b t))
    (hb : Fast T x (fun t => unary (b t)))
    (hw : Fast T x w) (hwlen : ∀ t, (w t).length = (b t)^6)
    (hi : Fast T x (fun t => unary (i t).val))
    (hp : Fast (fun j : Σ t, Fin (b t) × Col (b t) => T j.1)
      (fun j => pair (x j.1) (pair (unary j.2.1.val) (unary (coordEquiv (b j.1) j.2.2).val)))
      (fun j => unary (coordEquiv (b j.1) (p j.1 j.2)).val)) :
    Fast T x (fun t => [decide (valid (DigitMask.blank (b t)) ∅ ∅
      (start (b t) (w t)) (i t) (p t))]) := by
  let R := Σ t, Fin (b t)
  let C := Σ r : R, Fin (b r.1 ^ 2)
  let π := fun r : R => r.1
  let ψ := fun j : C => j.1.1
  let col (j : C) := (coordEquiv (b j.1.1)).symm j.2
  let readR := fun j : C => (⟨j.1.1,j.1.2,col j⟩ : Σ t, Fin (b t) × Col (b t))
  let readB := fun j : C =>
    (⟨j.1.1,(col j).1,j.1.2,(col j).2⟩ : Σ t, Fin (b t) × Col (b t))
  have row := indexed_input hb
  have side := row.fst.trans (hb.reindex π)
  have cell := indexed_input (side.pow 2)
  have size := cell.fst.fst.trans (hb.reindex ψ)
  have band := cell.fst.fst.trans (hi.reindex ψ)
  have mask := cell.fst.fst.trans (hw.reindex ψ)
  have req := cell.fst.fst.pair (cell.fst.snd.pair cell.snd)
  have read := (req.congr fun j => by
    change _ = pair (x j.1.1) (pair (unary j.1.2.val)
      (unary (coordEquiv (b j.1.1) (col j)).val))
    rw [show coordEquiv (b j.1.1) (col j) = j.2 from Equiv.apply_symm_apply ..]
    ).trans (hp.reindex readR)
  have rr := checkHouse (fun r : R => fun c => p r.1 (r.2,c)) side read
  have rrAll := Fast.allFin (fun t r => decide (∀ s, ∃! c, p t (r,c) = s)) hb rr
  have boxQuery := cell.fst.fst.pair ((cell.snd.div size).pair
    ((cell.snd.mod size).add (size.mul cell.fst.snd)))
  have box := (boxQuery.congr fun j => by
    change _ = pair (x j.1.1) (pair (unary (col j).1.val)
      (unary (coordEquiv (b j.1.1) (j.1.2,(col j).2)).val))
    simp only [coordEquiv_val, col, ← first_coord, ← second_coord]
    rfl).trans (hp.reindex readB)
  have bb := checkHouse (fun r : R => fun o => p r.1 (o.1,(r.2,o.2))) side box
  have bbAll := Fast.allFin (fun t r => decide (∀ s, ∃! o : Coord (b t), p t (o.1,(r,o.2)) = s)) hb bb
  have id := cell.fst.snd.add (size.mul band)
  have addr := cell.snd.add ((size.pow 2).mul id)
  have hit := mask.bit (read.add ((size.pow 2).mul addr))
  let check t (r : Fin (b t)) (c : Fin (b t ^ 2)) :=
    let z := (r,(coordEquiv (b t)).symm c)
    decide ((rowCell (i t) z,p t z) ∈ start (b t) (w t))
  have checked := Fast.allFin (fun r : R => check r.1 r.2) (side.pow 2) (hit.congr fun j => by
    congr 1
    apply Bool.eq_iff_iff.mpr
    simp only [check,decide_eq_true_eq,mem_start (hwlen _),candidateEquiv_val,cellEquiv_val,
      rowCell, coordEquiv_val, readR, ψ, π, col, Function.comp_apply]
    rw [← first_coord, ← second_coord, Nat.mod_add_div])
  have allowed := Fast.allFin (fun t r => decide (∀ c, check t r c = true)) hb checked
  apply (allowed.boolAnd (rrAll.boolAnd bbAll)).congr
  intro t
  congr 1
  apply Bool.eq_iff_iff.mpr
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, valid, DigitMask.blank,
    reduceCtorEq, false_implies, Finset.union_empty, Finset.notMem_empty, implies_true, true_and]
  refine and_congr ?_ Iff.rfl
  constructor
  · rintro h ⟨r,c⟩
    simpa only [Equiv.symm_apply_apply] using h r (coordEquiv _ c)
  · exact fun h r c => h _

end
end Sudoku.Frontier.OffsetCatalog
