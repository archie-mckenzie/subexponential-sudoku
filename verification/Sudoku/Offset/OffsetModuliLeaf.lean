import Sudoku.Offset.OffsetModuliGate
namespace Sudoku.Frontier.OffsetModuli
open Finset OffsetPre SimplexSize Offset
open NativeSudokuDecision (answer)
open SimplexSearch (ready)
open SimplexResidueRootRun (padded_card)
open scoped Classical
noncomputable section

variable {good : ℕ → Prop} {T : ℕ → ℕ}

theorem of_live (gate : Gate good T)
    (yes : Fast (fun y : Live good => T (side y)) word (fun y => [answer (side y) (word y)])) :
    Fast (fun r : Sparse good => T r.val.1) (fun r => r.val.2)
      (fun r => [answer r.val.1 r.val.2]) := by
  apply Fast.test gate
  · exact yes.reindex (fun i : {r : Sparse good // decide (Nonempty (CatalogAt r)) = true} => ⟨i.val, of_decide_eq_true i.property⟩)
  · have h := gate.1.reindex (@Subtype.val (Sparse good)
      (fun r => decide (Nonempty (CatalogAt r)) = false))
    apply (Fast.const h [false]).congr
    intro i
    have no := of_decide_eq_false i.property
    have neg := mt (live_of_yes i.val) no
    rw [Function.comp_apply,Bool.eq_false_iff.mpr neg]

private theorem bit (y : Live good) :
    [decide ((hits y).card ≠ 0)] = [answer (side y) (word y)] := by
  exact congrArg (fun b : Bool => [b]) (Bool.eq_iff_iff.mpr
    (decide_eq_true_iff.trans (hits_iff y)))

private theorem residue (y : Live good) {d : LayoutAt y} (hy : ready (side y))
    (prep : d.Prepared (allowed y)) (j : ℕ) :
    unary (extract (response y d j) (∑ i, d.primary i) (2*∑ i, d.secondary i)).val =
      unary ((hits y).card : ZMod (modulus (u (axis y)) j)).val :=
  congrArg (fun v : ZMod (modulus (u (axis y)) j) => unary v.val) (read_response hy prep j)

theorem leaf (hready : ∀ b, good b → ready b) (gate : Gate good T)
    {d : ∀ y : Live good, LayoutAt y} (prep : ∀ y, (d y).Prepared (allowed y))
    (ha : Fast (fun y : Live good => T (side y)) word (fun y => unary (∑ i, (d y).primary i)))
    (hc : Fast (fun y : Live good => T (side y)) word (fun y => unary (2*∑ i, (d y).secondary i)))
    (join : Fast (fun q : Query good => T (side q.1)) input
      (fun q => encode (response q.1 (d q.1) q.2.val))) :
    Fast (fun r : Sparse good => T r.val.1) (fun r => r.val.2)
      (fun r => [answer r.val.1 r.val.2]) := by
  have ok (y : Live good) : ready (side y) := hready _ y.val.property.1
  have w (y : Live good) := SimplexResidueMarkers.widths (d y)
    (padded_card (SimplexSearch.large (ok y)) _)
  let π : Query good → Live good := Sigma.fst
  have env := input_fast gate
  have hx := fast_extract (ι := Query good) (B := fun q => T (side q.1)) (x := input)
    (u := fun q => u (axis q.1)) (j := fun q => q.2.val)
    (p := fun q => SimplexResidueRootRun.first 64 (axis q.1) (side q.1))
    (s := fun q => SimplexResidueRootRun.second 64 (axis q.1) (side q.1))
    (z := fun q : Query good => response q.1 (d q.1) q.2.val)
    (a := fun q => ∑ i, (d q.1).primary i) (c := fun q => 2*∑ i, (d q.1).secondary i) join
    (env.fst.trans (ha.reindex π)) (env.fst.trans (hc.reindex π))
    (fun q => (w q.1).1) (fun q => (w q.1).2)
  have check := fast_nonzero (n := fun y => (hits y).card) (u := fun y => u (axis y))
    (side_fast gate) (fun y => completion_bound (hits y))
    (hx.congr fun q => residue q.1 (ok q.1) (prep q.1) q.2.val)
  exact of_live gate (check.congr bit)

end
end Sudoku.Frontier.OffsetModuli
