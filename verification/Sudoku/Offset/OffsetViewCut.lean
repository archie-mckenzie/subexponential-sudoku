import Sudoku.Offset.OffsetViewCutBase

/-! Child site weights lift as constant jets. The physical tag and packet
numbers are unchanged. A row lookup first undoes the fiber numbering and
then deletes exactly one bit from the requested or receiving word. -/
namespace Sudoku.Frontier.Offset.Runner.View
open SimplexCall SimplexBlockSplit
noncomputable section
variable {ι : Type} {s v : ι → ℕ} {x : ι → Bits}
  {a : ∀ i, Job (s i+1) (v i+1)} (h : View a x)
  {node : ∀ i, Fin (v i+1)} {color : ι → Bool}
  (hN : Fast (fee a) x (fun i => unary (node i).val))
  (hC : Fast (fee a) x (fun i => [color i]))

include h hN hC in
theorem cutData (hH : Fast (fee a) x (fun i => unary (a i).H)) :
    Leaf.Data (W := fun i => (a i).p.W) (I := cutI a node color)
      (h.ring.jet hH) (fun i => (a i).p.ex) (fun i => (a i).p.eo)
      (cutE a node color)
      (fun i => ((a i).route.cut (node i) (color i)).active)
      (fun i => ((a i).route.cut (node i) (color i)).site)
      (fun i j y => algebraMap (a i).K (a i).Jet ((a i).t j y)) where
  count := h.data.count
  dim := h.cutDim hN hC
  active := h.cutActive hN hC
  options := h.data.options
  weights := by
    let X := Leaf.AskOpt (fun i => (a i).p.W)
    let π : X → ι := Sigma.fst
    have t := Fast.refl h.data.weights.1
    let r := h.ring.pull π t.fst
    let w := fun j : X => (a j.1).t j.2.1 j.2.2
    exact r.lift (n := fun j => (a j.1).H) (t.fst.trans (hH.reindex π))
      (a := w) h.data.weights
  owner := by
    let X := Σ i, cutI a node color i
    have k := h.rowLift hN hC
    have t := Fast.refl k.1
    exact (t.fst.pair k).trans (h.data.owner.reindex (fun j : X => ⟨j.1,j.2.val⟩))

include h hN hC in
theorem cutColumn :
    Fast (fun j : Σ i, cutI a node color i => fee a j.1)
      (fun j => pair (x j.1) (pos (cutE a node color j.1) j.2))
      (fun j => let z := ((a j.1).route.cut (node j.1) (color j.1)).col j.2
                pair (tags a j.1 z.1) (Kernel.slot z.2)) := by
  let X := Σ i, cutI a node color i
  let π : X → ι := Sigma.fst
  have k := h.rowLift hN hC
  have t := Fast.refl k.1
  have d := (t.fst.pair k).trans (h.column.reindex (fun j : X => ⟨j.1,j.2.val⟩))
  have w := Fast.eraseVec (v := v ∘ π) (k := fun j => node j.1)
    (g := fun j l => [((a j.1).route.col j.2.val).2.1 l]) d.snd.fst
    (t.fst.trans (h.cutAxes.reindex π)) (t.fst.trans (hN.reindex π))
  exact d.fst.pair (w.pair d.snd.snd)

include h hN hC in
theorem cutRequest :
    Fast (fun j : Σ i, Pick (a i).p.W × cutI a node color i => fee a j.1)
      (fun j => pair (x j.1) (pair (pos (cutE a node color j.1) j.2.2)
        (pos ((a j.1).p.eo ((a j.1).route.site j.2.2.val))
          (j.2.1 ((a j.1).route.site j.2.2.val)))))
      (fun j => let z := ((a j.1).route.cut (node j.1) (color j.1)).addr j.2.1 j.2.2
                pair (packets a j.1 z.1) (Kernel.slot z.2)) := by
  let X := Σ i, Pick (a i).p.W × cutI a node color i
  let π : X → ι := Sigma.fst
  let site := fun j : X => (a j.1).route.site j.2.2.val
  let opt := fun j : X => pos ((a j.1).p.eo (site j)) (j.2.1 (site j))
  let ρ : X → ReadsAt a := fun j => ⟨j.1,j.2.1,j.2.2.val⟩
  have k := (h.rowLift hN hC).reindex
    (fun j : X => ⟨j.1,j.2.2⟩)
  have sz : Small (fee a ∘ π) (fun j => (opt j).length) :=
    (h.request.1.reindex ρ).mono fun j => by
      simp only [Function.comp_apply, pair_length, ρ, opt, site]
      omega
  have sr : Small (fee a ∘ π)
      (fun j => (pos (cutE a node color j.1) j.2.2).length) :=
    k.1.mono fun j => by simp only [Function.comp_apply, pair_length]; omega
  have t := Fast.refl ((hN.1.reindex π).pair (sr.pair sz))
  have y := (t.fst.pair t.snd.fst).trans k
  have d := (t.fst.pair (y.pair t.snd.snd)).trans (h.request.reindex ρ)
  have w := Fast.eraseVec (v := v ∘ π) (k := fun j => node j.1)
    (g := fun j l => [((a j.1).route.addr j.2.1 j.2.2.val).2.1 l]) d.snd.fst
    (t.fst.trans (h.cutAxes.reindex π)) (t.fst.trans (hN.reindex π))
  exact d.fst.pair (w.pair d.snd.snd)

end
end Sudoku.Frontier.Offset.Runner.View
