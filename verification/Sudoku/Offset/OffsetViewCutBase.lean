import Sudoku.Offset.OffsetJobView
import Sudoku.Offset.OffsetJobStepBase
import Sudoku.Offset.OffsetHermiteDrop
import Sudoku.Offset.OffsetRankSub
import Sudoku.Offset.OffsetJet

/-! The surviving original rows are identified by the bitmap of their
site colors. The bitmap is computed from the parent row-to-site lookup
and the selected bit of the parent word. -/
namespace Sudoku.Frontier.Offset.Runner.View
open SimplexCall SimplexBlockSplit
noncomputable section
variable {ι : Type} {s v : ι → ℕ} {x : ι → Bits}
  {a : ∀ i, Job (s i+1) (v i+1)} (h : View a x)
  {node : ∀ i, Fin (v i+1)} {color : ι → Bool}
  (hN : Fast (fee a) x (fun i => unary (node i).val))
  (hC : Fast (fee a) x (fun i => [color i]))

abbrev rowColor (a : ∀ i, Job (s i+1) (v i+1)) (node : ∀ i, Fin (v i+1)) :=
  fun i => (a i).route.shade (node i) ∘ (a i).route.site
abbrev cutI (a : ∀ i, Job (s i+1) (v i+1)) (node : ∀ i, Fin (v i+1)) (color : ι → Bool) :=
  fun i => Fiber (rowColor a node i) (color i)
abbrev cutE (a : ∀ i, Job (s i+1) (v i+1)) (node : ∀ i, Fin (v i+1)) (color : ι → Bool) :=
  fun i => Border.fiber (a i).ei (rowColor a node i) (color i)

include h in
theorem cutAxes : Fast (fee a) x (fun i => unary (v i)) :=
  (h.axes.sub (Fast.const h.axes.1 (unary 1))).congr fun _ => rfl

include h hN in
theorem siteShade :
    Fast (fun j : Σ i, (a i).p.W.X => fee a j.1)
      (fun j => pair (x j.1) (pos (a j.1).p.ex j.2))
      (fun j => [(a j.1).route.shade (node j.1) j.2]) := by
  let X := Σ i, (a i).p.W.X
  have t := Fast.refl h.words.1
  exact Fast.get (n := fun j : X => v j.1 + 1) (j := fun j => node j.1)
    (f := fun j l => [(a j.1).route.word j.2 l]) h.words
    (t.fst.trans (hN.reindex (fun j : X => j.1)))

include h hN in
theorem rowBitmap :
    Fast (fee a) x (fun i => List.ofFn (rowColor a node i ∘ (a i).ei)) := by
  apply Rank.bitmap (fun i => (a i).ei) (rowColor a node) h.data.dim
  let X := Σ i, Fin (Fintype.card (a i).I)
  let u : X → Rows a := fun j => ⟨j.1,(a j.1).ei j.2⟩
  have t := Scalar.extendFin h.data.dim
  have r := t.snd.congr (z := fun j : X => pos (a j.1).ei ((a j.1).ei j.2))
    (fun j => by simp only [pos,Leaf.rank,Equiv.symm_apply_apply])
  have q := (t.fst.pair r).trans (h.data.owner.reindex u)
  exact (t.fst.pair q).trans ((h.siteShade hN).reindex fun j : X =>
    ⟨j.1,(a j.1).route.site ((a j.1).ei j.2)⟩)

include h hN hC in
theorem cutDim :
    Fast (fee a) x (fun i => unary (Fintype.card (cutI a node color i))) :=
  Border.fiber_size (fun i => (a i).ei) (rowColor a node) (h.rowBitmap hN) hC

include h hN hC in
theorem rowLift :
    Fast (fun j : Σ i, cutI a node color i => fee a j.1)
      (fun j => pair (x j.1) (pos (cutE a node color j.1) j.2))
      (fun j => pos (a j.1).ei j.2.val) := by
  let X := Σ i, cutI a node color i
  let π : X → ι := Sigma.fst
  have hz := (h.cutDim hN hC).small.reindex π
  have hr : Small (fee a ∘ π) (fun j => (pos (cutE a node color j.1) j.2).length) := by
    simp only [pos,unary_length]
    exact hz.mono fun j => ((cutE a node color j.1).symm j.2).isLt.le
  have t := Fast.refl ((hC.1.reindex π).pair hr)
  exact Rank.fiber_decode (fun j : X => (a j.1).ei) (fun j => rowColor a node j.1)
    (t.fst.trans ((h.rowBitmap hN).reindex π)) (t.fst.trans (hC.reindex π))
    (fun j => j.2) t.snd

private theorem flag_mem (W : Pool) (s : Finset W.X) (j : W.X) :
    Leaf.flag (W := W) s j = true ↔ j ∈ s := by
  classical
  unfold Leaf.flag
  exact decide_eq_true_iff

include h hN hC in
theorem cutActive :
    Fast (fun j : Σ i, (a i).p.W.X => fee a j.1)
      (fun j => pair (x j.1) (pos (a j.1).p.ex j.2))
      (fun j => [Leaf.flag (W := (a j.1).p.W)
        (((a j.1).route.cut (node j.1) (color j.1)).active) j.2]) := by
  let X := Σ i, (a i).p.W.X
  have t := Fast.refl h.words.1
  have c := (h.siteShade hN).eq (t.fst.trans (hC.reindex (fun j : X => j.1)))
  refine (h.data.active.and c).congr fun j => ?_
  congr 1
  apply Bool.eq_iff_iff.mpr
  rw [Bool.and_eq_true,flag_mem,flag_mem,decide_eq_true_eq]
  simp [Function.comp_apply,Route.cut_active,part]


include h hN in
theorem cutWords {color : ι → Bool} (_hc : Fast (fee a) x (fun i => [color i])) :
    Fast (fun j : Σ i, (a i).p.W.X => fee a j.1)
      (fun j => pair (x j.1) (pos (a j.1).p.ex j.2))
      (fun j => Kernel.word (((a j.1).route.cut (node j.1) (color j.1)).word j.2)) := by
  let X := Σ i, (a i).p.W.X
  let π : X → ι := Sigma.fst
  have t := Fast.refl h.words.1
  exact Fast.eraseVec (v := v ∘ π) (k := fun j => node j.1)
    (g := fun j l => [(a j.1).route.word j.2 l]) h.words
    (t.fst.trans (h.cutAxes.reindex π)) (t.fst.trans (hN.reindex π))

end
end Sudoku.Frontier.Offset.Runner.View
