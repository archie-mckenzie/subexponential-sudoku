import Sudoku.Offset.OffsetStoreRouteRead
import Sudoku.Offset.OffsetStoreNested

/-! Each row has its own list of choices. A request can be evaluated on
a pick in which only the local choice differs from the default. -/
namespace Sudoku.Frontier.Offset.Runner
open Store SimplexCall
noncomputable section
attribute [local irreducible] Size.T Plan.code
set_option maxHeartbeats 125000
set_option Elab.async false
variable {ι : Type} {s v : ι → ℕ} {x : ι → Bits} {a : Jobs s v}

private abbrev Val (a : Jobs s v) (i : ι) (j : (a i).I) :=
  (a i).p.W.OptionAt ((a i).route.site j)

private def pkt (a : Jobs s v) (i : ι) (j : (a i).I) (u : Val a i j) :=
  let p := (a i).route.addr (single (a i).p.W ((a i).route.site j) u) j
  pair (packets a i p.1) (Kernel.slot p.2)

private theorem saveChoices (h : View a x) :
    Fast (fee a) x (fun i => nested (a i).ei
      (fun j => (a i).p.eo ((a i).route.site j)) (pkt a i)) := by
  let ψ := fun j : Rows a => (⟨j.1,(a j.1).route.site j.2⟩ : Σ i, (a i).p.W.X)
  have own := h.data.owner
  have c := ((Fast.refl own.1).fst.pair own).trans (h.data.options.reindex ψ)
  refine saveNested (C := Val a) (fun i => (a i).ei)
    (fun i j => (a i).p.eo ((a i).route.site j)) (pkt a) h.data.dim c ?_
  let π := fun j : Ix (Val a) => (⟨j.1, single (a j.1).p.W
    ((a j.1).route.site j.2.1) j.2.2,j.2.1⟩ : ReadsAt a)
  have t := h.request.reindex π
  simp only [Function.comp_def, π, single_apply] at t
  exact t

theorem View.save_routing (h : View a x) : Fast (fee a) x (fun i => (a i).routing) := by
  have w := Store.save (fun i => (a i).p.ex)
    (fun i j => Kernel.word ((a i).route.word j)) h.data.count h.words
  have c := Store.save (fun i => (a i).ei)
    (fun i j => let z := (a i).route.col j
                pair (tags a i z.1) (Kernel.slot z.2)) h.data.dim h.column
  exact w.pair (c.pair (saveChoices h))

end
end Sudoku.Frontier.Offset.Runner
