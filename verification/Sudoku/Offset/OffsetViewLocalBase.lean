import Sudoku.Offset.OffsetViewEval
import Sudoku.Offset.OffsetViewDirs

/-! Specialization leaves the site indices unchanged. The local
matrices can be queried with the new scalar ring using the original
request and column programs. -/
namespace Sudoku.Frontier.Offset.Runner.View
open SimplexCall
noncomputable section

variable {ι κ : Type} {s v : ι → ℕ} {x : ι → Bits} {a : Next s v} (h : View a x)

theorem specialized {k : ∀ i, Fin (v i+1)}
    (hk : Fast (fee a) x (fun i => unary (k i).val)) :
    Kernel.Inputs (h.ring.jet h.precision) (packets a) (tags a)
      (fun i => (a i).specialized (k i)) :=
  h.atKernel (j := k) h.precision hk

theorem liftedData :
    Leaf.Data (h.ring.jet h.precision) (fun i => (a i).p.ex) (fun i => (a i).p.eo)
      (fun i => (a i).ei) (fun i => (a i).route.active)
      (fun i => (a i).route.site) (fun i => (a i).lifted) := by
  refine ⟨h.data.count,h.data.dim,h.data.active,h.data.options,?_,h.data.owner⟩
  let J := Leaf.AskOpt (fun i => (a i).p.W)
  let f : J → ι := Sigma.fst
  have c := Fast.refl h.data.weights.1
  exact (h.ring.pull f c.fst).lift (n := fun j => (a (f j)).H)
    (c.fst.trans (h.precision.reindex f))
    (a := fun j => (a (f j)).t j.2.1 j.2.2) h.data.weights

variable (f : κ → ι) {y : κ → Bits} (hy : Fast (fee a ∘ f) y (x ∘ f))
include h hy

theorem readRequest (z : ∀ j, Pick (a (f j)).p.W) (u : ∀ j, (a (f j)).I)
    (hu : Fast (fee a ∘ f) y (fun j => pos (a (f j)).ei (u j)))
    (hz : Fast (fee a ∘ f) y (fun j => pos
      ((a (f j)).p.eo ((a (f j)).route.site (u j))) (z j ((a (f j)).route.site (u j))))) :
    Fast (fee a ∘ f) y (fun j =>
      let t := (a (f j)).route.addr (z j) (u j)
      pair (packets a (f j) t.1) (Kernel.slot t.2)) :=
  (hy.pair (hu.pair hz)).trans (h.request.reindex fun j => ⟨f j,z j,u j⟩)

theorem readColumn (u : ∀ j, (a (f j)).I)
    (hu : Fast (fee a ∘ f) y (fun j => pos (a (f j)).ei (u j))) :
    Fast (fee a ∘ f) y (fun j =>
      let t := (a (f j)).route.col (u j)
      pair (tags a (f j) t.1) (Kernel.slot t.2)) :=
  (hy.pair hu).trans (h.column.reindex fun j => ⟨f j,u j⟩)

theorem readDirection (u : ∀ j, (a (f j)).Dir)
    (hu : Fast (fee a ∘ f) y (fun j => pos (h.dirs.enum (f j)) (u j))) :
    Fast (fee a ∘ f) y (fun j =>
      Kernel.direction (packets a (f j)) (tags a (f j)) (u j)) := by
  apply ((hy.pair hu).trans (h.dirs.atIdx.reindex
    fun j : κ => ⟨f j,(h.dirs.enum (f j)).symm (u j)⟩)).congr
  intro j
  change h.dirs.rep (f j) (h.dirs.enum (f j) ((h.dirs.enum (f j)).symm (u j))) =
    h.dirs.rep (f j) (u j)
  rw [Equiv.apply_symm_apply]

end
end Sudoku.Frontier.Offset.Runner.View
