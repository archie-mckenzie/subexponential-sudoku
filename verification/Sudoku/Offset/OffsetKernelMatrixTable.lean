import Sudoku.Offset.OffsetKernelMatrixOps
import Sudoku.Offset.OffsetKernelIndex
import Sudoku.Offset.OffsetDetArray

/-! Convert the entry interface to a materialized matrix array in the
domain's own order. Retrieving an entry needs only two bounded searches
and two array lookups. -/
namespace Sudoku.Frontier.Offset.Kernel.Mat

variable {ι : Type} {B : ι → ℕ} {x : ι → Bits}
    {A K : ι → Type} [∀ i, Fintype (A i)] [∀ i, CommRing (K i)]
    {r : Scalar B x K} {d : Domain B x A}
    {M : ∀ i, Matrix (A i) (A i) (K i)}

def table (r : Scalar B x K) (d : Domain B x A) (i : ι)
    (m : Matrix (A i) (A i) (K i)) :=
  matBits (r.rep i) (m.submatrix (d.enum i) (d.enum i))

theorem toTable (h : Mat r d M) : Fast B x (fun i => table r d i (M i)) := by
  apply Fast.matrix (fun i => (M i).submatrix (d.enum i) (d.enum i)) r.rep d.card
  intro κ f y u v hx hu hv
  have a := (hx.pair hu).trans
    (d.atIdx.reindex (fun j : κ => ⟨f j,u j⟩))
  have b := (hx.pair hv).trans
    (d.atIdx.reindex (fun j : κ => ⟨f j,v j⟩))
  exact (hx.pair (a.pair b)).trans
    (h.reindex (fun j : κ => ⟨f j,d.enum (f j) (u j),d.enum (f j) (v j)⟩))

set_option maxHeartbeats 600000 in
theorem fromTable (h : Fast B x (fun i => table r d i (M i))) : Mat r d M := by
  let π := fun j : Arguments A => j.1
  let t := d.pull π d.self.fst
  have a := t.index (z := fun j => j.2.1) d.self.snd.fst
  have b := t.index (z := fun j => j.2.2) d.self.snd.snd
  let n := fun j : Arguments A => Fintype.card (A j.1)
  let W : ∀ j : Arguments A, Matrix (Fin (n j)) (Fin (n j)) (K j.1) :=
    fun j => (M j.1).submatrix (fun k => d.enum j.1 k) (fun k => d.enum j.1 k)
  have hW : Fast (B ∘ π) (operands x d.rep) (fun j => matBits (r.rep j.1) (W j)) :=
    d.self.fst.trans (h.reindex π)
  have hget := Fast.matGet (K := fun j : Arguments A => K j.1) (n := n) (M := W)
    (e := fun j => r.rep j.1)
    (u := fun j => (d.enum j.1).symm j.2.1)
    (v := fun j => (d.enum j.1).symm j.2.2)
    hW a b
  apply hget.congr
  intro j
  simp [W]

theorem tableSmall (r : Scalar B x K) (d : Domain B x A)
    (M : ∀ i, Matrix (A i) (A i) (K i)) :
    Small B (fun i => (table r d i (M i)).length) :=
  Small.matBits r (fun i => (M i).submatrix (d.enum i) (d.enum i)) d.card.small

end Sudoku.Frontier.Offset.Kernel.Mat
