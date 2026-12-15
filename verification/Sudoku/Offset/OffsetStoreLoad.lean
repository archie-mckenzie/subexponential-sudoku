import Sudoku.Offset.OffsetStoreHeader
import Sudoku.Offset.OffsetStoreData
import Sudoku.Offset.OffsetStoreRouteRead
import Sudoku.Offset.OffsetStoreKernel
import Sudoku.Offset.OffsetStoreMatrix
import Sudoku.Offset.OffsetJobScalar

/-! A complete message for recursive calls. A sender needs only local
queries in the current context. A receiver reconstructs those queries
using the message as its only argument. -/
namespace Sudoku.Frontier.Offset.Runner
noncomputable section
attribute [local irreducible] Size.T Plan.code
set_option Elab.async false
set_option maxHeartbeats 180000
variable {ι : Type} {s v : ι → ℕ} {x : ι → Bits}

def Job.arg {s v : ℕ} (a : Job s v) : Bits :=
  pair (pair a.header a.sites) (pair (pair a.routing a.kernel) a.matrix)

theorem Job.small_arg (a : Jobs s v) : Small (fee a) (fun i => (a i).arg.length) :=
  ((small_header a).pair (small_sites a)).pair
    (((small_routing a).pair (small_kernel a)).pair (small_matrix a))

/-- Reconstruct every field from a single framed argument. The scalar
operations use the dimensions in the header, including every ancestor
precision. The logical job indices do not appear in the compiled program. -/
def View.ofArg {a : Jobs s v} (f : Fast (fee a) x (fun i => (a i).arg)) : View a x := by
  unfold Job.arg at f
  have h := f.fst.fst
  unfold Job.header at h
  let r := Job.scalar a h.fst.fst.fst h.fst.fst.snd h.snd.fst.fst h.snd.fst.snd
  have e : r.rep = fun i => (a i).rep := rfl
  have mat := Job.read_matrix (a := a) f.snd.snd r e
  have rout := Job.read_routing (a := a) f.snd.fst.fst
  exact {
    ring := r
    rep := e
    side := h.fst.fst.fst
    modIndex := h.fst.fst.snd
    remaining := h.fst.snd.fst
    axes := h.fst.snd.snd
    len := h.snd.fst.fst
    levels := h.snd.fst.snd
    countP := h.snd.snd.fst
    countF := h.snd.snd.snd
    kernel := Job.read_kernel (a := a) f.snd.fst.snd r e
    data := Job.read_sites (a := a) f.fst.snd r e
    left := mat.1
    right := mat.2
    words := rout.1
    column := rout.2.1
    request := rout.2.2
  }

def View.load (a : Jobs s v) : View a (fun i => (a i).arg) :=
  View.ofArg (a := a) (Fast.refl (Job.small_arg a))

end
end Sudoku.Frontier.Offset.Runner
