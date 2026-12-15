import Sudoku.Offset.OffsetViewLocalMatrix
import Sudoku.Offset.OffsetViewLocalFactors
import Sudoku.Offset.OffsetKernel

/-! At a split coordinate the active square and both correction factors
have bit-program queries. They run on the old input, the chosen coordinate,
and the requested row, option and column ranks. -/
namespace Sudoku.Frontier.Offset.Runner.View
open SimplexCall SimplexSize Matrix
noncomputable section
set_option maxHeartbeats 800000

variable {ι : Type} {s v : ι → ℕ} {x : ι → Bits} {a : Next s v} (h : View a x)
  {k : ∀ i, Fin (v i+1)} (hk : Fast (fee a) x (fun i => unary (k i).val))

include hk

private theorem factors {A : ι → Type} [∀ i, Fintype (A i)] (ea : ∀ i, Enum (A i))
    (hA : Fast (fee a) x (fun i => unary (Fintype.card (A i)))) :
    Wing.Factors (h.ring.jet h.precision) (fun i => (a i).p.eo)
      (fun i => (a i).ei) ea h.dirs.enum (fun i => (a i).route.site)
      (fun i z => fromRows ((((a i).specialized (k i)).left (S 64 (a i).p.k)
        (J (a i).p.k) (a i).p.k (k i)).submatrix ((a i).route.addr z) id) 0)
      (fun i => fromCols ((((a i).specialized (k i)).right (S 64 (a i).p.k)
        (J (a i).p.k) (a i).p.k (k i)).submatrix id (a i).route.col) 0) := by
  apply Wing.localFactors _ h.data hA h.dirs.card (fun _ _ _ _ => rfl) (fun _ _ _ => rfl)
  · intro κ f y z u d hy hu hz hd
    have p := (h.specialized (k := k) hk).pull f hy
    exact p.left (n := v ∘ f) (h.shape.pull f hy) (j := fun j => k (f j))
      (hy.trans (hk.reindex f)) (a := fun j => (a (f j)).route.addr (z j) (u j))
      (t := d) (h.readRequest f hy z u hu hz) (h.readDirection f hy d hd)
  · intro κ f y u d hy hu hd
    have p := (h.specialized (k := k) hk).pull f hy
    exact p.right (n := v ∘ f) (h.shape.pull f hy) (j := fun j => k (f j))
      (hy.trans (hk.reindex f)) (t := d) (b := fun j => (a (f j)).route.col (u j))
      (h.readDirection f hy d hd) (h.readColumn f hy u hu)

theorem factorsL :
    Wing.Factors (h.ring.jet h.precision) (fun i => (a i).p.eo)
      (fun i => (a i).ei) (fun i => (a i).ea) h.dirs.enum (fun i => (a i).route.site)
      (fun i => ((a i).factorsL (k i)).U) (fun i => ((a i).factorsL (k i)).V) :=
  h.factors (k := k) hk (fun i => (a i).ea) h.left.border

theorem factorsR :
    Wing.Factors (h.ring.jet h.precision) (fun i => (a i).p.eo)
      (fun i => (a i).ei) (fun i => (a i).ed) h.dirs.enum (fun i => (a i).route.site)
      (fun i => ((a i).factorsR (k i)).U) (fun i => ((a i).factorsR (k i)).V) :=
  h.factors (k := k) hk (fun i => (a i).ed) h.right.border

end
end Sudoku.Frontier.Offset.Runner.View
