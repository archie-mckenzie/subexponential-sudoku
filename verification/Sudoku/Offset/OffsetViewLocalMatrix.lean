import Sudoku.Offset.OffsetViewLocalBase
import Sudoku.Offset.OffsetViewLocalUpdate
import Sudoku.Offset.OffsetKernelMain

/-! The specialized active square is replaced by the kernel with one
bit omitted. The inherited border is lifted by the ring embedding. -/
namespace Sudoku.Frontier.Offset.Runner.View
open SimplexCall SimplexSize
noncomputable section
set_option maxHeartbeats 800000

variable {ι : Type} {s v : ι → ℕ} {x : ι → Bits} {a : Next s v} (h : View a x)
  {k : ∀ i, Fin (v i+1)} (hk : Fast (fee a) x (fun i => unary (k i).val))

include hk

private theorem localMatrix {A : ι → Type} [∀ i, Fintype (A i)]
    {ea : ∀ i, Enum (A i)}
    {M : ∀ i, Pick (a i).p.W → Matrix ((a i).I ⊕ A i) ((a i).I ⊕ A i) (a i).K}
    (hm : Leaf.MatrixData h.ring (fun i => (a i).p.eo) (fun i => (a i).ei) ea
      (fun i => (a i).route.site) M) :
    Leaf.MatrixData (h.ring.jet h.precision)
      (fun i => (a i).p.eo) (fun i => (a i).ei) ea (fun i => (a i).route.site)
      (fun i => localM (a i).route ((a i).specialized (k i)) (a i).p.k (k i)
        (Hermite.matrixAt (a i).p.modulus (a i).route (a i).d (a i).p.k (a i).H (k i) (M i))) := by
  have same (i : ι) := Hermite.localAt (a i).p.modulus (a i).p.k (a i).H (M i)
    (a i).route (a i).d (k i)
  simp only [same]
  let R (i : ι) (z : Pick (a i).p.W) :=
    (((a i).specialized (k i)).rest (S 64 (a i).p.k) (J (a i).p.k) (a i).p.k
      (k i)).submatrix ((a i).route.addr z) (a i).route.col
  apply Leaf.MatrixData.jetUpdate h.ring hm h.data.dim h.precision R
  intro κ f y z u w hy hu hz hw
  have p := (h.specialized (k := k) hk).pull f hy
  exact p.rest (n := v ∘ f) (h.shape.pull f hy) (j := fun j => k (f j))
    (hy.trans (hk.reindex f)) (a := fun j => (a (f j)).route.addr (z j) (u j))
    (b := fun j => (a (f j)).route.col (w j))
    (h.readRequest f hy z u hu hz) (h.readColumn f hy w hw)

theorem localL :
    Leaf.MatrixData (h.ring.jet h.precision)
      (fun i => (a i).p.eo) (fun i => (a i).ei) (fun i => (a i).ea)
      (fun i => (a i).route.site)
      (fun i => localM (a i).route ((a i).specialized (k i)) (a i).p.k (k i)
        ((a i).leftAt (k i))) :=
  h.localMatrix (k := k) hk h.left

theorem localR :
    Leaf.MatrixData (h.ring.jet h.precision)
      (fun i => (a i).p.eo) (fun i => (a i).ei) (fun i => (a i).ed)
      (fun i => (a i).route.site)
      (fun i => localM (a i).route ((a i).specialized (k i)) (a i).p.k (k i)
        ((a i).rightAt (k i))) :=
  h.localMatrix (k := k) hk h.right

end
end Sudoku.Frontier.Offset.Runner.View
