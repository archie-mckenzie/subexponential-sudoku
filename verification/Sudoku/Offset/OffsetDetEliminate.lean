import Sudoku.Offset.OffsetDetPivot
import Sudoku.Offset.OffsetDetForward

/-! Computation of all pivots with a single fixed loop body.  The number of
iterations is the input dimension. Each state consists of a scalar and a
square of dimension at most the original bound. -/
namespace Sudoku.Frontier.Offset.Scalar
open SimplexJetDet Forward

variable {ι : Type} {B : ι → ℕ} {x : ι → Bits} {n H : ι → ℕ}
  {K : ι → Type} [∀ i, CommRing (K i)]
variable (r : Scalar B x K)

theorem eliminateFast {z : ∀ i, K i} (hz : r.Has z)
    (hh : Fast B x (fun i => unary (H i)))
    (M : ∀ i, Matrix (Fin (n i)) (Fin (n i)) (K i))
    (hn : Fast B x (fun i => unary (n i)))
    (hm : Fast B x (fun i => matBits (r.rep i) (M i))) :
    r.Has (fun i => (eliminate (z i) (H i) (n i) (M i)).1) := by
  let a i := states (z i) (H i) (M i)
  let s i j := pair (r.rep i (a i j).1) (matBits (r.rep i) (a i j).2)
  have h0 : Fast B x (fun i => s i 0) :=
    (r.one.pair hm).congr fun i => by simp only [s,a,states_zero]
  suffices ht : Fast B x (fun i => s i (n i)) from
    ht.fst.congr (fun i => congrArg (r.rep i) (states_end ..))
  apply Fast.iter s hn h0
  let I := Σ i, Fin (n i)
  let π : I → ι := Sigma.fst
  let y := fun j : I => pair (x j.1) (pair (unary j.2.val) (s j.1 j.2.val))
  have hi : Small (B ∘ π) (fun j => (unary j.2.val).length) := by
    simp only [unary_length]
    exact (hn.small.reindex π).mono fun j => j.2.isLt.le
  have hprod : Small (B ∘ π) (fun j => (r.rep j.1 (a j.1 j.2.val).1).length) :=
    r.size.reindex fun j : I => ⟨j.1,(a j.1 j.2.val).1⟩
  have hdim : Small (B ∘ π) (fun j => n j.1 - j.2.val) :=
    (hn.small.reindex π).mono fun _ => Nat.sub_le ..
  have hmat := Small.matBits (r.reindex π) (fun j => (a j.1 j.2.val).2) hdim
  have idy : Fast (B ∘ π) y y := Fast.refl ((hn.1.reindex π).pair (hi.pair (hprod.pair hmat)))
  let p := r.pull π idy.fst
  have hp : p.Has (fun j => (a j.1 j.2.val).1) := idy.snd.snd.fst
  have hz' : p.Has (fun j => z j.1) := idy.fst.trans (hz.reindex π)
  have hh' := idy.fst.trans (hh.reindex π)
  let w := fun j : I => n j.1 - (j.2.val+1)
  have hw : Fast (B ∘ π) y (fun j => unary (w j)) :=
    (idy.fst.trans (hn.reindex π)).sub (idy.snd.fst.add (Fast.const idy.1 (unary 1)))
  choose N he hstep using
    fun j : I => states_step (z j.1) (H j.1) (M j.1) j.2
  have hA : Fast (B ∘ π) y (fun j => matBits (p.rep j) (N j)) :=
    idy.snd.snd.snd.congr fun j =>
      matBits_eq _ (by have hj := j.2.isLt; omega) (he j)
  exact (p.pivotFast hz' hp hh' N hw hA).congr fun j => by
    simp only [s,a,hstep j]
    rfl

end Sudoku.Frontier.Offset.Scalar
