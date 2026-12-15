import Sudoku.Offset.OffsetStoreKernelTable
import Sudoku.Offset.OffsetJobSize
import Sudoku.Offset.OffsetJobView

/-! Materialize all packet data, grouping bits and scalar inputs in five
framed arrays. Indexed reads recover the views used by the entry formulas. -/
namespace Sudoku.Frontier.Offset.Runner
open Fintype SimplexSize Store
noncomputable section

namespace Job
variable {s v : ℕ} (a : Job s v)

def kernel : Bits :=
  pair
    (pair (vec v (fun j => unary (a.d.g j).val)) (vec v (fun j => a.rep (a.d.a j))))
    (pair (box a.p.ep fun p => box a.p.ef (fun q => a.rep (a.d.U p q)))
      (pair (box a.p.ep fun p => vec v (fun j => a.rep (a.d.v p j)))
        (box a.p.ep fun p => vec (h a.p.k) (fun j => a.rep (a.d.w p j)))))
end Job

variable {ι : Type} {s v : ι → ℕ} {x : ι → Bits} {a : Jobs s v}

theorem View.save_kernel (z : View a x) : Fast (fee a) x (fun i => (a i).kernel) := by
  have hg := z.kernel.g
  have ha := z.kernel.a
  have hu := z.kernel.U
  have hv := z.kernel.v
  have hw := z.kernel.w
  unfold Kernel.Groups at hg
  unfold Kernel.Values at ha
  rw [z.rep] at ha hu hv hw
  exact (hg.pair ha).pair
    ((save2 (fun i => (a i).p.ep) (fun i => (a i).p.ef)
      (fun i p q => (a i).rep ((a i).d.U p q)) z.countP z.countF hu).pair
      ((save (fun i => (a i).p.ep)
        (fun i p => vec (v i) (fun j => (a i).rep ((a i).d.v p j))) z.countP hv).pair
       (save (fun i => (a i).p.ep)
        (fun i p => vec (h (a i).p.k) (fun j => (a i).rep ((a i).d.w p j))) z.countP hw)))

private theorem pos_inj {A : Type} [Fintype A] (e : Enum A) : Function.Injective (pos e) := by
  intro u v he
  have eq := congrArg List.length he
  simp only [pos, unary_length] at eq
  exact e.symm.injective (Fin.ext eq)

theorem Job.read_kernel (f : Fast (fee a) x (fun i => (a i).kernel))
    (r : Scalar (fee a) x (fun i => (a i).K)) (hr : r.rep = fun i => (a i).rep) :
    Kernel.Inputs r (packets a) (tags a) (fun i => (a i).d) := by
  have b := Job.sizes a
  unfold Job.kernel at f
  refine ⟨fun _ => pos_inj _,fun _ => pos_inj _,f.fst.fst,?_,?_,?_,?_⟩
  · unfold Kernel.Values
    rw [hr]
    exact f.fst.snd
  · rw [hr]
    exact load2 (fun i => (a i).p.ep) (fun i => (a i).p.ef)
      (fun i p q => (a i).rep ((a i).d.U p q)) b.cardP b.cardF f.snd.fst
  · rw [hr]
    exact load (fun i => (a i).p.ep)
      (fun i p => vec (v i) (fun j => (a i).rep ((a i).d.v p j))) b.cardP f.snd.snd.fst
  · rw [hr]
    exact load (fun i => (a i).p.ep)
      (fun i p => vec (h (a i).p.k) (fun j => (a i).rep ((a i).d.w p j))) b.cardP f.snd.snd.snd

theorem Job.small_kernel (a : Jobs s v) : Small (fee a) (fun i => (a i).kernel.length) := by
  have b := Job.sizes a
  let U := fun i p q => (a i).rep ((a i).d.U p q)
  let V := fun i p => vec (v i) (fun j => (a i).rep ((a i).d.v p j))
  let W := fun i p => vec (h (a i).p.k) (fun j => (a i).rep ((a i).d.w p j))
  let P := Σ i, (a i).p.P
  let pi : P → ι := Sigma.fst
  have g : Small (fee a) (fun i => (vec (v i) (fun j => unary ((a i).d.g j).val)).length) := by
    refine Small.vec _ b.v ?_
    simp only [unary_length]
    exact (b.h.reindex (fun j : Σ i, Fin (v i) => j.1)).mono (fun _ => Fin.isLt _ |>.le)
  have c : Small (fee a) (fun i => (vec (v i) (fun j => (a i).rep ((a i).d.a j))).length) :=
    Small.vec _ b.v (b.rep.reindex fun j : Σ i, Fin (v i) => ⟨j.1,(a j.1).d.a j.2⟩)
  have u := boxLen (fun i => (a i).p.ep) (fun i p => box (a i).p.ef (U i p)) b.cardP
    (boxLen (fun j : P => (a j.1).p.ef) (fun j => U j.1 j.2) (b.cardF.reindex pi)
      (b.rep.reindex fun j : Σ p : P, (a p.1).p.F =>
        ⟨j.1.1,(a j.1.1).d.U j.1.2 j.2⟩))
  have m := boxLen (fun i => (a i).p.ep) V b.cardP
    (Small.vec (fun p : P => fun j => (a p.1).rep ((a p.1).d.v p.2 j))
      (b.v.reindex pi) (b.rep.reindex fun j : Σ p : P, Fin (v p.1) =>
        ⟨j.1.1,(a j.1.1).d.v j.1.2 j.2⟩))
  have n := boxLen (fun i => (a i).p.ep) W b.cardP
    (Small.vec (fun p : P => fun j => (a p.1).rep ((a p.1).d.w p.2 j))
      (b.h.reindex pi) (b.rep.reindex fun j : Σ p : P, Fin (h (a p.1).p.k) =>
        ⟨j.1.1,(a j.1.1).d.w j.1.2 j.2⟩))
  exact (g.pair c).pair (u.pair (m.pair n))

end
end Sudoku.Frontier.Offset.Runner
