import Sudoku.Offset.OffsetKernelBase
import Sudoku.Offset.OffsetKernelMatrixCtx
import Sudoku.Offset.OffsetScalarOps
import Sudoku.Offset.OffsetTest

/-! Matrix addition, scaling, identity and composition over a variable
finite domain. A product entry only visits the intermediate coordinates.
No execution uses a full powerset or enumerates all paths. -/
namespace Sudoku.Frontier.Offset.Kernel

variable {ι : Type} {B : ι → ℕ} {x : ι → Bits}
    {A K : ι → Type} [∀ i, Fintype (A i)] [∀ i, CommRing (K i)]
    {r : Scalar B x K} {d : Domain B x A}
    {M N : ∀ i, Matrix (A i) (A i) (K i)}

namespace Mat

theorem add (ha : Mat r d M) (hb : Mat r d N) : Mat r d (fun i => M i + N i) := by
  let s := r.pull (fun j : Arguments A => j.1) d.self.fst
  exact s.add (a := fun j => M j.1 j.2.1 j.2.2) (b := fun j => N j.1 j.2.1 j.2.2) ha hb

theorem sub (ha : Mat r d M) (hb : Mat r d N) : Mat r d (fun i => M i - N i) := by
  let s := r.pull (fun j : Arguments A => j.1) d.self.fst
  exact s.sub (a := fun j => M j.1 j.2.1 j.2.2) (b := fun j => N j.1 j.2.1 j.2.2) ha hb

theorem smul {a : ∀ i, K i} (ha : Mat r d M) (hc : r.Has a) :
    Mat r d (fun i => a i • M i) := by
  let s := r.pull (fun j : Arguments A => j.1) d.self.fst
  have t : s.Has (fun j => a j.1) := d.self.fst.trans (hc.reindex (fun j : Arguments A => j.1))
  exact s.mul (b := fun j => M j.1 j.2.1 j.2.2) t ha

theorem one [∀ i, DecidableEq (A i)] (r : Scalar B x K) (d : Domain B x A) :
    Mat r d (fun i => (1 : Matrix (A i) (A i) (K i))) := by
  let s := r.pull (fun j : Arguments A => j.1) d.self.fst
  have q := d.self.snd.fst.eq d.self.snd.snd
  apply (q.cond s.one s.zero).congr
  intro j
  change (if decide (d.rep j.1 j.2.1 = d.rep j.1 j.2.2) then r.rep j.1 1 else r.rep j.1 0) =
    r.rep j.1 ((1 : Matrix (A j.1) (A j.1) (K j.1)) j.2.1 j.2.2)
  simp only [Matrix.one_apply, decide_eq_true_eq, (d.inj j.1).eq_iff]
  split <;> rfl

theorem mul (ha : Mat r d M) (hb : Mat r d N) : Mat r d (fun i => M i * N i) := by
  let s := r.pull (fun j : Arguments A => j.1) d.self.fst
  let n := fun j : Arguments A => Fintype.card (A j.1)
  let f := fun j : Arguments A => fun k : Fin (n j) =>
    M j.1 j.2.1 (d.enum j.1 k) * N j.1 (d.enum j.1 k) j.2.2
  have hn := d.self.fst.trans (d.card.reindex (fun j : Arguments A => j.1))
  have hf : Fast (fun l : Σ j : Arguments A, Fin (n j) => B l.1.1)
      (fun l => pair (operands x d.rep l.1) (unary l.2.val))
      (fun l => r.rep l.1.1 (f l.1 l.2)) := by
    let J := Σ j : Arguments A, Fin (n j)
    let p : J → ι := fun l => l.1.1
    let k : ∀ l : J, A (p l) := fun l => d.enum l.1.1 l.2
    have ix := ctx hn
    have base := ix.fst
    have mid := (base.pair (ctxIdx hn)).trans (d.atIdx.reindex (fun l : J => ⟨p l,l.2⟩))
    let z := r.pull p base
    have a : z.Has (fun l => M (p l) l.1.2.1 (k l)) :=
      (base.pair (ix.snd.fst.pair mid)).trans (ha.reindex (fun l : J => ⟨p l,l.1.2.1,k l⟩))
    have b : z.Has (fun l => N (p l) (k l) l.1.2.2) :=
      (base.pair (mid.pair ix.snd.snd)).trans (hb.reindex (fun l : J => ⟨p l,k l,l.1.2.2⟩))
    exact z.mul a b
  apply (s.sum f hn hf).congr
  intro j
  exact congrArg (r.rep j.1) ((Equiv.sum_comp (d.enum j.1)
    (fun k => M j.1 j.2.1 k * N j.1 k j.2.2)).trans (Matrix.mul_apply ..).symm)

end Mat
end Sudoku.Frontier.Offset.Kernel
