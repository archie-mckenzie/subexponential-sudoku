import Sudoku.Offset.OffsetVec
import Sudoku.Offset.OffsetLeafBase

/-! Bounded indexed storage for single-argument and dependent two-argument
lookups. Every array is materialized in rank order. -/
namespace Sudoku.Frontier.Offset.Runner.Store
open Fintype
noncomputable section

variable {ι : Type} {B : ι → ℕ} {x : ι → Bits} {A : ι → Type} [∀ i, Fintype (A i)]

def box {Z : Type} [Fintype Z] (e : Leaf.Order Z) (f : Z → Bits) : Bits :=
  vec (card Z) (fun k => f (e k))

abbrev key {Z : Type} [Fintype Z] (e : Leaf.Order Z) (j : Z) := unary (Leaf.rank e j)

theorem smallUnary {m : ι → ℕ} (h : Small B m) :
    Small B (fun i => (unary (m i)).length) := by simpa only [unary_length]

variable (e : ∀ i, Leaf.Order (A i)) (f : ∀ i, A i → Bits)

theorem keyLen (hn : Small B (fun i => card (A i))) :
    Small (fun j : Σ i, A i => B j.1) (fun j => (key (e j.1) j.2).length) :=
  smallUnary ((hn.reindex Sigma.fst).mono fun j => ((e j.1).symm j.2).isLt.le)

theorem boxLen (hn : Small B (fun i => card (A i)))
    (hf : Small (fun j : Σ i, A i => B j.1) (fun j => (f j.1 j.2).length)) :
    Small B (fun i => (box (e i) (f i)).length) :=
  Small.vec (fun i j => f i (e i j)) hn
    (hf.reindex (fun j : Σ i, Fin (card (A i)) => ⟨j.1,e j.1 j.2⟩))

theorem save (hn : Fast B x (fun i => unary (card (A i))))
    (hf : Fast (fun j : Σ i, A i => B j.1)
      (fun j => pair (x j.1) (key (e j.1) j.2))
      (fun j => f j.1 j.2)) : Fast B x (fun i => box (e i) (f i)) := by
  apply Fast.vec (fun i j => f i (e i j)) hn
  have h := hf.reindex (fun j : Σ i, Fin (card (A i)) => ⟨j.1,e j.1 j.2⟩)
  simpa only [Function.comp_def,key,Leaf.rank,Equiv.symm_apply_apply] using h

theorem extract (hf : Fast B x (fun i => box (e i) (f i)))
    (j : ∀ i, A i) (hj : Fast B x (fun i => key (e i) (j i))) :
    Fast B x (fun i => f i (j i)) :=
  (Fast.get (n := fun i => card (A i)) (f := fun i k => f i (e i k))
    (j := fun i => (e i).symm (j i)) hf hj).congr (fun i => by rw [Equiv.apply_symm_apply])

theorem load (hn : Small B (fun i => card (A i)))
    (hf : Fast B x (fun i => box (e i) (f i))) :
    Fast (fun j : Σ i, A i => B j.1)
      (fun j => pair (x j.1) (key (e j.1) j.2)) (fun j => f j.1 j.2) := by
  have h := Fast.refl ((hf.1.reindex Sigma.fst).pair (keyLen e hn))
  exact extract (fun j : Σ i, A i => e j.1) (fun j => f j.1)
    (h.fst.trans (hf.reindex Sigma.fst)) (fun j => j.2) h.snd

end
end Sudoku.Frontier.Offset.Runner.Store
