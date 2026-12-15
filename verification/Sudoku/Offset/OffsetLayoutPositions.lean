import Sudoku.Offset.OffsetLayoutLift

/-! Arithmetic decoding of a bin position into the code and tag fields
used by every packet request. The same pass works on real and dummy rows. -/
namespace Sudoku.Frontier.Offset.Layout
open SimplexOffsetBits InputIndices

variable {ι : Type} {T b p K D u : ι → ℕ} {x : ι → Bits} {A : ι → Type}

private theorem splitPositions {n : ι → ℕ}
    (g : ∀ i, Fin (K i) ≃ Word (u i) × A i)
    (f : ∀ i, Fin (n i) → Fin ((K i)^2) × Fin (D i))
    (hn : Fast T x (fun i => unary (n i))) (hk : Fast T x (fun i => unary (K i)))
    (hf : Fast T x (fun i => vec (n i) (fun j =>
      pair (unary (f i j).1.val) (unary (f i j).2.val)))) :
    Fast T x (fun i => vec (n i) (fun j =>
      let pos := bin (g i) (f i j).1
      pair (unary ((g i).symm pos.1).val) (pair (unary pos.2.val) (unary (f i j).2.val)))) := by
  let I := Σ i, Fin (n i)
  let π : I → ι := Sigma.fst
  apply Fast.vec (fun i j =>
    let pos := bin (g i) (f i j).1
    pair (unary ((g i).symm pos.1).val) (pair (unary pos.2.val) (unary (f i j).2.val))) hn
  have r := row hn
  have get := Fast.get (f := fun j : I => fun k =>
      pair (unary (f j.1 k).1.val) (unary (f j.1 k).2.val))
    (j := fun j : I => j.2) (r.fst.trans (hf.reindex π)) r.snd
  have div := r.fst.trans (hk.reindex π)
  apply ((get.fst.div div).pair ((get.fst.mod div).pair get.snd)).congr
  intro j
  simp only [bin,Equiv.trans_apply,Equiv.prodCongr_apply,Prod.map_fst,Prod.map_snd,Equiv.symm_apply_apply,Equiv.refl_apply]
  rfl

theorem positions (e : ∀ i, Places (b i) (p i) (K i) (D i))
    (g : ∀ i, Fin (K i) ≃ Word (u i) × A i)
    (hb : Fast T x (fun i => unary (b i))) (hp : Fast T x (fun i => unary (p i)))
    (hk : Fast T x (fun i => unary (K i)))
    (hr : Fast T x (fun i => vec (b i^4) (fun j =>
      pair (unary (e i (.inl j)).1.val) (unary (e i (.inl j)).2.val))))
    (hd : Fast T x (fun i => vec (p i) (fun j =>
      pair (unary (e i (.inr j)).1.val) (unary (e i (.inr j)).2.val)))) :
    Fast T x (fun i => vec (b i^4+p i) (fun j =>
      let f := cells (e i) (g i) ((idx (b i) (p i)).symm j)
      pair (unary ((g i).symm f.1.1).val) (pair (unary f.1.2.val) (unary f.2.val)))) := by
  apply join (fun i j =>
    let f := cells (e i) (g i) j
    pair (unary ((g i).symm f.1.1).val) (pair (unary f.1.2.val) (unary f.2.val)))
  · apply (splitPositions g (fun i j => e i (.inl j)) (hb.pow 4) hk hr).congr
    intro i
    simp [cells]
  · exact splitPositions g (fun i j => e i (.inr j)) hp hk hd

end Sudoku.Frontier.Offset.Layout
