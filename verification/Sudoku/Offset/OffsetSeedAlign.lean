import Sudoku.Offset.OffsetSeedAlignBase
import Sudoku.Offset.OffsetTest

/-! Evaluation of the aligned root column. Count earlier rows of the same
owner, then split this count into a tag rank and a shell-key rank. -/
namespace Sudoku.Frontier.Offset.Seed.Align
open Finset SimplexTaperPacket
open SimplexTaperShellPoly (Key)
open SimplexTaperPacketNative (column)
open scoped Classical
noncomputable section

variable {ι : Type} {T b u h S J K B H : ι → ℕ} {x : ι → Bits}
    {P : ι → Type} [∀ i, Fintype (P i)] {E : ∀ i, Finset (Candidate (b i))}
    {d : ∀ i, SimplexOffset.Routing (Cell (b i) ⊕ P i)
      (Key (h i) (S i) (J i)) (u i) (K i) (B i) (H i)}
    (prep : ∀ i, (d i).Prepared (E i)) (ei : ∀ i, Leaf.Order (Cell (b i) ⊕ P i))
    (ef : ∀ i, Leaf.Order (Fin (K i) × Fin (B i)))
    (hn : Fast T x (fun i => unary (Fintype.card (Cell (b i) ⊕ P i))))
    (hf : Fast T x (fun i => unary (Fintype.card (Fin (K i) × Fin (B i)))))
    (hh : Fast T x (fun i => unary (h i))) (hS : Fast T x (fun i => unary (S i)))
    (hJ : Fast T x (fun i => unary (J i))) (sh : Small T (fun i => (S i+1)^h i))
    (owner : Fast (fun j : Σ i, Cell (b i) ⊕ P i => T j.1)
      (fun j => pair (x j.1) (unary (Leaf.rank (ei j.1) j.2)))
      (fun j => Kernel.word ((d j.1).owner j.2)))

include hn owner in
theorem fast_position :
    Fast (fun j : Σ i, Cell (b i) ⊕ P i => T j.1)
      (fun j => pair (x j.1) (unary (Leaf.rank (ei j.1) j.2)))
      (fun j => unary (position (prep j.1) (ei j.1) j.2).val) := by
  let I := Σ i, Cell (b i) ⊕ P i
  let π := fun j : I => j.1
  have env := Fast.refl owner.1
  have dim := env.fst.trans (hn.reindex π)
  let C := Σ j : I, Fin (Fintype.card (Cell (b j.1) ⊕ P j.1))
  let π' := fun k : C => k.1
  let row := fun k : C => ei k.1.1 k.2
  have sub := Kernel.arg dim
  have current := sub.fst.trans (owner.reindex π')
  have earlier := sub.snd.lt (sub.fst.trans (env.snd.reindex π'))
  have idx := sub.snd.congr (z := fun k : C => unary (Leaf.rank (ei k.1.1) (row k)))
    (fun k => by simp [Leaf.rank,row])
  have prev := (sub.fst.fst.pair idx).trans (owner.reindex fun k : C => ⟨k.1.1,row k⟩)
  let f := fun j : I => fun k : Fin (Fintype.card (Cell (b j.1) ⊕ P j.1)) =>
    decide ((d j.1).owner (ei j.1 k) = (d j.1).owner j.2) &&
      decide (k.val < Leaf.rank (ei j.1) j.2)
  apply (Fast.countFin f dim (((prev.eq current).and earlier).congr ?_)).congr
  · intro j
    simp only [position_val,Border.prior,f,Bool.and_eq_true,decide_eq_true_eq]
  · intro k
    simp [f,row,π',Kernel.word_inj.eq_iff]

include hn hf hh hS hJ sh owner in
theorem fast_column :
    Fast (fun j : Σ i, Cell (b i) ⊕ P i => T j.1)
      (fun j => pair (x j.1) (unary (Leaf.rank (ei j.1) j.2)))
      (fun j =>
        let z := column (d j.1) (perm (prep j.1) (ei j.1) (ef j.1) j.2)
        pair (unary (Leaf.rank (ef j.1) z.1)) (Kernel.slot z.2)) := by
  let I := Σ i, Cell (b i) ⊕ P i
  let π := fun j : I => j.1
  have env := Fast.refl owner.1
  have pos := fast_position prep ei hn owner
  have dim := env.fst.trans (hf.reindex π)
  let ix := fun j : I => finProdFinEquiv.symm
    (Fin.cast (show Fintype.card ((Fin (K j.1) × Fin (B j.1)) × Key (h j.1) (S j.1) (J j.1)) =
      Fintype.card (Key (h j.1) (S j.1) (J j.1)) * Fintype.card (Fin (K j.1) × Fin (B j.1))
      from (Fintype.card_prod _ _).trans (Nat.mul_comm ..))
      (position (prep j.1) (ei j.1) j.2))
  have key := Kernel.atKey (env.fst.trans (hh.reindex π)) (env.fst.trans (hS.reindex π))
    (env.fst.trans (hJ.reindex π)) (sh.reindex π) (v := fun j => (ix j).1) (pos.div dim)
  apply ((pos.mod dim).pair (owner.pair key)).congr
  intro j
  rw [column_perm]
  change pair (unary (ix j).2.val) _ =
    pair (unary (((ef j.1).symm (ef j.1 (ix j).2)).val)) _
  rw [Equiv.symm_apply_apply]
  rfl

end
end Sudoku.Frontier.Offset.Seed.Align
