import Sudoku.Offset.OffsetKernelSlotVec
import Sudoku.Offset.OffsetKernelIndex
import Sudoku.Offset.OffsetWordEquiv

/-! Product indices are stored with the left factor varying fastest.
Their physical codes are pairs of framed representations. -/
namespace Sudoku.Frontier.Offset.Kernel
open SimplexTaperPacket SimplexTaperShellPoly
noncomputable section
variable {ι : Type} {B : ι → ℕ} {x : ι → Bits} {u : ι → ℕ}
    {A C : ι → Type} [∀ i, Fintype (A i)] [∀ i, Fintype (C i)]

theorem atWord (hu : Fast B x (fun i => unary (u i))) (su : Small B (fun i => 2^u i))
    {v : ∀ i, Fin (2^u i)} (hv : Fast B x (fun i => unary (v i).val)) :
    Fast B x (fun i => word (wordEquiv (u i) (v i))) := by
  have d := digits hu (Fast.const hu.1 (unary 2)) (fun _ => by decide) su v hv
  exact Fast.vec _ hu ((d.natEq (Fast.const d.1 (unary 1))).congr fun j => by simp)

def words (hu : Fast B x (fun i => unary (u i))) (su : Small B (fun i => 2^u i)) :
    Domain B x (fun i => Word (u i)) where
  rep _ := word
  inj _ := word_inj
  enum i := (finCongr (show Fintype.card (Word (u i)) = 2^u i by simp [Word])).trans
    (wordEquiv (u i))
  card := ((Fast.const hu.1 (unary 2)).powVar hu su).congr fun i => by simp [Word]
  atIdx := by
    have hc : Fast B x (fun i => unary (Fintype.card (Word (u i)))) :=
      ((Fast.const hu.1 (unary 2)).powVar hu su).congr fun i => by simp [Word]
    let I := Σ i, Fin (Fintype.card (Word (u i)))
    let π := fun j : I => j.1
    have t := arg hc
    let v := fun j : I => Fin.cast (show Fintype.card (Word (u j.1)) = 2^u j.1 by simp [Word]) j.2
    exact atWord (t.fst.trans (hu.reindex π)) (su.reindex π) (v := v) t.snd

theorem rankWord (hu : Fast B x (fun i => unary (u i))) (su : Small B (fun i => 2^u i))
    {w : ∀ i, Word (u i)} (hw : Fast B x (fun i => word (w i))) :
    Fast B x (fun i => unary ((wordEquiv (u i)).symm (w i)).val) :=
  (words hu su).index (z := w) hw

namespace Domain

def productEnum {α β : Type} [Fintype α] [Fintype β]
    (e : Fin (Fintype.card α) ≃ α) (f : Fin (Fintype.card β) ≃ β) :
    Fin (Fintype.card (α × β)) ≃ (α × β) :=
  (finCongr ((Fintype.card_prod _ _).trans (Nat.mul_comm ..))).trans
    (finProdFinEquiv.symm.trans ((Equiv.prodComm ..).trans (Equiv.prodCongr e f)))

def product (d : Domain B x A) (e : Domain B x C) : Domain B x (fun i => A i × C i) where
  rep i z := pair (d.rep i z.1) (e.rep i z.2)
  inj i := by
    intro z z' eq
    exact Prod.ext (d.inj i (pair_inj eq).1) (e.inj i (pair_inj eq).2)
  enum i := productEnum (d.enum i) (e.enum i)
  card := (d.card.mul e.card).congr fun i => by simp
  atIdx := by
    have hc : Fast B x (fun i => unary (Fintype.card (A i × C i))) :=
      (d.card.mul e.card).congr fun i => by simp
    let I := Σ i, Fin (Fintype.card (A i × C i))
    let π := fun j : I => j.1
    have t := arg hc
    have a := t.fst.trans (d.card.reindex π)
    let ix := fun j : I => finProdFinEquiv.symm
      (Fin.cast (show Fintype.card (A j.1 × C j.1) =
        Fintype.card (C j.1) * Fintype.card (A j.1) from (Fintype.card_prod _ _).trans
          (Nat.mul_comm ..)) j.2)
    have u := (t.fst.pair (t.snd.mod a)).trans
      (d.atIdx.reindex fun j : I => ⟨j.1,(ix j).2⟩)
    have v := (t.fst.pair (t.snd.div a)).trans
      (e.atIdx.reindex fun j : I => ⟨j.1,(ix j).1⟩)
    exact u.pair v

def transferEnum {α β : Type} [Fintype α] [Fintype β]
    (e : Fin (Fintype.card α) ≃ α) (f : α ≃ β) :
    Fin (Fintype.card β) ≃ β :=
  (finCongr (Fintype.card_congr f.symm)).trans (e.trans f)

def transport (d : Domain B x A) (e : ∀ i, A i ≃ C i)
    (code : ∀ i, C i → Bits) (he : ∀ i a, code i (e i a) = d.rep i a) :
    Domain B x C where
  rep := code
  inj i := by
    intro c c' eq
    obtain ⟨a,rfl⟩ := (e i).surjective c
    obtain ⟨b,rfl⟩ := (e i).surjective c'
    rw [he,he] at eq
    exact congrArg (e i) (d.inj i eq)
  enum i := transferEnum (d.enum i) (e i)
  card := d.card.congr fun i => congrArg unary (Fintype.card_congr (e i))
  atIdx := by
    let I := Σ i, Fin (Fintype.card (C i))
    let a := fun j : I => Fin.cast (Fintype.card_congr (e j.1).symm) j.2
    exact (d.atIdx.reindex fun j : I => ⟨j.1,a j⟩).congr
      (fun j => (he j.1 (d.enum j.1 (a j))).symm)

end Domain
end
end Sudoku.Frontier.Offset.Kernel
