import Sudoku.Offset.OffsetKernelIndex
import Sudoku.Offset.OffsetKernelSlotVec

/-! Arithmetic indexing of a disjoint union. A leading bit identifies
the summand, and the rest is exactly the original encoding. -/
namespace Sudoku.Frontier.Offset.Kernel.Domain
noncomputable section

section Enumeration
variable {α β : Type} [Fintype α] [Fintype β]
    (e : Fin (Fintype.card α) ≃ α) (f : Fin (Fintype.card β) ≃ β)

def sumEnum : Fin (Fintype.card (α ⊕ β)) ≃ (α ⊕ β) :=
  (finCongr Fintype.card_sum).trans (finSumFinEquiv.symm.trans (Equiv.sumCongr e f))

def sumRep (a : α → Bits) (b : β → Bits) : α ⊕ β → Bits
  | .inl y => false :: a y
  | .inr z => true :: b z

theorem sumEnum_left (j : Fin (Fintype.card (α ⊕ β))) (h : j.val < Fintype.card α) :
    sumEnum e f j = .inl (e ⟨j.val,h⟩) := by
  change Equiv.sumCongr e f (finSumFinEquiv.symm
    (Fin.castAdd (Fintype.card β) (⟨j.val,h⟩ : Fin (Fintype.card α)))) = _
  rw [finSumFinEquiv_symm_apply_castAdd]
  rfl

private theorem right_bound (j : Fin (Fintype.card (α ⊕ β))) (h : Fintype.card α ≤ j.val) :
    j.val - Fintype.card α < Fintype.card β := by
  have c : j.val < Fintype.card α + Fintype.card β := j.isLt.trans_eq Fintype.card_sum
  omega

theorem sumEnum_right (j : Fin (Fintype.card (α ⊕ β))) (h : Fintype.card α ≤ j.val) :
    sumEnum e f j = .inr (f ⟨j.val - Fintype.card α, right_bound j h⟩) := by
  let y : Fin (Fintype.card β) := ⟨j.val - Fintype.card α,right_bound j h⟩
  have u : (finCongr Fintype.card_sum) j = Fin.natAdd (Fintype.card α) y :=
    Fin.ext (Nat.add_sub_of_le h).symm
  change Equiv.sumCongr e f (finSumFinEquiv.symm ((finCongr Fintype.card_sum) j)) = _
  rw [u,finSumFinEquiv_symm_apply_natAdd]
  rfl

end Enumeration

variable {ι : Type} {B : ι → ℕ} {x : ι → Bits}
    {A C : ι → Type} [∀ i, Fintype (A i)] [∀ i, Fintype (C i)]

def sum (d : Domain B x A) (e : Domain B x C) : Domain B x (fun i => A i ⊕ C i) where
  rep i := sumRep (d.rep i) (e.rep i)
  inj i := by
    rintro (a|a) (b|b) <;> simp [sumRep,(d.inj i).eq_iff,(e.inj i).eq_iff]
  enum i := sumEnum (d.enum i) (e.enum i)
  card := (d.card.add e.card).congr fun i => by simp
  atIdx := by
    have hc : Fast B x (fun i => unary (Fintype.card (A i ⊕ C i))) :=
      (d.card.add e.card).congr fun i => by simp
    let I := Σ i, Fin (Fintype.card (A i ⊕ C i))
    let π := fun j : I => j.1
    have t := arg hc
    have a := t.fst.trans (d.card.reindex π)
    have b := t.snd.lt a
    apply b.test
    · let L := { j : I // decide (j.2.val < Fintype.card (A j.1)) = true }
      have h (j : L) : j.val.2.val < Fintype.card (A j.val.1) :=
        of_decide_eq_true j.property
      have g := d.atIdx.reindex (fun j : L => ⟨j.val.1,j.val.2.val,h j⟩)
      exact ((Fast.const g.1 [false]).cat g).congr fun j => by
        simp only [Function.comp_apply, sumEnum_left _ _ _ (h j), sumRep]
        rfl
    · let R := { j : I // decide (j.2.val < Fintype.card (A j.1)) = false }
      have h (j : R) : Fintype.card (A j.val.1) ≤ j.val.2.val :=
        Nat.le_of_not_lt (of_decide_eq_false j.property)
      have g := (t.fst.pair (t.snd.sub a)).reindex (fun j : R => j.val)
      have r := g.trans (e.atIdx.reindex
        (fun j : R => ⟨j.val.1,j.val.2.val - Fintype.card (A j.val.1),right_bound j.val.2 (h j)⟩))
      exact ((Fast.const r.1 [true]).cat r).congr fun j => by
        simp only [Function.comp_apply, sumEnum_right _ _ _ (h j), sumRep]
        rfl

end
end Sudoku.Frontier.Offset.Kernel.Domain
