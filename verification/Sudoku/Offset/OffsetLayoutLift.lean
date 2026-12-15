import Sudoku.Offset.OffsetLayoutData
import Sudoku.Offset.OffsetLayoutOwnerFull
import Sudoku.Offset.OffsetLayoutFacts
import Sudoku.Offset.OffsetLayoutPacket

/-! Change from arithmetic bin coordinates to the actual word and shell
indices used by the determinant. All load and quota tests are preserved. -/
namespace Sudoku.Frontier.Offset.Layout
open Finset SimplexOffset SimplexOffsetBits SimplexOffsetDegrees SimplexOffsetExtend
open SimplexOffsetBoard InputIndices
open Kernel (wordEquiv)
open scoped Classical
noncomputable section
variable {A : Type} [DecidableEq A] {b p u K D d : ℕ} {E : Finset (Candidate b)}

abbrev Places (b p K D : ℕ) := (Fin (b^4) ⊕ Fin p) ≃ Fin (K^2) × Fin D

def bin (g : Fin K ≃ Word u × A) : Fin (K^2) ≃ (Word u × A) × Fin K :=
  ((finCongr (sq K)).trans finProdFinEquiv.symm).trans (Equiv.prodCongr g (Equiv.refl _))

def cells (e : Places b p K D) (g : Fin K ≃ Word u × A) :
    Rows b p ≃ Slot A u K D :=
  ((Equiv.sumCongr (cellEquiv b) (Equiv.refl _)).trans e).trans
    (Equiv.prodCongr (bin g) (Equiv.refl _))

abbrev sources (E : Finset (Candidate b)) (a : Fin p → Fin (2^u)) :=
  augment (owners E (Word u)) (wordEquiv u ∘ a)

variable (e : Places b p K D) (a : Fin p → Fin (2^u)) (g : Fin K ≃ Word u × A)

theorem placed (few : ∀ y k, (univ.filter fun t => y ∈ ids E u t ∧
      (e (.inl t)).1 = k).card ≤ d^2*(D/2^u+1))
    (cap : ∀ y k, (univ.filter fun j => a j = y ∧ (e (.inr j)).1 = k).card ≤ D/2^u+1+b^3)
    (space : b^3 ≤ D/2^u) (x : Word u) (z : (Word u × A) × Fin K) :
    (univ.filter fun t => x ∈ sources E a t ∧ (cells e g t).1 = z).card ≤
      (d^2+2)*(D/2^u+1) := by
  rw [sources, augmented_count]
  let y := (wordEquiv u).symm x
  let k := (bin g).symm z
  have real := few y k
  have dummy := cap y k
  refine (Nat.add_le_add ((byEquiv (cellEquiv b) _ _ ?_).le.trans real)
    ((byEquiv (Equiv.refl (Fin p)) _ _ ?_).le.trans dummy)).trans ?_
  · intro t
    simp only [mem_ids,y,k,Equiv.apply_symm_apply,Equiv.symm_apply_apply,Equiv.eq_symm_apply]
    rfl
  · intro t
    simp only [Function.comp_apply,y,k,Equiv.refl_apply,Equiv.eq_symm_apply]
    rfl
  · rw [Nat.add_mul]
    omega

theorem ownerBalance (U : ℕ) (count : ∀ y, (univ.filter fun j => a j = y).card = quota b U y)
    (eq : ∀ x : Word u, rowCount b x + quota b U ((wordEquiv u).symm x) = U) (x : Word u) :
    (univ.filter fun t => owner b a t = x).card = U := by
  have l : (univ.filter fun t => owner b a t = x).card =
      rowCount b x + (univ.filter fun t => a t = (wordEquiv u).symm x).card := by
    rw [rowCount, card_filter,Fintype.sum_sum_type,card_filter,card_filter]
    refine congrArg₂ Nat.add rfl (sum_congr rfl ?_)
    intro t _
    exact if_congr (Equiv.eq_symm_apply (wordEquiv u)).symm rfl rfl
  rw [l,count,eq]

abbrev routed (E : Finset (Candidate b)) (e : Places b p K D) (a : Fin p → Fin (2^u))
    (g : Fin K ≃ Word u × A) {H : ℕ}
    (load : ∀ x z, (univ.filter fun t => x ∈ sources E a t ∧ (cells e g t).1 = z).card ≤ H) :=
  route (idx b p) (owner b a) (sources E a) (cells e g).toEmbedding g.symm.toEmbedding load

theorem routing {H : ℕ}
    (load : ∀ x z, (univ.filter fun t => x ∈ sources E a t ∧ (cells e g t).1 = z).card ≤ H)
    (balance : ∀ x, (univ.filter fun t => owner b a t = x).card = K^2 * D / 2^u) :
    (routed E e a g load).Prepared E := by
  refine ⟨(cells e g).surjective,fun _ => rfl,balance,?_⟩
  intro v hv i
  cases i with
  | inl c => exact hit E _ (c,v c) (hv (by simp))
  | inr t => exact mem_singleton_self _

end
end Sudoku.Frontier.Offset.Layout
