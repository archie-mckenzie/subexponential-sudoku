import Sudoku.Offset.OffsetLayoutLabel
import Sudoku.Offset.OffsetLayoutTables
import Sudoku.Offset.SimplexOffsetBoard

/-! Owner sets and dummy quotas in the dense arithmetic orders. -/
namespace Sudoku.Frontier.Offset.Layout
open InputIndices Finset SimplexOffsetBits SimplexOffsetDegrees SimplexOffsetBoard
open Kernel (wordEquiv)
open scoped Classical
noncomputable section
variable {b p u K D d : ℕ} {E : Finset (Candidate b)}

def ids (E : Finset (Candidate b)) (u : ℕ) (t : Fin (b^4)) : Finset (Fin (2^u)) :=
  (owners E (Word u) ((cellEquiv b).symm t)).image (wordEquiv u).symm

@[simp] theorem mem_ids {t : Fin (b^4)} {j : Fin (2^u)} :
    j ∈ ids E u t ↔ wordEquiv u j ∈ owners E (Word u) ((cellEquiv b).symm t) := by
  simp only [ids,mem_image]
  exact ⟨fun ⟨a,h,e⟩ => by rw [← e,Equiv.apply_symm_apply]; exact h,
    fun h => ⟨_,h,Equiv.symm_apply_apply ..⟩⟩

theorem fewIds (u : ℕ)
    (deg : ∀ r : Requirement b, (E.filter fun a => r ∈ candidateEdge a).card ≤ d)
    (t : Fin (b^4)) : (ids E u t).card ≤ d :=
  card_image_le.trans (few E _ deg _)

theorem byEquiv {A C : Type} [Fintype A] [Fintype C]
    (e : A ≃ C) (P : A → Prop) (Q : C → Prop) [DecidablePred P] [DecidablePred Q]
    (eq : ∀ t, P t ↔ Q (e t)) :
    (univ.filter P).card = (univ.filter Q).card := by
  rw [card_filter,card_filter,← Equiv.sum_comp e]
  exact sum_congr rfl (fun t _ => if_congr (eq _) rfl rfl)

theorem massIds (small : 2^u ≤ b)
    (deg : ∀ r : Requirement b, (E.filter fun a => r ∈ candidateEdge a).card ≤ d)
    (j : Fin (2^u)) :
    (univ.filter fun t => j ∈ ids E u t).card ≤ 2 * b^4 * d / 2^u := by
  have h := mass E deg (show Fintype.card (Word u) ≤ b by rwa [word_size]) (wordEquiv u j)
  rw [word_size] at h
  exact le_trans (byEquiv (cellEquiv b).symm _ _ (fun _ => mem_ids)).le h

def quota (b U : ℕ) (j : Fin (2^u)) := U - rowCount b (wordEquiv u j)
def base (b U u : ℕ) := U - (b/2^u+1)*b^3

theorem quotaData (total : 2^u ∣ K^2*D)
    (enough : (b/2^u+1)*b^3 ≤ K^2*D/2^u) (size : b^4+p = K^2*D) :
    let U := K^2*D/2^u
    (∑ j : Fin (2^u), quota b U j) = p ∧
    (∀ j : Fin (2^u), base b U u ≤ quota b U j ∧ quota b U j ≤ base b U u + b^3) ∧
    ∀ x : Word u, rowCount b x + quota b U ((wordEquiv u).symm x) = U := by
  intro U
  have eq (x : Word u) : rowCount b x + (U - rowCount b x) = U := by
    have h := (row_bounds b x).2
    rw [word_size] at h
    exact Nat.add_sub_of_le (h.trans enough)
  refine ⟨?_,?_,fun x => by simp [quota,eq]⟩
  · apply Nat.add_left_cancel (n := b^4)
    calc
      _ = ∑ x : Word u, (rowCount b x + (U - rowCount b x)) := by
        rw [sum_add_distrib,row_sum,← Equiv.sum_comp (wordEquiv u) (fun x => U - rowCount b x)]
        rfl
      _ = 2^u * U := by simp [eq]
      _ = b^4 + p := (Nat.mul_div_cancel' total).trans size.symm
  · intro j
    obtain ⟨lo,hi⟩ := row_bounds b (wordEquiv u j)
    rw [word_size] at lo hi
    unfold quota base
    rw [Nat.add_mul,one_mul] at hi ⊢
    omega

end
end Sudoku.Frontier.Offset.Layout
