import Sudoku.Offset.SimplexBorderRatio
import Sudoku.Offset.SimplexBorderRun
import Sudoku.Offset.SimplexRateEnum

/-! Traversing the two sets of selected directions and all assignments
of auxiliary colors, including failed assignments. The same subset list
is used for both determinant copies. -/
namespace Sudoku.Frontier.SimplexBorderVisit
open Finset SimplexColorPair SimplexBorderRatio SimplexBorderRun SimplexRate SimplexRateEnum
noncomputable section

variable (A B : Type*) [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
variable {D : Type*} [Fintype D] [DecidableEq D] (H : ℕ) (cost : D → ℕ)

def keep : Finset (Finset D) :=
  univ.filter (fun T : Finset D => (∑ d ∈ T, cost d) < H)

def visits :=
  (run cost univ.toList H).2 +
  ∑ T ∈ keep H cost, ∑ W ∈ keep H cost,
    Fintype.card (Assign (A ⊕ ↥T) × Assign (B ⊕ ↥W))

def balanced :=
  ∑ T ∈ keep H cost, ∑ W ∈ keep H cost,
    Fintype.card (Pair (A ⊕ ↥T) × Pair (B ⊕ ↥W))

def factor (A B D : Type*) [Fintype A] [Fintype B] [Fintype D] (H : ℕ) :=
  Fintype.card D + 1 + (Fintype.card A + H + 1) * (Fintype.card B + H + 1)

private theorem nonemptyPair (X : Type*) [Fintype X] :
    Nonempty (Pair X) := ⟨⟨(fun _ => false, fun _ => false), fun _ => rfl⟩⟩

private theorem sets (hp : 0 < H) :
    (keep H cost).card ≤ balanced A B H cost := by
  have h₀ : ∅ ∈ keep H cost := by simp [keep,hp]
  have hT (T : Finset D) : 1 ≤ ∑ W ∈ keep H cost,
      Fintype.card (Pair (A ⊕ ↥T) × Pair (B ⊕ ↥W)) := by
    refine le_trans ?_ (single_le_sum (fun _ _ => Nat.zero_le _) h₀)
    rw [Fintype.card_prod]
    exact Nat.mul_pos (Fintype.card_pos_iff.mpr (nonemptyPair _))
      (Fintype.card_pos_iff.mpr (nonemptyPair _))
  simpa [balanced] using sum_le_sum (s := keep H cost) (fun i _ => hT i)

theorem budget (hp : 0 < H) (hpos : ∀ d, 0 < cost d) :
    visits A B H cost ≤ factor A B D H * balanced A B H cost := by
  unfold visits factor
  rw [add_mul]
  refine Nat.add_le_add ?_ ?_
  · have h := (nodes cost univ.toList hp).2
    rw [length_toList, card_univ, ← List.toFinset_card_of_nodup (nodup cost (nodup_toList _) _),
      complete] at h
    exact h.trans (Nat.mul_le_mul_left _ (sets A B H cost hp))
  · unfold balanced
    simp only [mul_sum]
    exact sum_le_sum fun T ht => sum_le_sum fun W hw =>
      SimplexBorderRatio.both A B cost hpos H T W (mem_filter.mp ht).2 (mem_filter.mp hw).2

theorem balanced_terms :
    balanced A B H cost =
      ∑ T ∈ keep H cost, ∑ _p : Pair (A ⊕ ↥T),
      ∑ W ∈ keep H cost, ∑ _q : Pair (B ⊕ ↥W), (1:ℕ) := by
  unfold balanced
  refine sum_congr rfl fun T _ => ?_
  conv_rhs => rw [sum_comm]
  simp


/-- Even a scan discarding all unbalanced pairs fits the term fees, if
the local budget covers the explicit polynomial factor per visit. -/
theorem charge (C k N b₀ : ℕ) (E L : ℕ → ℕ) (s price : ℕ)
    (hp : 0 < order C k N s) (hpos : ∀ d, 0 < cost d)
    (fee : price * factor A B D (order C k N s) ≤ 2^b₀) :
    price * visits A B (order C k N s) cost +
      (∑ T ∈ keep (order C k N s) cost, ∑ p : Pair (A ⊕ ↥T),
       ∑ W ∈ keep (order C k N s) cost, ∑ q : Pair (B ⊕ ↥W),
         (child C k N b₀ E L s p q false + child C k N b₀ E L s p q true)) ≤
      work A B C k N b₀ E L s cost := by
  have h := Nat.mul_le_mul_left price (budget A B (order C k N s) cost hp hpos)
  rw [← Nat.mul_assoc] at h
  refine (Nat.add_le_add_right (h.trans (Nat.mul_le_mul_right _ fee)) _).trans ?_
  rw [balanced_terms]
  simp only [keep,mul_sum,mul_one,work,sum_add_distrib,Nat.add_assoc]
  exact le_rfl

end
end Sudoku.Frontier.SimplexBorderVisit
