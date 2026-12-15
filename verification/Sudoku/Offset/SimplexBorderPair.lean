import Sudoku.Offset.SimplexBorder
import Sudoku.Offset.SimplexColorPair

/-! Joining the auxiliary indices from a border to those inherited from above.
The original positions keep their type throughout the expansion. -/
namespace Sudoku.Frontier.SimplexBorderPair
open Finset Matrix SimplexBlockSplit
variable {I A D K : Type*} [CommRing K]
variable (M : Matrix (I ⊕ A) (I ⊕ A) K)
         (U : Matrix (I ⊕ A) D K) (V : Matrix D (I ⊕ A) K)

def extend (s : Finset D) : Matrix (I ⊕ (A ⊕ ↥s)) (I ⊕ (A ⊕ ↥s)) K :=
  let e := (Equiv.sumAssoc I A ↥s).symm
  (SimplexBorder.border M U V s).submatrix e e

theorem extend_original (s : Finset D) (i j : I) :
    extend M U V s (.inl i) (.inl j) = M (.inl i) (.inl j) := rfl

theorem extend_cross (s : Finset D) (c : I → Bool)
    (h : ∀ i j, c i ≠ c j → M (.inl i) (.inl j) = 0)
    (i j : I) (e : c i ≠ c j) :
    extend M U V s (.inl i) (.inl j) = 0 :=
  h i j e

/-- Row dependence is unchanged by appending the new border. -/
theorem extend_agree (s : Finset D) (N : Matrix (I ⊕ A) (I ⊕ A) K)
    (U' : Matrix (I ⊕ A) D K) (i : I ⊕ A)
    (hm : M i = N i) (hu : U i = U' i) :
    extend M U V s ((Equiv.sumAssoc I A ↥s) (.inl i)) =
      extend N U' V s ((Equiv.sumAssoc I A ↥s) (.inl i)) := by
  funext j
  simp only [extend, submatrix_apply, Equiv.symm_apply_apply]
  cases j with
  | inl j => exact congrFun hm (.inl j)
  | inr j =>
    cases j with
    | inl j => exact congrFun hm (.inr j)
    | inr j => exact congrFun hu j.val


open SimplexColorPair

variable [Fintype A]

theorem branch_original (s : Finset D) (c : I → Bool) (p : Pair (A ⊕ ↥s)) (e : p.Match)
    (b : Bool) (i j : Fiber c b) :
    p.branch (extend M U V s) c e b (.inl i) (.inl j) = M (.inl i.val) (.inl j.val) := by
  change (if c i.val = c j.val then extend M U V s (.inl i.val) (.inl j.val) else 0) = _
  exact ite_eq_left (i.property.trans j.property.symm)

theorem branch_agree (s : Finset D) (c : I → Bool) (p : Pair (A ⊕ ↥s)) (e : p.Match)
    (b : Bool) (N : Matrix (I ⊕ A) (I ⊕ A) K) (U' : Matrix (I ⊕ A) D K)
    (hm : ∀ i, c i = b → M (.inl i) = N (.inl i))
    (hu : ∀ i, c i = b → U (.inl i) = U' (.inl i))
    (hm' : ∀ a, M (.inr a) = N (.inr a))
    (hu' : ∀ a, U (.inr a) = U' (.inr a)) :
    p.branch (extend M U V s) c e b = p.branch (extend N U' V s) c e b := by
  have rowEq (i : I ⊕ (A ⊕ ↥s)) (hc : color c p.1.1 i = b) :
      extend M U V s i = extend N U' V s i := by
    cases i with
    | inl i => exact extend_agree M U V s N U' (.inl i) (hm i hc) (hu i hc)
    | inr a =>
      cases a with
      | inl a => exact extend_agree M U V s N U' (.inr a) (hm' a) (hu' a)
      | inr d =>
        funext j
        rcases j with j | (a|t) <;> rfl
  have hb (i j : I ⊕ (A ⊕ ↥s)) (hc : color c p.1.1 i = b) :
      SimplexColorExpand.block (extend M U V s) c p.1.1 p.1.2 i j =
      SimplexColorExpand.block (extend N U' V s) c p.1.1 p.1.2 i j := by
    have eq := congrFun (rowEq i hc) j
    cases i <;> cases j <;> simp only [SimplexColorExpand.block, Matrix.of_apply, eq]
  ext i j
  exact hb _ _ (row_color c p.1.1 b i)

variable [Fintype I] [DecidableEq I] [DecidableEq A] [DecidableEq D]

theorem extend_det (s : Finset D) :
    (extend M U V s).det = (SimplexBorder.border M U V s).det :=
  det_submatrix_equiv_self _ _

variable [Fintype D]

theorem truncate (ε : K) (H : ℕ) (cost : D → ℕ)
    (nil : ε ^ H = 0) (div : ∀ i d, ε ^ cost d ∣ U i d) :
    (M + U * V).det =
      ∑ s ∈ univ.filter (fun s : Finset D => (∑ d ∈ s, cost d) < H), (extend M U V s).det := by
  rw [SimplexBorder.truncated M U V ε H cost nil div]
  exact sum_congr rfl fun s _ => (extend_det M U V s).symm

open SimplexColorPair

theorem eq_sum_with (ε : K) (H : ℕ) (cost : D → ℕ)
    (nil : ε ^ H = 0) (div : ∀ i d, ε ^ cost d ∣ U i d)
    (c : I → Bool) (h : ∀ i j, c i ≠ c j → M (.inl i) (.inl j) = 0)
    (e : ∀ s : Finset D, ∀ p : Pair (A ⊕ ↥s), p.Match) :
    (M + U * V).det =
      ∑ s ∈ univ.filter (fun s : Finset D => (∑ d ∈ s, cost d) < H),
        ∑ p : Pair (A ⊕ ↥s), sign K c p.1.1 p.1.2 (e s p) *
          (p.branch (extend M U V s) c (e s p) false).det *
          (p.branch (extend M U V s) c (e s p) true).det := by
  rw [truncate M U V ε H cost nil div]
  exact sum_congr rfl fun s _ => SimplexColorPair.eq_sum_with _ c (extend_cross M U V s c h) (e s)

theorem eq_sum (ε : K) (H : ℕ) (cost : D → ℕ)
    (nil : ε ^ H = 0) (div : ∀ i d, ε ^ cost d ∣ U i d)
    (c : I → Bool) (h : ∀ i j, c i ≠ c j → M (.inl i) (.inl j) = 0) :
    (M + U * V).det =
      ∑ s ∈ univ.filter (fun s : Finset D => (∑ d ∈ s, cost d) < H),
        ∑ p : Pair (A ⊕ ↥s), sign K c p.1.1 p.1.2 p.e *
          (p.side (extend M U V s) c false).det *
          (p.side (extend M U V s) c true).det :=
  eq_sum_with M U V ε H cost nil div c h (fun _ => Pair.e)

end Sudoku.Frontier.SimplexBorderPair
