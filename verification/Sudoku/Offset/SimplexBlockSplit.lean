import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-! Splitting a bordered determinant by the colors of the inherited indices.
The row and column colors agree on the original positions. The permutation
sign depends only on the assignments and bijections of the auxiliary indices. -/
namespace Sudoku.Frontier.SimplexBlockSplit

open Matrix Finset
variable {I A K : Type*}

abbrev Fiber (c : I → Bool) (b : Bool) := {i // c i = b}

def color (c : I → Bool) (r : A → Bool) := Sum.elim c r

def row (c : I → Bool) (r : A → Bool) (b : Bool) :
    Fiber c b ⊕ Fiber r b → I ⊕ A := Sum.map Subtype.val Subtype.val

def col (c : I → Bool) (r s : A → Bool) (e : ∀ b, Fiber r b ≃ Fiber s b) (b : Bool) :
    Fiber c b ⊕ Fiber r b → I ⊕ A := Sum.map Subtype.val (fun z => (e b z).val)

theorem row_color (c : I → Bool) (r : A → Bool) (b : Bool) (i : Fiber c b ⊕ Fiber r b) :
    color c r (row c r b i) = b := by
  cases i with
  | inl i => exact i.property
  | inr i => exact i.property

theorem col_color (c : I → Bool) (r s : A → Bool) (e : ∀ b, Fiber r b ≃ Fiber s b)
    (b : Bool) (i : Fiber c b ⊕ Fiber r b) :
    color c s (col c r s e b i) = b := by
  cases i with
  | inl i => exact i.property
  | inr i => exact (e b i).property

abbrev Sides (c : I → Bool) (r : A → Bool) :=
  (Fiber c false ⊕ Fiber r false) ⊕ (Fiber c true ⊕ Fiber r true)

def separate (c : I → Bool) (r : A → Bool) : Sides c r ≃ I ⊕ A :=
  let arm (b : Bool) : Fiber c b ⊕ Fiber r b ≃ Fiber (color c r) b :=
    (Equiv.subtypeSum (p := fun x => color c r x = b)).symm
  let t : Fiber (color c r) true ≃ {x // ¬ color c r x = false} :=
    Equiv.subtypeEquivRight (fun x => by cases color c r x <;> simp)
  (Equiv.sumCongr (arm false) ((arm true).trans t)).trans
    (Equiv.sumCompl (fun x => color c r x = false))

def separateCol (c : I → Bool) (r s : A → Bool) (e : ∀ b, Fiber r b ≃ Fiber s b) :
    Sides c r ≃ I ⊕ A :=
  let arm (b : Bool) := Equiv.sumCongr (Equiv.refl (Fiber c b)) (e b)
  (Equiv.sumCongr (arm false) (arm true)).trans (separate c s)

def child (c : I → Bool) (r s : A → Bool) (e : ∀ b, Fiber r b ≃ Fiber s b)
    (M : Matrix (I ⊕ A) (I ⊕ A) K) (b : Bool) :
    Matrix (Fiber c b ⊕ Fiber r b) (Fiber c b ⊕ Fiber r b) K :=
  M.submatrix (row c r b) (col c r s e b)

variable [Fintype I] [Fintype A] [DecidableEq I] [DecidableEq A] [CommRing K]

def sign (K : Type*) [CommRing K] (c : I → Bool) (r s : A → Bool)
    (e : ∀ b, Fiber r b ≃ Fiber s b) : K :=
  ((Equiv.Perm.sign ((separateCol c r s e).trans (separate c r).symm) : ℤ) : K)

/-- The determinant separates into two square child determinants. -/
theorem factor (c : I → Bool) (r s : A → Bool) (e : ∀ b, Fiber r b ≃ Fiber s b)
    (M : Matrix (I ⊕ A) (I ⊕ A) K)
    (h : ∀ i j, color c r i ≠ color c s j → M i j = 0) :
    M.det = sign K c r s e * (child c r s e M false).det * (child c r s e M true).det := by
  let B : Matrix (Sides c r) (Sides c r) K :=
    M.submatrix (separate c r) (separateCol c r s e)
  have hB : B = fromBlocks (child c r s e M false) 0 0 (child c r s e M true) := by
    ext i j
    cases i with
    | inl i =>
      cases j with
      | inl j => cases i <;> cases j <;> rfl
      | inr j =>
        have hz := h (row c r false i) (col c r s e true j)
          (by rw [row_color, col_color]; decide)
        cases i <;> cases j <;> exact hz
    | inr i =>
      cases j with
      | inl j =>
        have hz := h (row c r true i) (col c r s e false j)
          (by rw [row_color, col_color]; decide)
        cases i <;> cases j <;> exact hz
      | inr j => cases i <;> cases j <;> rfl
  have back : B.reindex (separate c r) (separateCol c r s e) = M := by
    ext i j
    simp [B]
  calc
    M.det = (B.reindex (separate c r) (separateCol c r s e)).det := congrArg det back.symm
    _ = sign K c r s e * B.det := det_reindex _ _ _
    _ = _ := by rw [hB,det_fromBlocks_zero₂₁,mul_assoc]

/-- Each nonzero term would match the two auxiliary sets in each color. -/
theorem unequal (c : I → Bool) (r s : A → Bool) (M : Matrix (I ⊕ A) (I ⊕ A) K)
    (h : ∀ i j, color c r i ≠ color c s j → M i j = 0)
    (b : Bool) (ne : Fintype.card (Fiber r b) ≠ Fintype.card (Fiber s b)) :
    M.det = 0 := by
  rw [det_apply']
  refine sum_eq_zero fun σ _ => ?_
  by_cases he : ∀ i, color c r (σ i) = color c s i
  · let d : Fiber (color c s) b ≃ Fiber (color c r) b :=
      σ.subtypeEquiv (fun i => by rw [he i])
    let a (v : A → Bool) : Fiber (color c v) b ≃ Fiber c b ⊕ Fiber v b :=
      Equiv.subtypeSum (p := fun x => color c v x = b)
    have hc := Fintype.card_congr (((a s).symm.trans d).trans (a r))
    rw [Fintype.card_sum,Fintype.card_sum] at hc
    exact (ne (Nat.add_left_cancel hc.symm)).elim
  · obtain ⟨i,hi⟩ := not_forall.mp he
    rw [prod_eq_zero (f := fun j => M (σ j) j) (mem_univ i) (h _ _ hi),mul_zero]

end Sudoku.Frontier.SimplexBlockSplit
