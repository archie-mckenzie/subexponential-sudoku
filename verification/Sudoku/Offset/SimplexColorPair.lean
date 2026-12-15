import Sudoku.Offset.SimplexColorExpand
import Sudoku.Offset.SimplexBlockSplit
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.BigOperators

/-! A balanced assignment of the two colors to the auxiliary rows and
columns contributes one product of two smaller determinants. -/
namespace Sudoku.Frontier.SimplexColorPair
open Finset Matrix SimplexBlockSplit SimplexColorExpand

variable {K I A : Type*} [CommRing K] [Fintype A]

abbrev Balanced (p : (A → Bool) × (A → Bool)) :=
  ∀ b, Fintype.card (Fiber p.1 b) = Fintype.card (Fiber p.2 b)

abbrev Pair (A : Type*) [Fintype A] :=
  {p : (A → Bool) × (A → Bool) // Balanced p}

abbrev Pair.Match (p : Pair A) := ∀ b, Fiber p.1.1 b ≃ Fiber p.1.2 b

noncomputable def Pair.e (p : Pair A) : p.Match :=
  fun b => Fintype.equivOfCardEq (p.2 b)

def Pair.branch (p : Pair A) (M : Matrix (I ⊕ A) (I ⊕ A) K) (c : I → Bool)
    (e : p.Match) (v : Bool) :=
  child c p.1.1 p.1.2 e (block M c p.1.1 p.1.2) v

noncomputable def Pair.side (p : Pair A) (M : Matrix (I ⊕ A) (I ⊕ A) K) (c : I → Bool)
    (v : Bool) := p.branch M c p.e v

theorem Pair.branch_ll (p : Pair A) (M : Matrix (I ⊕ A) (I ⊕ A) K) (c : I → Bool)
    (e : p.Match) (v : Bool) (i : Fiber c v) (j : Fiber c v) :
    p.branch M c e v (.inl i) (.inl j) =
      M (.inl i.val) (.inl j.val) := by
  simp [Pair.branch, child, SimplexBlockSplit.row, SimplexBlockSplit.col, block, i.property, j.property]

theorem Pair.branch_lr (p : Pair A) (M : Matrix (I ⊕ A) (I ⊕ A) K) (c : I → Bool)
    (e : p.Match) (v : Bool) (i : Fiber c v) (j : Fiber p.1.1 v) :
    p.branch M c e v (.inl i) (.inr j) =
      M (.inl i.val) (.inr (e v j).val) := by
  simp [Pair.branch, child, SimplexBlockSplit.row, SimplexBlockSplit.col, block, i.property, (e v j).property]

theorem Pair.branch_rl (p : Pair A) (M : Matrix (I ⊕ A) (I ⊕ A) K) (c : I → Bool)
    (e : p.Match) (v : Bool) (i : Fiber p.1.1 v) (j : Fiber c v) :
    p.branch M c e v (.inr i) (.inl j) =
      M (.inr i.val) (.inl j.val) := by
  simp [Pair.branch, child, SimplexBlockSplit.row, SimplexBlockSplit.col, block, i.property, j.property]

theorem Pair.branch_rr (p : Pair A) (M : Matrix (I ⊕ A) (I ⊕ A) K) (c : I → Bool)
    (e : p.Match) (v : Bool) (i : Fiber p.1.1 v) (j : Fiber p.1.1 v) :
    p.branch M c e v (.inr i) (.inr j) =
      if v = false then M (.inr i.val) (.inr (e v j).val) else 0 := by
  simp [Pair.branch, child, SimplexBlockSplit.row, SimplexBlockSplit.col, block, i.property, (e v j).property]

theorem Pair.side_ll (p : Pair A) (M : Matrix (I ⊕ A) (I ⊕ A) K) (c : I → Bool)
    (v : Bool) (i : Fiber c v) (j : Fiber c v) :
    p.side M c v (.inl i) (.inl j) =
      M (.inl i.val) (.inl j.val) :=
  p.branch_ll M c p.e v i j

theorem Pair.side_lr (p : Pair A) (M : Matrix (I ⊕ A) (I ⊕ A) K) (c : I → Bool)
    (v : Bool) (i : Fiber c v) (j : Fiber p.1.1 v) :
    p.side M c v (.inl i) (.inr j) =
      M (.inl i.val) (.inr (p.e v j).val) :=
  p.branch_lr M c p.e v i j

theorem Pair.side_rl (p : Pair A) (M : Matrix (I ⊕ A) (I ⊕ A) K) (c : I → Bool)
    (v : Bool) (i : Fiber p.1.1 v) (j : Fiber c v) :
    p.side M c v (.inr i) (.inl j) =
      M (.inr i.val) (.inl j.val) :=
  p.branch_rl M c p.e v i j

theorem Pair.side_rr (p : Pair A) (M : Matrix (I ⊕ A) (I ⊕ A) K) (c : I → Bool)
    (v : Bool) (i : Fiber p.1.1 v) (j : Fiber p.1.1 v) :
    p.side M c v (.inr i) (.inr j) =
      if v = false then M (.inr i.val) (.inr (p.e v j).val) else 0 :=
  p.branch_rr M c p.e v i j

variable [Fintype I] [DecidableEq I] [DecidableEq A]

theorem eq_sum_with (M : Matrix (I ⊕ A) (I ⊕ A) K) (c : I → Bool)
    (h : ∀ i j, c i ≠ c j → M (.inl i) (.inl j) = 0) (e : ∀ p : Pair A, p.Match) :
    M.det = ∑ p : Pair A, sign K c p.1.1 p.1.2 (e p) *
      (p.branch M c (e p) false).det * (p.branch M c (e p) true).det := by
  let f (p : (A → Bool) × (A → Bool)) := (block M c p.1 p.2).det
  calc
    M.det = ∑ p, f p := by rw [expand M c h, Fintype.sum_prod_type]
    _ = ∑ p ∈ univ.filter Balanced, f p := by
      symm
      refine sum_subset (filter_subset _ _) fun p hp hbad => ?_
      have ne : ¬Balanced p := fun hx => hbad (mem_filter.mpr ⟨hp,hx⟩)
      obtain ⟨b,hb⟩ := not_forall.mp ne
      exact unequal c p.1 p.2 _ (fun i j hn => cross M c _ _ hn) b hb
    _ = ∑ p : Pair A, f p.1 := sum_subtype _ (fun _ => by simp) f
    _ = _ := by
      refine sum_congr rfl fun p _ => ?_
      exact factor c p.1.1 p.1.2 (e p) _ (fun i j hn => cross M c _ _ hn)

theorem eq_sum (M : Matrix (I ⊕ A) (I ⊕ A) K) (c : I → Bool)
    (h : ∀ i j, c i ≠ c j → M (.inl i) (.inl j) = 0) :
    M.det = ∑ p : Pair A, sign K c p.1.1 p.1.2 p.e *
      (p.side M c false).det * (p.side M c true).det :=
  eq_sum_with M c h Pair.e

end Sudoku.Frontier.SimplexColorPair
