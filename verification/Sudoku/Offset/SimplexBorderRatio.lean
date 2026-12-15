import Sudoku.Offset.SimplexColorPair
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! Scanning all two-color assignments and rejecting unmatched pairs
has only linear overhead compared to generating balanced pairs. -/
namespace Sudoku.Frontier.SimplexBorderRatio
open Finset SimplexColorPair SimplexBlockSplit
variable (A : Type*) [Fintype A]

private theorem total (r : A → Bool) :
    Fintype.card (Fiber r false) + Fintype.card (Fiber r true) = Fintype.card A := by
  have h : {a // ¬ r a = false} ≃ Fiber r true :=
    Equiv.subtypeEquivRight fun a => by cases r a <;> simp
  rw [← Fintype.card_congr h, ← Fintype.card_sum]
  exact Fintype.card_congr (Equiv.sumCompl (fun a => r a = false))

private def size (r : A → Bool) : Fin (Fintype.card A + 1) :=
  ⟨Fintype.card (Fiber r false), Nat.lt_succ_of_le ((Nat.le_add_right ..).trans (total A r).le)⟩

private theorem same (r t : A → Bool) (h : size A r = size A t) : Balanced (r,t) := by
  have he : Fintype.card (Fiber r false) = Fintype.card (Fiber t false) :=
    congrArg Fin.val h
  intro b
  cases b
  · exact he
  · have hsum := (total A r).trans (total A t).symm
    rw [he] at hsum
    exact Nat.add_left_cancel hsum

variable [DecidableEq A]

theorem ratio :
    Fintype.card ((A → Bool) × (A → Bool)) ≤ (Fintype.card A + 1) * Fintype.card (Pair A) := by
  let I := Fin (Fintype.card A + 1)
  let F (i : I) := {r : A → Bool // size A r = i}
  let f (i : I) := Fintype.card (F i)
  have count : ∑ i, f i = Fintype.card (A → Bool) := by
    rw [← Fintype.card_sigma]
    exact Fintype.card_congr (Equiv.sigmaFiberEquiv (size A))
  let assign (x : Σ i : I, F i × F i) : Pair A :=
    ⟨(x.2.1.val, x.2.2.val), same A _ _ (x.2.1.property.trans x.2.2.property.symm)⟩
  have inj : Function.Injective assign := by
    rintro ⟨i, a, b⟩ ⟨j,c,d⟩ eq
    have h : a.val = c.val := congrArg (fun p => p.val.1) eq
    have g : b.val = d.val := congrArg (fun p => p.val.2) eq
    have e : i = j := a.property.symm.trans ((congrArg (size A) h).trans c.property)
    subst j
    rw [Subtype.ext h, Subtype.ext g]
  have lower : ∑ i, f i ^ 2 ≤ Fintype.card (Pair A) := by
    simpa [f,sq] using Fintype.card_le_of_injective assign inj
  have cs := sum_mul_sq_le_sq_mul_sq univ (fun _ : I => (1 : ℕ)) f
  rw [Fintype.card_prod, ← sq, ← count]
  refine le_trans ?_ (Nat.mul_le_mul_left _ lower)
  simpa [I] using cs


abbrev Assign (X : Type*) := (X → Bool) × (X → Bool)

private theorem single {D : Type*} [DecidableEq D] (cost : D → ℕ)
    (hpos : ∀ d, 0 < cost d) (H : ℕ) (T : Finset D) (ht : (∑ d ∈ T, cost d) < H) :
    Fintype.card (Assign (A ⊕ ↥T)) ≤
      (Fintype.card A + H + 1) * Fintype.card (Pair (A ⊕ ↥T)) := by
  apply (ratio (A ⊕ ↥T)).trans
  have h : T.card ≤ H := by
    calc
      _ = ∑ _i ∈ T, 1 := by simp
      _ ≤ ∑ i ∈ T, cost i := sum_le_sum fun i _ => hpos i
      _ ≤ H := ht.le
  refine Nat.mul_le_mul_right _ ?_
  rw [Fintype.card_sum,Fintype.card_coe]
  omega

theorem both (B : Type*) [Fintype B] [DecidableEq B] {D : Type*} [DecidableEq D]
    (cost : D → ℕ) (hpos : ∀ d, 0 < cost d) (H : ℕ) (T W : Finset D)
    (ht : (∑ d ∈ T, cost d) < H) (hw : (∑ d ∈ W, cost d) < H) :
    Fintype.card (Assign (A ⊕ ↥T) × Assign (B ⊕ ↥W)) ≤
      (Fintype.card A + H + 1) * (Fintype.card B + H + 1) *
        Fintype.card (Pair (A ⊕ ↥T) × Pair (B ⊕ ↥W)) := by
  rw [Fintype.card_prod]
  conv_rhs => rw [Fintype.card_prod,mul_mul_mul_comm]
  exact Nat.mul_le_mul (single A cost hpos H T ht) (single B cost hpos H W hw)

end Sudoku.Frontier.SimplexBorderRatio
