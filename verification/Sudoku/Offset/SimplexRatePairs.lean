import Sudoku.Offset.SimplexColorPair
import Mathlib

/-! Filtering two independent color assignments down to the balanced
pairs incurs at most a linear factor in the number of auxiliary labels. -/
namespace Sudoku.Frontier.SimplexRatePairs
open Finset SimplexColorPair SimplexBlockSplit
open scoped Classical
noncomputable section

variable {A : Type*} [Fintype A]

def mass (f : A → Bool) : Fin (Fintype.card A+1) :=
  ⟨Fintype.card (Fiber f false), Nat.lt_succ_of_le (Fintype.card_subtype_le (fun x => f x = false))⟩

theorem add (f : A → Bool) :
    Fintype.card (Fiber f false) + Fintype.card (Fiber f true) = Fintype.card A := by
  let e : Fiber f true ≃ {x // ¬ f x = false} :=
    Equiv.subtypeEquivRight (fun x => by cases f x <;> simp)
  rw [Fintype.card_congr e, ← Fintype.card_sum]
  exact Fintype.card_congr (Equiv.sumCompl (fun x => f x = false))

theorem iff_mass (p : (A → Bool) × (A → Bool)) :
    Balanced p ↔ mass p.1 = mass p.2 := by
  refine ⟨fun h => Fin.ext (h false), fun h b => ?_⟩
  have he : Fintype.card (Fiber p.1 false) = Fintype.card (Fiber p.2 false) :=
    congrArg Fin.val h
  cases b
  · exact he
  · have := add p.1
    have := add p.2
    omega

theorem scan (A : Type*) [Fintype A] [DecidableEq A] :
    Fintype.card ((A → Bool) × (A → Bool)) ≤
       (Fintype.card A + 1) * Fintype.card (Pair A) := by
  let f := @mass A _
  let X (i : Fin (Fintype.card A+1)) := (univ : Finset (A → Bool)).filter fun x => f x = i
  have hc : Fintype.card (A → Bool) = ∑ i, (X i).card := by
    rw [← card_univ]
    exact card_eq_sum_card_fiberwise (fun _ _ => mem_univ _)
  have hp : Fintype.card (Pair A) = ∑ i, ((X i).card)^2 := by
    rw [Fintype.card_subtype, card_eq_sum_card_fiberwise
      (f := fun p : (A → Bool) × (A → Bool) => f p.1) (t := univ) (fun _ _ => mem_univ _)]
    refine sum_congr rfl fun i _ => ?_
    rw [sq, ← Finset.card_product]
    congr 1
    ext p
    simp only [X,mem_filter,mem_product,mem_univ,true_and,iff_mass]
    unfold f
    grind
  rw [Fintype.card_prod,hp,hc,← sq]
  have cs := Finset.sum_mul_sq_le_sq_mul_sq univ (fun _ : Fin (Fintype.card A+1) => (1:ℤ))
    (fun i => ((X i).card:ℤ))
  simp only [one_mul,one_pow,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at cs
  exact_mod_cast cs

end
end Sudoku.Frontier.SimplexRatePairs
