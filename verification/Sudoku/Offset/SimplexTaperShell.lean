import Mathlib.Data.Nat.Choose.Bounds
import Sudoku.Offset.SimplexTaperSize

/-! Both boundary layers of the simplex truncated by total degree alone. -/

namespace Sudoku.Frontier.SimplexTaperShell

open Finset SimplexTaperSize
open SimplexTaperRatio (mass)
noncomputable section

/-- Monomials with total degree between S-J and S inclusive. -/
def shell (h S J : ℕ) : Finset (Index h S) :=
  univ.filter fun a => weight a none ≤ J

/-- A fraction at most 2^(-q) of all indices lie on or below
the bottom layer. -/
theorem tail {h S J q : ℕ} (pos : 0 < J) (fit : J ≤ S) (den : S ≤ (J/q)*h) :
    2^q * (layer h S J none).card ≤ mass h S := by
  rw [layer_count _ _ fit]
  have steps : q*(J/q) ≤ J := Nat.mul_div_le _ _
  have en : S-J + q*(J/q) ≤ S := by omega
  exact (SimplexTaperRatio.blocks (pos.trans_le fit) den en).trans
    (SimplexTaperRatio.mono h en)

/-- The top layer has relative size at most 2q/J. The bottom
layer is exponentially small in q even without coordinate caps. -/
theorem counts {h S J q : ℕ} (hq : 1 ≤ q) (pos : 0 < J) (fit : J ≤ S)
    (den : S ≤ (J/q)*h) (lower : J*h ≤ q*(S+h)) :
    mass h S ≤ 2*(shell h S J).card ∧
    (face h S 0 none).card * J ≤ 2*q*(shell h S J).card ∧
    (face h S J none).card * 2^(q-1) ≤ (shell h S J).card := by
  have cost := tail pos fit den
  have kept : mass h S ≤ 2*(shell h S J).card := by
    have sub : univ ⊆ shell h S J ∪ layer h S J none := by
      intro a _
      simp only [shell, layer, mem_union, mem_filter, mem_univ, true_and]
      exact le_total _ _
    have sum := (card_le_card sub).trans (card_union_le _ _)
    rw [card_univ, all_count] at sum
    change mass h S ≤ _ at sum
    have two : 2 ≤ 2^q := by
      simpa only [pow_one] using (Nat.pow_le_pow_right (by decide : 0 < 2) hq)
    have le := (Nat.mul_le_mul_right _ two).trans cost
    omega
  refine ⟨kept, ?_, ?_⟩
  · have ht := face_count (h := h) none 0 (pos.trans_le fit)
    simp only [Nat.sub_zero, zero_add] at ht
    have edge : (face h S 0 none).card * (S+h) = mass h S * h := by
      rw [ht]
      have aux := SimplexTaperRatio.outer h (S-1)
      rw [Nat.sub_add_cancel (pos.trans_le fit)] at aux
      exact aux
    have hh : 0 < h := by
      by_contra! hn
      rw [show h = 0 by omega, Nat.mul_zero] at den
      omega
    apply Nat.le_of_mul_le_mul_right _ hh
    calc
      _ = (face h S 0 none).card * (J*h) := Nat.mul_assoc _ _ _
      _ ≤ (face h S 0 none).card * (q*(S+h)) := Nat.mul_le_mul_left _ lower
      _ = q * ((face h S 0 none).card * (S+h)) := by ring
      _ ≤ q * (2*(shell h S J).card * h) := by
        rw [edge]
        exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ kept)
      _ = _ := by ring
  · have sub : face h S J none ⊆ layer h S J none := fun a ha =>
      mem_filter.mpr ⟨mem_univ _,(mem_filter.mp ha).2.ge⟩
    apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 2)
    calc
      _ = 2^q * (face h S J none).card := by
        rw [Nat.mul_comm (face h S J none).card, ← Nat.mul_assoc,
          ← pow_succ', Nat.sub_add_cancel hq]
      _ ≤ _ := (Nat.mul_le_mul_left _ (card_le_card sub)).trans (cost.trans kept)

/-- With the indicated choice of S, no tail estimates remain
as hypotheses of the theorem. -/
theorem taper {h J q : ℕ} (hq : 1 ≤ q) (hh : 2*q ≤ h) (hJ : q ≤ J) :
    let S := h*(J/q)
    mass h S ≤ 2*(shell h S J).card ∧
    (face h S 0 none).card * J ≤ 2*q*(shell h S J).card ∧
    (face h S J none).card * 2^(q-1) ≤ (shell h S J).card := by
  have low : J < q*(J/q+1) := Nat.lt_mul_div_succ J hq
  have one : 1 ≤ J/q := (Nat.le_div_iff_mul_le hq).mpr (by simpa using hJ)
  have fit : J ≤ h*(J/q) := by
    calc
      _ ≤ q*(J/q+1) := low.le
      _ ≤ q*(2*(J/q)) := Nat.mul_le_mul_left _ (by omega)
      _ = 2*q*(J/q) := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ hh
  refine counts hq (hq.trans hJ) fit (Nat.mul_comm _ _).le ?_
  calc
    J*h ≤ q*(J/q+1)*h := Nat.mul_le_mul_right _ low.le
    _ = q*(h*(J/q)+h) := by ring

/-- Split each exponent into quotient and residue modulo m.
The quotient vector has total degree at most h, even though
individual exponents in the original shell can reach h*m. -/
theorem dimension {h S m J : ℕ} (hm : 0 < m) (fit : S ≤ h*m) :
    (shell h S J).card ≤ (4*m)^h := by
  let x (a : Index h S) := ((coords h S) a).1
  have small (a : Index h S) : ∑ i, x a i / m ≤ h := by
    apply Nat.le_of_mul_le_mul_right _ hm
    rw [Finset.sum_mul]
    exact (sum_le_sum fun i _ => Nat.div_mul_le_self (x a i) m).trans
      (((coords h S) a).2.trans fit)
  let ratio (a : Index h S) : {q : Fin h → ℕ // ∑ i, q i ≤ h} :=
    ⟨fun i => x a i / m, small a⟩
  let f : Index h S → Index h h × (Fin h → Fin m) :=
    fun a => ((coords h h).symm (ratio a), fun i => ⟨x a i % m, Nat.mod_lt _ hm⟩)
  have inj : Function.Injective f := by
    intro a b hab
    have he : ratio a = ratio b := (coords h h).symm.injective (congrArg Prod.fst hab)
    apply (coords h S).injective
    apply Subtype.ext
    funext i
    have hd : x a i / m = x b i / m := congrFun (congrArg Subtype.val he) i
    have hr : x a i % m = x b i % m :=
      congrArg Fin.val (congrFun (congrArg Prod.snd hab) i)
    change x a i = x b i
    rw [← Nat.mod_add_div (x a i) m, hd, hr, Nat.mod_add_div]
  calc
    _ ≤ Fintype.card (Index h S) := card_le_univ _
    _ ≤ _ := Fintype.card_le_of_injective f inj
    _ = (h+h).choose h * m^h := by
      rw [Fintype.card_prod, all_count, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    _ ≤ 2^(h+h) * m^h := Nat.mul_le_mul_right _ (Nat.choose_le_two_pow _ _)
    _ = _ := by rw [← two_mul, pow_mul, show (2:ℕ)^2 = 4 by rfl, mul_pow]

end
end Sudoku.Frontier.SimplexTaperShell
