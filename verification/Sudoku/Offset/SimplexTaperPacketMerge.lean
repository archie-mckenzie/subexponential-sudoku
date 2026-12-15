import Sudoku.Offset.SimplexTaperPacket

/-! The rectangular packet merger shares every top row across all input
packets. The bottom term uses a separate index for each input packet. -/
namespace Sudoku.Frontier.SimplexTaperPacket

open Finset SimplexTaperSize
open SimplexTaperShellPoly (strip rates)

noncomputable section

variable {u h S J : ℕ} {K P F : Type} [CommRing K]
local notation "B" => Slot u h S J

def slotStrip (u h S J j : ℕ) : Finset (Slot u h S J) :=
  univ ×ˢ strip h S J j

theorem slotStrip_mem (a : B) (j : ℕ) :
    a ∈ slotStrip u h S J j ↔ weight a.2.val none = j := by
  simp [slotStrip,strip]

abbrev TopDir (F : Type) (u h S J : ℕ) := F × ↥(slotStrip u h S J 0)
abbrev BottomDir (P : Type) (u h S J : ℕ) := P × ↥(slotStrip u h S J J)
abbrev EarlyDir (P F : Type) (u h S J : ℕ) :=
  TopDir F u h S J ⊕ BottomDir P u h S J

theorem slot_split (L D V : Matrix B B K)
    (hd : ∀ a b : B, weight a.2.val none ≠ 0 → weight b.2.val none ≠ J → D b a = 0)
    (x y : B) :
    (L * D * V) x y =
      (∑ a ∈ slotStrip u h S J 0, (L * D) x a * V a y) +
      (∑ b ∈ slotStrip u h S J J, L x b *
        ∑ a ∈ (slotStrip u h S J 0)ᶜ, D b a * V a y) := by
  rw [Matrix.mul_apply, ← sum_add_sum_compl (slotStrip u h S J 0)]
  congr 1
  simp only [Matrix.mul_apply, sum_mul, Finset.mul_sum, mul_assoc]
  rw [sum_comm]
  symm
  refine sum_subset (subset_univ _) fun b _ hb => sum_eq_zero fun a ha => ?_
  have nb := mt (slotStrip_mem b J).mpr hb
  have na := mt (slotStrip_mem a 0).mpr (mem_compl.mp ha)
  rw [hd a b na nb, zero_mul, mul_zero]

def earlyLeft [DecidableEq P] (U : Matrix P F K) (L D : P → Matrix B B K)
    (x : P × B) (t : EarlyDir P F u h S J) : K :=
  match t with
  | .inl z => U x.1 z.1 * (L x.1 * D x.1) x.2 z.2.val
  | .inr z => if z.1 = x.1 then L x.1 x.2 z.2.val else 0

def earlyRight [DecidableEq F] (U : Matrix P F K) (D : P → Matrix B B K)
    (V : Matrix B B K) (t : EarlyDir P F u h S J) (y : F × B) : K :=
  match t with
  | .inl z => if z.1 = y.1 then V z.2.val y.2 else 0
  | .inr z => U z.1 y.1 * ∑ a ∈ (slotStrip u h S J 0)ᶜ, D z.1 z.2.val a * V a y.2

theorem merge_factor [Fintype P] [Fintype F] [DecidableEq P] [DecidableEq F]
    (U : Matrix P F K) (L D : P → Matrix B B K) (V : Matrix B B K)
    (hd : ∀ (p : P) (a b : B), weight a.2.val none ≠ 0 → weight b.2.val none ≠ J →
      D p b a = 0)
    (x : P × B) (y : F × B) :
    merge U (fun p => L p * D p * V) x y =
      ∑ t : EarlyDir P F u h S J, earlyLeft U L D x t * earlyRight U D V t y := by
  change U x.1 y.1 * (L x.1 * D x.1 * V) x.2 y.2 = _
  rw [slot_split _ _ _ (hd x.1), mul_add, Fintype.sum_sum_type]
  simp only [Fintype.sum_prod_type, earlyLeft, earlyRight, ite_mul, mul_ite, zero_mul,
    mul_zero, sum_ite_irrel, sum_const_zero, sum_ite_eq', mem_univ, ↓reduceIte]
  congr 1
  · rw [← sum_coe_sort, Finset.mul_sum]
    simp only [mul_assoc]
  · rw [← sum_coe_sort, Finset.mul_sum]
    exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem late_factor {X Y : Type} [Fintype Y] [DecidableEq Y]
    (A : Matrix X Y K) (x : X) (y : Y) :
    A x y = ∑ t : Y, A x t * (1 : Matrix Y Y K) t y := by
  rw [← Matrix.mul_apply, Matrix.mul_one]

theorem direction_rates (P F : Type) [Fintype P] [Fintype F] (u : ℕ)
    {h J q : ℕ} (hq : 1 ≤ q) (hh : 2*q ≤ h) (hJ : q ≤ J) :
    let S := h*(J/q)
    Fintype.card (TopDir F u h S J) * J ≤ 2*q * Fintype.card (F × Slot u h S J) ∧
    Fintype.card (BottomDir P u h S J) * 2^(q-1) ≤ Fintype.card (P × Slot u h S J) := by
  intro s
  obtain ⟨ht,hb,_⟩ := rates hq hh hJ
  have e (j : ℕ) : Fintype.card ↥(slotStrip u h s J j) =
      Fintype.card (Word u) * (strip h s J j).card := by
    rw [Fintype.card_coe,slotStrip,card_product,card_univ]
  unfold TopDir BottomDir
  rw [Fintype.card_prod F ↥(slotStrip u h s J 0), Fintype.card_prod P ↥(slotStrip u h s J J),
      e, e, Fintype.card_prod F (Slot u h s J), Fintype.card_prod P (Slot u h s J),
      Fintype.card_prod (Word u) (SimplexTaperShellPoly.Key h s J)]
  constructor
  · calc
      _ = Fintype.card F * Fintype.card (Word u) * ((strip h s J 0).card * J) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ ht
      _ = _ := by ring
  · calc
      _ = Fintype.card P * Fintype.card (Word u) * ((strip h s J J).card * 2^(q-1)) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ hb
      _ = _ := by ring

theorem early_rate (P F : Type) [Fintype P] [Fintype F] (u : ℕ)
    {h J q : ℕ} (hq : 1 ≤ q) (hh : 2*q ≤ h) (hJ : q ≤ J)
    (hp : Fintype.card P * J ≤ Fintype.card F * 2^(q-1)) :
    let S := h*(J/q)
    Fintype.card (EarlyDir P F u h S J) * J ≤ (2*q+1) * Fintype.card (F × Slot u h S J) := by
  intro s
  obtain ⟨ht,hb⟩ := direction_rates P F u hq hh hJ
  rw [Fintype.card_sum, Nat.add_mul, Nat.add_mul (2*q), one_mul]
  refine Nat.add_le_add ht ?_
  apply Nat.le_of_mul_le_mul_right _ (show 0 < 2^(q-1) by positivity)
  rw [Nat.mul_right_comm]
  calc
    _ ≤ Fintype.card (P × Slot u h s J) * J := Nat.mul_le_mul_right _ hb
    _ = Fintype.card P * J * Fintype.card (Slot u h s J) := by rw [Fintype.card_prod,Nat.mul_right_comm]
    _ ≤ Fintype.card F * 2^(q-1) * Fintype.card (Slot u h s J) := Nat.mul_le_mul_right _ hp
    _ = _ := by rw [Fintype.card_prod F (Slot u h s J),Nat.mul_right_comm]

end
end Sudoku.Frontier.SimplexTaperPacket
