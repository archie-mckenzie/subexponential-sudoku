import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic

/-! Number of subsets of bounded cardinality in the bordered determinant expansion. -/
namespace Sudoku.Frontier.SimplexRateChoices
open Finset

def count (n k : ℕ) := ∑ i ∈ range (k+1), n.choose i

theorem cards {I : Type*} [Fintype I] (k : ℕ) :
    Fintype.card {s : Finset I // s.card ≤ k} = count (Fintype.card I) k := by
  classical
  let U : Finset (Finset I) := univ.filter fun s => s.card ≤ k
  have hU : ∀ s ∈ U, s.card ∈ range (k+1) := by simp [U]
  rw [Fintype.card_subtype, show U.card = ∑ _s ∈ U, (1:ℕ) by simp,
    ← sum_fiberwise_of_maps_to (g := card) hU]
  unfold count
  refine sum_congr rfl fun j hj => ?_
  have hj' := Nat.le_of_lt_succ (mem_range.mp hj)
  have h : U.filter (fun s => s.card = j) = (univ : Finset I).powersetCard j := by
    ext s
    simp only [U,mem_filter,mem_univ,true_and,mem_powersetCard,subset_univ]
    exact and_iff_right_of_imp (fun e => e.symm ▸ hj')
  simp [h]

theorem count_le {n k q : ℕ} (h : n ≤ k * 2^q) :
    count n k ≤ 2^((q+2)*k) := by
  let z := (2:ℝ)^q
  have hz : 1 ≤ z := one_le_pow₀ (by norm_num)
  have hp : 0 < z := lt_of_lt_of_le zero_lt_one hz
  have hn : (n : ℝ) * z⁻¹ ≤ k := by
    rw [← div_eq_mul_inv, div_le_iff₀ hp]
    unfold z
    exact_mod_cast h
  let f (i : ℕ) := (z⁻¹)^i * n.choose i
  have more : ∑ i ∈ range (k+1), f i ≤ ∑ i ∈ range (n+1), f i := by
    rcases le_total k n with e | e
    · exact sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) (fun i _ _ => by
        unfold f; positivity)
    · refine le_of_eq (sum_subset (range_mono (by omega)) ?_).symm
      intro i _ hi
      have hni : n < i := by simp only [mem_range] at hi; omega
      simp [f,Nat.choose_eq_zero_of_lt hni]
  have tilted : ∑ i ∈ range (k+1), f i ≤ (4:ℝ)^k := by
    refine more.trans ?_
    calc
      _ = (z⁻¹ + 1)^n := by simp [add_pow, f]
      _ ≤ (Real.exp z⁻¹)^n :=
        pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp _) _
      _ = Real.exp (n*z⁻¹) := (Real.exp_nat_mul _ _).symm
      _ ≤ Real.exp k := Real.exp_le_exp.mpr hn
      _ = (Real.exp 1)^k := by rw [← Real.exp_nat_mul, mul_one]
      _ ≤ _ := pow_le_pow_left₀ (Real.exp_pos _).le
        (by linarith [Real.exp_one_lt_three]) _
  have hreal : (count n k : ℝ) ≤ (2:ℝ)^((q+2)*k) := by
    calc
      _ ≤ z^k * (∑ i ∈ range (k+1), f i) := by
        unfold count
        rw [Nat.cast_sum,mul_sum]
        refine sum_le_sum fun i hi => ?_
        have hi' := Nat.le_of_lt_succ (mem_range.mp hi)
        unfold f
        rw [← mul_assoc, inv_pow, ← div_eq_mul_inv]
        exact le_mul_of_one_le_left (Nat.cast_nonneg _)
          ((one_le_div (by positivity)).2 (pow_le_pow_right₀ hz hi'))
      _ ≤ z^k * 4^k := mul_le_mul_of_nonneg_left tilted (by positivity)
      _ = _ := by rw [pow_mul, pow_add, mul_pow]; norm_num [z]
  exact_mod_cast hreal


theorem count_mono {n n' k k' : ℕ} (hn : n ≤ n') (hk : k ≤ k') :
    count n k ≤ count n' k' := by
  exact (sum_le_sum (s := range (k+1)) fun i _ => Nat.choose_le_choose i hn).trans
    (sum_le_sum_of_subset (range_mono (by omega)))

theorem weight_sum {E L : Type*} (R : ℕ) (s : Finset (E ⊕ L)) :
    (∑ i ∈ s, Sum.elim (fun _ => 1) (fun _ => R) i) =
      s.toLeft.card + s.toRight.card * R := by
  rw [sum_sum_eq_sum_toLeft_add_sum_toRight]
  simp

theorem weighted {E L : Type*} [Fintype E] [Fintype L] (H R : ℕ) (hr : 0 < R) :
    Fintype.card {s : Finset (E ⊕ L) //
      (∑ i ∈ s, Sum.elim (fun _ => 1) (fun _ => R) i) < H} ≤
      count (Fintype.card E) H * count (Fintype.card L) (H/R) := by
  let pair : {s : Finset (E ⊕ L) //
      (∑ i ∈ s, Sum.elim (fun _ => 1) (fun _ => R) i) < H} →
      {s : Finset E // s.card ≤ H} × {s : Finset L // s.card ≤ H/R} := fun s => by
    have h := s.property
    rw [weight_sum] at h
    exact (⟨s.val.toLeft, by omega⟩, ⟨s.val.toRight, (Nat.le_div_iff_mul_le hr).2 (by omega)⟩)
  have inj : Function.Injective pair := by
    intro s t e
    have l : s.val.toLeft = t.val.toLeft := congrArg (fun p => p.1.val) e
    have r : s.val.toRight = t.val.toRight := congrArg (fun p => p.2.val) e
    apply Subtype.ext
    exact (toLeft_disjSum_toRight (u := s.val)).symm.trans (by rw [l,r,toLeft_disjSum_toRight])
  simpa only [Fintype.card_prod, cards] using Fintype.card_le_of_injective pair inj

theorem general {I : Type*} [Fintype I] (H R E L : ℕ) (hr : 0 < R) (cost : I → ℕ)
    (hpos : ∀ i, 0 < cost i) (e : (univ.filter fun i => cost i < R).card ≤ E)
    (l : (univ.filter fun i => R ≤ cost i).card ≤ L) :
    Fintype.card {s : Finset I // (∑ i ∈ s, cost i) < H} ≤
      count E H * count L (H/R) := by
  let A := fun i => cost i < R
  let B := fun i => R ≤ cost i
  let pair : {s : Finset I // (∑ i ∈ s, cost i) < H} →
      {s : Finset (Subtype A) // s.card ≤ H} × {s : Finset (Subtype B) // s.card ≤ H/R} :=
    fun s => by
      refine (⟨s.val.subtype A, ?_⟩, ⟨s.val.subtype B, ?_⟩)
      · rw [card_subtype]
        calc
          _ ≤ s.val.card := card_filter_le _ _
          _ = ∑ _i ∈ s.val, 1 := by simp
          _ ≤ ∑ i ∈ s.val, cost i := sum_le_sum (fun i _ => hpos i)
          _ ≤ H := s.property.le
      · rw [card_subtype, Nat.le_div_iff_mul_le hr]
        calc
          _ = ∑ _i ∈ s.val.filter B, R := by simp
          _ ≤ ∑ i ∈ s.val.filter B, cost i := sum_le_sum (fun _ h => (mem_filter.mp h).2)
          _ ≤ ∑ i ∈ s.val, cost i := sum_le_sum_of_subset (filter_subset _ _)
          _ ≤ H := s.property.le
  have inj : Function.Injective pair := by
    intro s t h
    apply Subtype.ext
    ext i
    rcases lt_or_ge (cost i) R with hi | hi
    · have eq : s.val.subtype A = t.val.subtype A := congrArg (fun p => p.1.val) h
      simpa only [mem_subtype] using Finset.ext_iff.mp eq ⟨i, hi⟩
    · have eq : s.val.subtype B = t.val.subtype B := congrArg (fun p => p.2.val) h
      simpa only [mem_subtype] using Finset.ext_iff.mp eq ⟨i, hi⟩
  refine (Fintype.card_le_of_injective pair inj).trans ?_
  rw [Fintype.card_prod, cards, cards, Fintype.card_subtype, Fintype.card_subtype]
  exact Nat.mul_le_mul (count_mono e le_rfl) (count_mono l le_rfl)

end Sudoku.Frontier.SimplexRateChoices
