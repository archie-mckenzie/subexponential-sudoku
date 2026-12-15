import Sudoku.Offset.SharedColumnModes
import Sudoku.Offset.SparseWalshPacketGap
import Mathlib.LinearAlgebra.Matrix.Polynomial

/-! Polynomial degrees in the simplex conjugation. The coefficient ring may
contain truncated interpolation parameters from ancestor splits. -/
namespace Sudoku.Frontier.SimplexTaperDegree
open Matrix Finset Polynomial
noncomputable section

variable {I K : Type} [CommRing K]

/-- The column is the input and the row is the output. A polynomial entry
can use one unit of degree per unit of weight gained, plus a fixed budget. -/
def Fits (weight : I → ℕ) (budget : ℕ) (A : Matrix I I K[X]) : Prop :=
  ∀ i j, A i j ≠ 0 → (A i j).natDegree + weight j ≤ weight i + budget

theorem Fits.add {w : I → ℕ} {b : ℕ} {A B : Matrix I I K[X]}
    (hA : Fits w b A) (hB : Fits w b B) : Fits w b (A+B) := by
  intro i j h
  rw [Matrix.add_apply] at h ⊢
  by_cases ha : A i j = 0
  · rw [ha, zero_add] at h ⊢
    exact hB _ _ h
  by_cases hb : B i j = 0
  · rw [hb, add_zero]
    exact hA _ _ ha
  have da := hA i j ha
  have db := hB i j hb
  have := natDegree_add_le (A i j) (B i j)
  omega

theorem Fits.mul [Fintype I] {w : I → ℕ} {a b : ℕ} {A B : Matrix I I K[X]}
    (hA : Fits w a A) (hB : Fits w b B) : Fits w (a+b) (A*B) := by
  intro i j h
  rw [Matrix.mul_apply] at h ⊢
  have step (k : I) (hk : A i k * B k j ≠ 0) :
      (A i k * B k j).natDegree + w j ≤ w i + (a+b) := by
    have da := hA i k (left_ne_zero_of_mul hk)
    have db := hB k j (right_ne_zero_of_mul hk)
    have := natDegree_mul_le (p := A i k) (q := B k j)
    omega
  obtain ⟨k, _, hk⟩ := exists_ne_zero_of_sum_ne_zero h
  have upper := step k hk
  have bound : (∑ k, A i k * B k j).natDegree ≤ w i + (a+b) - w j := by
    refine natDegree_sum_le_of_forall_le _ _ fun l _ => ?_
    by_cases hl : A i l * B l j = 0
    · simp [hl]
    have := step l hl
    omega
  omega

theorem Fits.one [DecidableEq I] (w : I → ℕ) : Fits w 0 (1 : Matrix I I K[X]) := by
  intro i j h
  rw [Matrix.one_apply] at h ⊢
  split <;> simp_all

theorem Fits.prod [Fintype I] [DecidableEq I] {w : I → ℕ}
    (factors : List (Matrix I I K[X])) (h : ∀ F ∈ factors, Fits w 0 F) :
    Fits w 0 factors.prod := by
  induction factors with
  | nil => exact Fits.one _
  | cons F fs ih =>
    rw [List.prod_cons]
    exact (h F (by simp)).mul (ih (fun G hg => h G (by simp [hg])))

/-- Each factor of the gauge and of its inverse is a shear. -/
def shear [DecidableEq I] (p : K[X]) (A : Matrix I I K) :=
  (1 : Matrix I I K[X]) + Matrix.of (fun i j => p * C (A i j))

theorem fits_shear [DecidableEq I] (p : K[X]) (A : Matrix I I K)
    (w : I → ℕ) (h : ∀ i j, A i j ≠ 0 → w j + p.natDegree ≤ w i) :
    Fits w 0 (shear p A) := by
  apply (Fits.one _).add
  intro i j hh
  simp only [Matrix.of_apply] at hh ⊢
  have e := h i j (fun hz => by simp [hz] at hh)
  have := natDegree_mul_C_le p (A i j)
  omega

theorem fits_raise [DecidableEq I] (p : K[X]) (A : Matrix I I K)
    (g : I → ℕ) (R : ℕ) (hp : p.natDegree ≤ R)
    (h : ∀ i j, A i j ≠ 0 → g j + 1 ≤ g i) :
    Fits (fun i => R * g i) 0 (shear p A) := by
  refine fits_shear p A _ fun i j hij => ?_
  have e := Nat.mul_le_mul_left R (h i j hij)
  rw [Nat.mul_add, mul_one] at e
  exact (Nat.add_le_add_left hp _).trans e

/-- Ancestor factors belong to the coefficient ring. The current variable
adds only one unit of degree to a and at most R to a − a^R. -/
theorem parameter_degree (c t : K) (R : ℕ) (hr : 1 ≤ R) :
    let a := C c * (1 - C t * X)
    a.natDegree ≤ 1 ∧ (a - a ^ R).natDegree ≤ R := by
  intro a
  have h : a.natDegree ≤ 1 := by
    refine (natDegree_C_mul_le _ _).trans ?_
    refine (natDegree_sub_le _ _).trans (max_le (by simp) ?_)
    exact (natDegree_C_mul_le _ _).trans natDegree_X_le
  refine ⟨h, (natDegree_sub_le _ _).trans (max_le (h.trans hr) ?_)⟩
  exact natDegree_pow_le.trans (by simpa using Nat.mul_le_mul_left R h)

/-- Constant substitution matrix. For translation in one variable of
individual degree at most J, each monomial loses at most J total degree. -/
theorem fits_constant (A : Matrix I I K) (g : I → ℕ) (R J : ℕ)
    (h : ∀ i j, A i j ≠ 0 → g j ≤ g i + J) :
    Fits (fun i => R * g i) (R * J) (Matrix.of fun i j => C (A i j)) := by
  intro i j hh
  have e := h i j (fun hz => by simp [hz] at hh)
  simpa [Nat.mul_add] using Nat.mul_le_mul_left R e

theorem fits_conjugate [Fintype I] (g : I → ℕ) (R J : ℕ)
    {A B : Matrix I I K[X]} (T : Matrix I I K)
    (hA : Fits (fun i => R * g i) 0 A)
    (hB : Fits (fun i => R * g i) 0 B)
    (hT : ∀ i j, T i j ≠ 0 → g j ≤ g i + J) :
    Fits (fun i => R * g i) (R * J) (A * (Matrix.of fun i j => C (T i j)) * B) := by
  simpa only [zero_add, add_zero] using ((hA.mul (fits_constant T g R J hT)).mul hB)

variable {W L : Type} [Fintype L]

/-- The grade can start at any row, including repeated rows from distinct
translations. The final column is charged only for its distance to S. -/
theorem entry_bound {g : I → ℕ} {R J S : ℕ}
    {A : Matrix I I K[X]} (hA : Fits (fun i => R * g i) (R * J) A)
    (hS : ∀ i, g i ≤ S) (i j : I) :
    (A i j).natDegree ≤ R * (J + (S - g j)) := by
  by_cases e : A i j = 0
  · simp [e]
  have ha := hA _ _ e
  dsimp only at ha
  have hi := Nat.mul_le_mul_left R (hS i)
  have hj := Nat.mul_le_mul_left R (hS j)
  rw [Nat.mul_add, Nat.mul_sub]
  omega

theorem column_term [Fintype I] {g : I → ℕ} {R J S : ℕ}
    {F : L → K[X]} (q : L → I) (hq : Function.Injective q)
    (step : ∀ j, (F j).natDegree ≤ R * (J + (S - g (q j)))) :
    (∏ j, F j).natDegree ≤ R * (Fintype.card L * J + ∑ i, (S - g i)) := by
  classical
  refine (natDegree_prod_le _ _).trans ?_
  refine (sum_le_sum (s := univ) fun j _ => step j).trans ?_
  rw [← mul_sum, sum_add_distrib, sum_const, card_univ, smul_eq_mul]
  apply Nat.mul_le_mul_left
  apply Nat.add_le_add_left
  have e := sum_le_sum_of_subset (f := fun i => S - g i) (subset_univ (univ.image q))
  rw [sum_image hq.injOn] at e
  exact e

/-- Every minor of the stack of translated gauges has the same budget
as a single block with an arbitrary row selection. -/
theorem stack_minor [Fintype I] [DecidableEq L] {g : I → ℕ} {R J S : ℕ}
    {A : W → Matrix I I K[X]}
    (hA : ∀ w, Fits (fun i => R * g i) (R * J) (A w))
    (hS : ∀ i, g i ≤ S) (p : L → W × I) (q : L → I) (hq : Function.Injective q) :
    (Matrix.of fun x y => A (p x).1 (p x).2 (q y)).det.natDegree ≤
      R * (Fintype.card L * J + ∑ i, (S - g i)) := by
  rw [det_apply]
  refine natDegree_sum_le_of_forall_le _ _ fun σ _ => (natDegree_smul_le _ _).trans ?_
  exact column_term q hq fun j => entry_bound (hA (p (σ j)).1) hS (p (σ j)).2 (q j)

/-- Expand the product by columns. This form only needs an entrywise product
bound on the right matrix, while the left matrix must be bounded on minors.
It applies over coefficient rings with zero divisors. -/
theorem product_bound [Fintype I] [DecidableEq L]
    (U : Matrix L I K[X]) (V : Matrix I L K[X]) {D E : ℕ}
    (hU : ∀ p : L → I, Function.Injective p →
       (Matrix.of fun x y => U x (p y)).det.natDegree ≤ D)
    (hV : ∀ p : L → I, Function.Injective p → (∏ y, V (p y) y).natDegree ≤ E) :
    (U * V).det.natDegree ≤ E + D := by
  have e : U * V = Matrix.of fun x y => ∑ i, V i y * U x i := by
    ext x y
    simp only [Matrix.mul_apply, Matrix.of_apply, mul_comm]
  rw [e, SharedColumnJoin.expand (fun x y a => V a y * U x a)]
  refine natDegree_sum_le_of_forall_le _ _ fun p _ => ?_
  let M : Matrix L L K[X] := Matrix.of fun x y => U x (p y)
  change (Matrix.of fun x y => V (p y) y * M x y).det.natDegree ≤ E + D
  rw [det_mul_row (fun y => V (p y) y) M]
  by_cases hp : Function.Injective p
  · exact natDegree_mul_le_of_le (hV p hp) (hU p hp)
  · unfold Function.Injective at hp
    push Not at hp
    obtain ⟨a,b,h,ne⟩ := hp
    have hz : M.det = 0 := det_zero_of_column_eq ne (by
      intro i
      simp only [M, Matrix.of_apply, h])
    simp [hz]

/-- For the rational shear, take columns (1,0) and (1,1) as the bit basis.
The nilpotent then only sends bit zero to bit one. -/
theorem bit_basis :
    (!![1, 1; 0, 1] : Matrix (Fin 2) (Fin 2) K) * !![1, -1; 0, 1] = 1 ∧
    (!![1, -1; 0, 1] : Matrix (Fin 2) (Fin 2) K) * !![1, 1; 0, 1] = 1 ∧
    (!![1, -1; 0, 1] : Matrix (Fin 2) (Fin 2) K) * !![1, -1; 1, -1] *
      !![1, 1; 0, 1] = !![0, 0; 1, 0] := by
  simp [Matrix.one_fin_two]
  funext i
  fin_cases i <;> rfl

/-- Bit-local support is enough for the grade condition of a base factor. -/
theorem fits_bit {B P : Type} [Fintype B] [DecidableEq B] [DecidableEq P]
    (A : Matrix (P × (B → Bool)) (P × (B → Bool)) K)
    (a : K[X]) (d : B → ℕ) (i : B) (ha : a.natDegree ≤ d i)
    (hA : ∀ x y, A x y ≠ 0 → x.2 i = true ∧ y.2 i = false ∧
      ∀ k, k ≠ i → x.2 k = y.2 k) :
    Fits (fun x => SparseWalshGap.weight d x.2) 0 (shear a A) := by
  refine fits_shear _ _ _ fun x y h => ?_
  obtain ⟨hx,hy,e⟩ := hA x y h
  dsimp only [SparseWalshGap.weight]
  rw [← sum_erase_add _ _ (mem_univ i), ← sum_erase_add _ (fun j => if x.2 j then d j else 0)
    (mem_univ i)]
  have both : (∑ k ∈ univ.erase i, if x.2 k then d k else 0) =
      ∑ k ∈ univ.erase i, if y.2 k then d k else 0 := by
    exact sum_congr rfl fun k hk => by rw [e k (mem_erase.mp hk).1]
  simp [hx,hy,both,ha]

/-- In a constant bit basis, each base shear raises Hamming weight.
Injectivity at both ends restricts the total gain across all packets. -/
theorem packet_term {B P : Type} [Fintype B] [DecidableEq B] [Fintype P]
    (A : Matrix (P × (B → Bool)) (P × (B → Bool)) K[X]) (d : B → ℕ)
    (hA : Fits (fun x => SparseWalshGap.weight d x.2) 0 A)
    (p q : L → P × (B → Bool)) (hp : Function.Injective p) (hq : Function.Injective q) :
    (∏ j, A (p j) (q j)).natDegree ≤
      ⌊SparseWalshPacketGap.packetCap P d (Fintype.card L)⌋₊ := by
  by_cases hh : ∏ j, A (p j) (q j) = 0
  · simp [hh]
  have bound := sum_le_sum (s := univ) fun j hj =>
    hA (p j) (q j) (fun hz => hh (prod_eq_zero hj hz))
  simp only [sum_add_distrib, add_zero] at bound
  refine (natDegree_prod_le _ _).trans (Nat.le_floor ?_)
  apply le_trans _ (SparseWalshPacketGap.packetGap d p q hp hq)
  rw [le_sub_iff_add_le, ← Nat.cast_add]
  exact_mod_cast bound

/-- An arbitrary constant change of input rows, including selection, before
the grade-controlled packet map. -/
theorem packet_minor [DecidableEq L]
    {B P : Type} [Fintype B] [DecidableEq B] [Fintype P]
    (A : Matrix (P × (B → Bool)) (P × (B → Bool)) K[X]) (d : B → ℕ)
    (hA : Fits (fun x => SparseWalshGap.weight d x.2) 0 A)
    (U : Matrix L (P × (B → Bool)) K) (q : L → P × (B → Bool)) (hq : Function.Injective q) :
    (Matrix.of fun x y => ∑ a, C (U x a) * A a (q y)).det.natDegree ≤
      ⌊SparseWalshPacketGap.packetCap P d (Fintype.card L)⌋₊ := by
  apply le_trans _ (Nat.add_zero _).le
  exact product_bound (Matrix.of fun x a => C (U x a)) (Matrix.of fun a y => A a (q y))
    (by
      intro p _
      rw [det_apply]
      refine natDegree_sum_le_of_forall_le _ _ fun σ _ => (natDegree_smul_le _ _).trans ?_
      simp only [Matrix.of_apply, ← map_prod]
      exact (natDegree_C _).le)
    (fun p hp => packet_term A d hA p q hp hq)

/-- Arbitrary constant combinations of stack rows preserve the uniform
per-column estimate. These can absorb the inverse bit-basis change. -/
theorem combine_stack_term [Fintype I] [Fintype W] {Z : Type}
    {g : I → ℕ} {R J S : ℕ}
    {A : W → Matrix I I K[X]}
    (hA : ∀ w, Fits (fun i => R * g i) (R * J) (A w))
    (hS : ∀ i, g i ≤ S) (V : Matrix Z (W × I) K)
    (p : L → Z) (q : L → I) (hq : Function.Injective q) :
    (∏ j, ∑ a : W × I, C (V (p j) a) * A a.1 a.2 (q j)).natDegree ≤
      R * (Fintype.card L * J + ∑ i, (S - g i)) := by
  refine column_term q hq fun j => ?_
  refine natDegree_sum_le_of_forall_le _ _ fun a _ =>
    (natDegree_C_mul_le _ _).trans (entry_bound (hA a.1) hS a.2 (q j))

/-- Complete degree budget for a minor after stacking, arbitrary constant
basis changes, and a sparse packet shear. The number of gauges enters only
through the number of packets in the sparse term. -/
theorem deformed_minor [Fintype I] [Fintype W] [DecidableEq L]
    {B P : Type} [Fintype B] [DecidableEq B] [Fintype P]
    (base : Matrix (P × (B → Bool)) (P × (B → Bool)) K[X]) (d : B → ℕ)
    (hb : Fits (fun x => SparseWalshGap.weight d x.2) 0 base)
    (U : Matrix L (P × (B → Bool)) K) (V : Matrix (P × (B → Bool)) (W × I) K)
    {g : I → ℕ} {R J S : ℕ}
    {A : W → Matrix I I K[X]}
    (hA : ∀ w, Fits (fun i => R * g i) (R * J) (A w))
    (hS : ∀ i, g i ≤ S) (q : L → I) (hq : Function.Injective q) :
    ((Matrix.of fun x y => ∑ a, C (U x a) * base a y) *
      (Matrix.of fun z j => ∑ a : W × I, C (V z a) * A a.1 a.2 (q j))).det.natDegree ≤
      R * (Fintype.card L * J + ∑ i, (S - g i)) +
      ⌊SparseWalshPacketGap.packetCap P d (Fintype.card L)⌋₊ := by
  exact product_bound _ _
    (fun p hp => packet_minor base d hb U p hp)
    (fun p _ => combine_stack_term hA hS V p q hq)

end
end Sudoku.Frontier.SimplexTaperDegree
