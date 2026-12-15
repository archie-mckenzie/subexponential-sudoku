import Sudoku.Offset.SparseWalshMinor

/-! The two-by-two rotation used in the Boolean packet can be written as
three shears, one constant and two of degree one. This gives a bound
for arbitrary minors by expanding one shear at a time. -/
namespace Sudoku.Frontier.SparseWalshRotation
open Finset Matrix Polynomial SparseWalshGap SparseWalshMinor
open SparseWalshMinor renaming factor → shearBit, translate → shearProd
noncomputable section

variable {I J K A : Type} [Fintype I] [Fintype J] [DecidableEq J] [Fintype A] [Field K]

theorem combine (U : J → A → K[X]) (B : J → A → K[X]) (D E : ℕ)
    (hU : ∀ p : J → A, Function.Injective p →
       (Matrix.of fun x y => U x (p y)).det.natDegree ≤ D)
    (hB : ∀ p : J → A, Function.Injective p → (∏ y, B y (p y)).natDegree ≤ E) :
    (Matrix.of fun x y => ∑ a, B y a * U x a).det.natDegree ≤ E + D := by
  classical
  rw [SharedColumnJoin.expand (fun x y a => B y a * U x a)]
  refine natDegree_sum_le_of_forall_le _ _ fun p _ => ?_
  let M : Matrix J J K[X] := Matrix.of fun x y => U x (p y)
  change (Matrix.of fun x y => B y (p y) * M x y).det.natDegree ≤ E + D
  rw [det_mul_row (fun y => B y (p y)) M]
  by_cases hp : Function.Injective p
  · exact natDegree_mul_le_of_le (hB p hp) (hU p hp)
  · unfold Function.Injective at hp
    push Not at hp
    obtain ⟨a,b,e,ne⟩ := hp
    have hz : M.det = 0 := det_zero_of_column_eq ne (by
      intro i
      simp only [M, Matrix.of_apply, e])
    simp [hz]

/-- The four entries, with row and column ordered false, true. -/
def rotation (z : K[X]) (b c : Bool) : K[X] :=
  if b then if c then 1 - z else z * (2*z - 3)
  else if c then z else 1 + z - 2*z^2

theorem shear (z : K[X]) (b c : Bool) :
    rotation z b c =
      ∑ d : Bool, shearBit 1 b d * ∑ a : Bool, shearBit (C 2 * z - 1) a c * shearBit (-z) a d := by
  cases b <;> cases c <;> simp [rotation, shearBit, map_ofNat] <;> ring

variable [DecidableEq I]

def inner (z : I → K[X]) (b c : I → Bool) :=
  ∑ a, shearProd (fun i => C 2 * z i - 1) a c * shearProd (fun i => -z i) a b

def entry (z : I → K[X]) (b c : I → Bool) := ∏ i, rotation (z i) (b i) (c i)

theorem splitEntry (z : I → K[X]) (b c : I → Bool) :
    entry z b c =
      ∑ d, shearProd (fun _ => 1) b d * inner z d c := by
  unfold entry
  simp_rw [shear]
  rw [Fintype.prod_sum (fun i (d : Bool) => shearBit 1 (b i) d *
    ∑ a : Bool, shearBit (C 2 * z i - 1) a (c i) * shearBit (-z i) a d)]
  refine sum_congr rfl fun d _ => ?_
  rw [prod_mul_distrib, Fintype.prod_sum (fun i (a : Bool) =>
    shearBit (C 2 * z i - 1) a (c i) * shearBit (-z i) a (d i))]
  simp only [prod_mul_distrib, shearProd, inner]

omit [DecidableEq J] in
/-- The same sparse bound also holds for a single permutation term,
provided both index lists are injective. -/
theorem term (z : I → K[X]) (d : I → ℕ) (hz : ∀ i, (z i).natDegree ≤ d i)
    (p q : J → (I → Bool)) (hp : Function.Injective p) (hq : Function.Injective q) :
    (∏ j, shearProd z (p j) (q j)).natDegree ≤ ⌊cap d (Fintype.card J)⌋₊ := by
  by_cases hh : ∏ j, shearProd z (p j) (q j) = 0
  · simp [hh]
  have loss := sum_le_sum (s := univ) fun j hj =>
    drop z d hz (p j) (q j) (prod_ne_zero_iff.mp hh j hj)
  rw [sum_add_distrib] at loss
  refine (natDegree_prod_le _ _).trans (Nat.le_floor ?_)
  apply le_trans _ (gap d p q hp hq)
  rw [le_sub_iff_add_le, ← Nat.cast_add]
  exact_mod_cast loss

theorem innerMinor (z : I → K[X]) (d : I → ℕ) (hz : ∀ i, (z i).natDegree ≤ d i)
    (p q : J → (I → Bool)) (hp : Function.Injective p) (hq : Function.Injective q) :
    (Matrix.of fun x y => inner z (p x) (q y)).det.natDegree ≤
      ⌊cap d (Fintype.card J)⌋₊ + ⌊cap d (Fintype.card J)⌋₊ := by
  unfold inner
  refine combine (A := I → Bool) (fun x a => shearProd (fun i => -z i) a (p x))
    (fun y a => shearProd (fun i => C 2 * z i - 1) a (q y)) ⌊cap d (Fintype.card J)⌋₊ ⌊cap d (Fintype.card J)⌋₊ ?_ ?_
  · intro r hr
    have e : (Matrix.of fun x y => shearProd (fun i => -z i) (r y) (p x)) =
        (Matrix.of fun y x => shearProd (fun i => -z i) (r y) (p x))ᵀ := by ext; rfl
    rw [e, det_transpose]
    exact translationMinor (fun i => -z i) d (by simpa using hz) r p hr hp
  · intro r hr
    refine term (fun i => C 2 * z i - 1) d ?_ r q hr hq
    intro i
    simpa only [max_self] using natDegree_sub_le_of_le ((natDegree_C_mul_le 2 (z i)).trans (hz i))
      (by simp : (1 : K[X]).natDegree ≤ d i)

/-- Every minor of the full tensor product of the rotation matrices
has degree bounded by twice the sparse translation estimate. -/
theorem rotationMinor (z : I → K[X]) (d : I → ℕ) (hz : ∀ i, (z i).natDegree ≤ d i)
    (p q : J → (I → Bool)) (hp : Function.Injective p) (hq : Function.Injective q) :
    ((Matrix.of fun x y => entry z (p x) (q y)).det.natDegree : ℝ) ≤
      2 * cap d (Fintype.card J) := by
  let r := ⌊cap d (Fintype.card J)⌋₊
  have h := combine (A := I → Bool) (fun y a => inner z a (q y))
    (fun x a => shearProd (fun _ => 1) (p x) a) (r + r) 0
    (by
      intro s hs
      have e : (Matrix.of fun y x => inner z (s x) (q y)) =
          (Matrix.of fun x y => inner z (s x) (q y))ᵀ := by ext; rfl
      rw [e, det_transpose]
      exact innerMinor z d hz s q hs hq)
    (by
      intro s hs
      simpa [cap] using term (fun _ => (1 : K[X])) (fun _ => 0) (by simp) p s hp hs)
  simp only [← splitEntry, zero_add] at h
  rw [show (Matrix.of fun y x => entry z (p x) (q y)) =
    (Matrix.of fun x y => entry z (p x) (q y))ᵀ by ext; rfl, det_transpose] at h
  refine (Nat.cast_le.mpr h).trans ?_
  have hr : (r : ℝ) ≤ cap d (Fintype.card J) := Nat.floor_le (by unfold cap; positivity)
  rw [Nat.cast_add, two_mul]
  exact add_le_add hr hr

/-- The same degree bound holds after taking arbitrary constant
linear combinations of columns, including identifying all requests
corresponding to a given target. -/
theorem sharedMinor (z : I → K[X]) (d : I → ℕ) (hz : ∀ i, (z i).natDegree ≤ d i)
    (p : J → (I → Bool)) (hp : Function.Injective p) (c : J → (I → Bool) → K) :
    ((Matrix.of fun x y => ∑ a, C (c y a) * entry z (p x) a).det.natDegree : ℝ) ≤
      2 * cap d (Fintype.card J) := by
  have h := combine (A := I → Bool) (fun x a => entry z (p x) a) (fun y a => C (c y a))
    ⌊2 * cap d (Fintype.card J)⌋₊ 0
    (fun q hq => Nat.le_floor (rotationMinor z d hz p q hp hq))
    (by intro q _; rw [← map_prod]; exact (natDegree_C _).le)
  rw [zero_add] at h
  exact (Nat.cast_le.mpr h).trans (Nat.floor_le (by unfold cap; positivity))

omit [DecidableEq I] in
theorem splitZero (z : I → K[X]) (t : K) (i : I) (hz : eval t (z i) = 1)
    (p q : I → Bool) (h : p i = q i) :
    eval t (entry z p q) = 0 := by
  rw [entry, eval_prod]
  refine prod_eq_zero (mem_univ i) ?_
  rw [h]
  cases e : q i <;> simp [rotation, hz]
  ring

omit [DecidableEq I] in
theorem origin (z : I → K[X]) (hz : ∀ i, eval 0 (z i) = 0) (p q : I → Bool) :
    eval 0 (entry z p q) = if p = q then 1 else 0 := by
  rw [entry, eval_prod]
  split
  · subst q
    refine prod_eq_one fun i _ => ?_
    cases e : p i <;> simp [rotation, hz]
  · rename_i h
    obtain ⟨i,hi⟩ : ∃ i, p i ≠ q i := Function.ne_iff.mp h
    refine prod_eq_zero (mem_univ i) ?_
    cases a : p i <;> cases b : q i <;> simp [a,b,rotation,hz] at hi ⊢

theorem sharedOrigin (z : I → K[X]) (hz : ∀ i, eval 0 (z i) = 0)
    (p : I → Bool) (c : (I → Bool) → K) :
    eval 0 (∑ a, C (c a) * entry z p a) = c p := by
  rw [eval_finsetSum]
  simp [origin z hz, mul_ite]

end
end Sudoku.Frontier.SparseWalshRotation
