import Sudoku.Offset.SimplexTaperShellLaws
import Sudoku.Offset.SimplexTaperDegree

/-! Weighted degree of substitution by a vector of polynomials. -/
namespace Sudoku.Frontier.SimplexTaperShellDegree
open Finset MvPolynomial SimplexTaperShellPoly SimplexTaperShellLaws
open SimplexTaperPoly (shift)
noncomputable section

variable {h S J H : ℕ} {K : Type} [CommRing K]
local notation "B" => Key h S J
local notation "P" => Polynomial K
local notation "D" => Fin h →₀ ℕ

theorem zero_shift (S J : ℕ) :
    trans S J (0 : Fin h → K) = 1 := by
  ext b a
  have e : (fun i => X i + C ((0 : Fin h → K) i) : Fin h → MvPolynomial (Fin h) K) = X := by
    ext i; simp
  simp only [SimplexTaperShellPoly.trans,Matrix.of_apply,output,shift,e,aeval_X_left_apply,coeff_monomial,
    powers_injective.eq_iff, Matrix.one_apply, eq_comm]

theorem map_output {R : Type} [CommRing R] (f : K →+* R) (w : Fin h → K) (a : B) :
    MvPolynomial.map f (output w a) = output (f ∘ w) a := by
  simp only [output,shift,aeval_monomial,Finsupp.prod,
    map_one,one_mul,map_prod,map_pow,map_add,map_C,map_X,Function.comp_apply]

theorem map_trans {R : Type} [CommRing R] (f : K →+* R) (w : Fin h → K) :
    (trans S J w).map f = trans S J (f ∘ w) := by
  ext b a
  simp only [Matrix.map_apply,SimplexTaperShellPoly.trans,Matrix.of_apply,← coeff_map,map_output]

def coeffShift (w : Fin h → P) (d m : D) : P :=
  (shift w (monomial d 1)).coeff m

theorem step (w : Fin h → P) (i : Fin h) (d m : D) :
    coeffShift w (Finsupp.single i 1 + d) m =
      (if i ∈ m.support then coeffShift w d (m - Finsupp.single i 1) else 0)
        + w i * coeffShift w d m := by
  unfold coeffShift
  rw [← show X i * monomial d 1 =
      (monomial (Finsupp.single i 1 + d) 1 : MvPolynomial (Fin h) P)
        by rw [X,monomial_mul_monomial,one_mul]]
  simp [shift,add_mul,coeff_X_mul',coeff_C_mul]

theorem bound (w : Fin h → P) (hw : ∀ i, (w i).natDegree ≤ H) (d m : D)
    (nz : coeffShift w d m ≠ 0) :
    (coeffShift w d m).natDegree + H * ∑ i, m i ≤ H * ∑ i, d i := by
  by_cases z : d = 0
  · subst d
    by_cases e : (0 : D) = m
    · subst m
      simp [coeffShift,shift,monomial_zero']
    · exfalso
      apply nz
      change (shift w (monomial 0 1)).coeff m = 0
      have ez : shift w (monomial 0 1) = monomial 0 1 := by simp [monomial_zero']
      rw [ez]
      simp only [coeff_monomial,e,↓reduceIte]
  obtain ⟨i,hi⟩ : ∃ i, d i ≠ 0 := by
    by_contra! none
    exact z (by ext j; simp [none])
  have hle : Finsupp.single i 1 ≤ d := by
    rw [Finsupp.single_le_iff]
    exact Nat.pos_of_ne_zero hi
  let e := d - Finsupp.single i 1
  have eq : Finsupp.single i 1 + e = d := add_tsub_cancel_of_le hle
  have less : (∑ j, e j) < ∑ j, d j := by
    rw [← eq, bump]
    exact Nat.lt_add_of_pos_left (by decide : (0:ℕ) < 1)
  let x := if i ∈ m.support then coeffShift w e (m - Finsupp.single i 1) else 0
  let y := w i * coeffShift w e m
  have add : coeffShift w d m = x + y := by rw [← eq,step]
  have upper : H * ∑ j, d j = H + H * ∑ j, e j := by
    rw [← eq, bump,Nat.mul_add,Nat.mul_one]
  have xle (hx : x ≠ 0) : x.natDegree + H * ∑ j, m j ≤ H * ∑ j, d j := by
    unfold x at hx ⊢
    by_cases hin : i ∈ m.support
    · simp only [hin,↓reduceIte] at hx ⊢
      have hle' : Finsupp.single i 1 ≤ m := by
        rw [Finsupp.single_le_iff]
        exact Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hin)
      have t := bump i (m - Finsupp.single i 1)
      rw [add_tsub_cancel_of_le hle'] at t
      have b := bound w hw e _ hx
      rw [upper,t,Nat.mul_add,Nat.mul_one]
      omega
    · simp [hin] at hx
  have yle (hy : y ≠ 0) : y.natDegree + H * ∑ j, m j ≤ H * ∑ j, d j := by
    have b := bound w hw e m (right_ne_zero_of_mul hy)
    have u : y.natDegree ≤ H + (coeffShift w e m).natDegree :=
      Polynomial.natDegree_mul_le.trans (Nat.add_le_add_right (hw i) _)
    omega
  rw [add] at nz ⊢
  by_cases hx : x = 0
  · rw [hx,zero_add] at nz ⊢
    exact yle nz
  by_cases hy : y = 0
  · rw [hy,add_zero] at nz ⊢
    exact xle nz
  have b := xle hx
  have c := yle hy
  have n := Polynomial.natDegree_add_le x y
  omega
termination_by ∑ i, d i

theorem entries (w : Fin h → P) (hw : ∀ i, (w i).natDegree ≤ H) (a b : B) :
    (trans S J w b a).natDegree ≤ H * J := by
  by_cases nz : trans S J w b a = 0
  · simp [nz]
  have t : (trans S J w b a).natDegree + H * degree b ≤ H * degree a :=
    bound w hw (powers a) (powers b) nz
  have u := Nat.mul_le_mul_left H (lowers a b)
  rw [Nat.mul_add] at u
  omega

open SimplexTaperDegree (Fits shear fits_raise entry_bound)
variable {I : Type} [DecidableEq I]

def liftShift (I : Type) [DecidableEq I] (S J : ℕ) (w : Fin h → P) :
    Matrix (I × Key h S J) (I × Key h S J) P :=
  Matrix.of fun i j => if i.1 = j.1 then trans S J w i.2 j.2 else 0

def factor (S J : ℕ) (p : P) (N : Matrix I I K) (k : Fin h) :
    Matrix (I × Key h S J) (I × Key h S J) P :=
  shear p (Matrix.of fun i j => N i.1 j.1 * mult K S J k i.2 j.2)

theorem fit_factor (p : P) (hp : p.natDegree ≤ H) (N : Matrix I I K) (k : Fin h) :
    Fits (fun a => H * degree a.2) 0 (factor S J p N k) := by
  unfold factor
  refine fits_raise (I := I × B) p _ (fun a : I × B => degree a.2) H hp fun a b hz => ?_
  simp only [Matrix.of_apply] at hz
  exact (raises k b.2 a.2 (K := K) (right_ne_zero_of_mul hz)).le

theorem fit_shift (w : Fin h → P) (hw : ∀ i, (w i).natDegree ≤ H) :
    Fits (fun a => H * degree a.2) (H * (2*J)) (liftShift I S J w) := by
  intro a b nz
  simp only [liftShift, Matrix.of_apply] at nz ⊢
  have same : a.1 = b.1 := by by_contra hn; simp [hn] at nz
  simp only [same,↓reduceIte]
  have d := entries w hw b.2 a.2
  have g := Nat.mul_le_mul_left H (lowers b.2 a.2)
  rw [Nat.mul_add] at g
  rw [two_mul, Nat.mul_add H J J]
  omega

theorem fit_list [Fintype I] (L : List (Matrix (I × B) (I × B) P))
    (hL : ∀ A ∈ L, ∃ (p : P) (N : Matrix I I K) (k : Fin h),
      p.natDegree ≤ H ∧ A = factor S J p N k) :
    Fits (fun a => H * degree a.2) 0 L.prod := by
  refine Fits.prod L fun A ha => ?_
  obtain ⟨p,N,k,hp,rfl⟩ := hL A ha
  exact fit_factor p hp N k

theorem conjugate [Fintype I] (w : Fin h → P) (hw : ∀ i, (w i).natDegree ≤ H)
    (A Z : Matrix (I × B) (I × B) P)
    (hA : Fits (fun a => H * degree a.2) 0 A)
    (hZ : Fits (fun a => H * degree a.2) 0 Z) :
    Fits (fun a => H * degree a.2) (H * (2*J)) (A * liftShift I S J w * Z) := by
  simpa only [zero_add,add_zero] using (hA.mul (fit_shift w hw)).mul hZ

theorem conjugate_bound [Fintype I] (w : Fin h → P) (hw : ∀ i, (w i).natDegree ≤ H)
    (A Z : Matrix (I × B) (I × B) P)
    (hA : Fits (fun a => H * degree a.2) 0 A)
    (hZ : Fits (fun a => H * degree a.2) 0 Z) (a b : I × B) :
    ((A * liftShift I S J w * Z) a b).natDegree ≤ H * (3*J) := by
  have bound := entry_bound (g := fun a : I × B => degree a.2)
    (conjugate w hw A Z hA hZ) (fun i => (degree_gap i.2).1) a b
  exact bound.trans (Nat.mul_le_mul_left _ (by have := (degree_gap b.2).2; omega))

end
end Sudoku.Frontier.SimplexTaperShellDegree
