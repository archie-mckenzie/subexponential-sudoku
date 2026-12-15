import Sudoku.Offset.SimplexCallError

/-! Division-free factors for the active correction. The late columns
already contain their vanishing coefficient. This formula works unchanged
in the truncated Taylor rings, including at a zero divisor. -/
namespace Sudoku.Frontier.SimplexCall
open Finset Matrix SimplexTaperPacket
noncomputable section

variable {W : Pool} {K I A P F : Type} [CommRing K] {u h S J R : ℕ}

structure Factors [Fintype P] [Fintype F]
    (r : Route W I P F (u+1) h S J) (d : Data K P F (u+1) h)
    (R : ℕ) (i : Fin (u+1)) (ε : K) (M : Pick W → Matrix (I ⊕ A) (I ⊕ A) K) where
  U : Pick W → Matrix (I ⊕ A) (Directions P F (u+1) h S J) K
  V : Matrix (Directions P F (u+1) h S J) (I ⊕ A) K
  eq : ∀ a, M a = localM r d R i M a + U a * V
  read : Reads r.site U
  dvd : ∀ a x j, ε ^ cost R j ∣ U a x j

namespace Data

variable (d : Data K P F (u+1) h)

def taper (R : ℕ) (i : Fin (u+1)) := d.a i - (d.a i)^R

def front (S J R : ℕ) (i : Fin (u+1)) (z : P) :=
  baseRest h S J i d.a (d.v z) * gaugeRest S J i d.g (d.taper R)

def tail (S J R : ℕ) (i : Fin (u+1)) :=
  gaugeRest S J i d.g (-(d.taper R))

def edge (S J : ℕ) (i : Fin (u+1)) (z : P) :=
  edgeDefect S J i (d.g i) (d.w z)

def delayed (R : ℕ) (i : Fin (u+1)) (z : P) :=
  (d.a i)^R * d.v z i + d.taper R i * (d.v z i - d.w z (d.g i))

def late (S J R : ℕ) (i : Fin (u+1)) :=
  merge d.U (fun z => d.delayed R i z •
    (d.front S J R i z * lateCore S J i (d.w z) * d.tail S J R i))

def left [DecidableEq P] (S J R : ℕ) (i : Fin (u+1)) :
    Matrix (P × Slot (u+1) h S J) (Directions P F (u+1) h S J) K :=
  fromCols (d.taper R i • Matrix.of (earlyLeft d.U (d.front S J R i) (d.edge S J i)))
    (d.late S J R i)

def right [DecidableEq F] (S J R : ℕ) (i : Fin (u+1)) :
    Matrix (Directions P F (u+1) h S J) (F × Slot (u+1) h S J) K :=
  fromRows (Matrix.of (earlyRight d.U (d.edge S J i) (d.tail S J R i))) 1

theorem explicit [Fintype P] [Fintype F] [DecidableEq P] [DecidableEq F]
    (S J R : ℕ) (i : Fin (u+1)) :
    d.mat S J R = d.rest S J R i + d.left S J R i * d.right S J R i := by
  rw [left, right, fromCols_mul_fromRows, Matrix.mul_one, Matrix.smul_mul]
  ext x y
  have fact := merge_factor d.U (d.front S J R i) (d.edge S J i) (d.tail S J R i)
    (fun z => edge_support i (d.g i) (d.w z)) x y
  rw [Matrix.add_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply]
  simp only [Matrix.of_apply, ← fact]
  have src := SimplexTaperPacket.split S J i d.g d.a (d.taper R) (d.v x.1) (d.w x.1) R rfl
  dsimp only at src
  change d.U x.1 y.1 * kernel S J d.g d.a (d.taper R) (d.v x.1) (d.w x.1) x.2 y.2 = _
  rw [src]
  simp only [rest, late, merge, Matrix.of_apply, Matrix.add_apply, Matrix.smul_apply,
    smul_eq_mul, delayed, front, edge, tail]
  rw [show d.taper R = (fun j => d.a j - d.a j ^ R) from rfl]
  ring

theorem left_dvd [DecidableEq P] (S J : ℕ) (hr : 0 < R) (i : Fin (u+1)) (ε : K)
    (ha : ε ∣ d.a i) (hw : ∀ z, ε^R ∣ d.v z i - d.w z (d.g i))
    (x : P × Slot (u+1) h S J) (j : Directions P F (u+1) h S J) :
    ε ^ cost R j ∣ d.left S J R i x j := by
  have hb : ε^R ∣ (d.a i)^R := pow_dvd_pow_of_dvd ha R
  cases j with
  | inl k =>
    have hp : ε ∣ d.taper R i :=
      dvd_sub ha ((dvd_pow_self ε (Nat.ne_of_gt hr)).trans hb)
    rw [left, fromCols_apply_inl, Matrix.smul_apply, smul_eq_mul]
    change ε^1 ∣ _
    rw [pow_one]
    exact dvd_mul_of_dvd_left hp _
  | inr k =>
    have hd : ε^R ∣ d.delayed R i x.1 :=
      dvd_add (dvd_mul_of_dvd_left hb _) (dvd_mul_of_dvd_right (hw x.1) _)
    rw [left, fromCols_apply_inr, late, merge, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
    exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left hd _) _

end Data

variable [Fintype P] [Fintype F] [DecidableEq P] [DecidableEq F]
  {r : Route W I P F (u+1) h S J} {d : Data K P F (u+1) h}
  {M : Pick W → Matrix (I ⊕ A) (I ⊕ A) K}

def Fits.factors (hm : Fits r d R M) (hr : 0 < R) (i : Fin (u+1)) (ε : K)
    (ha : ε ∣ d.a i) (hw : ∀ z, ε^R ∣ d.v z i - d.w z (d.g i)) : Factors r d R i ε M where
  U a := fromRows ((d.left S J R i).submatrix (r.addr a) id) 0
  V := fromCols ((d.right S J R i).submatrix id r.col) 0
  eq a := by
    ext x y
    rcases x with x|x <;> rcases y with y|y
    · rw [hm.main,d.explicit S J R i,Matrix.add_apply,Matrix.add_apply]
      rfl
    · rw [Matrix.add_apply,Matrix.mul_apply]
      simp only [fromCols_apply_inr,Matrix.zero_apply,mul_zero,sum_const_zero,add_zero]
      rfl
    · rw [Matrix.add_apply,Matrix.mul_apply]
      simp only [fromRows_apply_inr,Matrix.zero_apply,zero_mul,sum_const_zero,add_zero]
      rfl
    · rw [Matrix.add_apply,Matrix.mul_apply]
      simp only [fromRows_apply_inr,Matrix.zero_apply,zero_mul,sum_const_zero,add_zero]
      rfl
  read := by
    constructor
    · intro a b x h
      funext j
      change d.left S J R i (r.addr a x) j = d.left S J R i (r.addr b x) j
      rw [r.read a b x h]
    · intro a b x
      rfl
  dvd a x j := by
    cases x with
    | inl x => exact d.left_dvd S J hr i ε ha hw (r.addr a x) j
    | inr x => exact dvd_zero _

end
end Sudoku.Frontier.SimplexCall
