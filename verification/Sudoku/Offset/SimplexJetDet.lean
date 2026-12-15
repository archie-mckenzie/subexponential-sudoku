import Sudoku.Offset.SimplexJetArrays
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-! A determinant with no divisions or tests for zero. Eliminate
the constant-one pivots of I + εM and read the top coefficient.
The state stores the coefficient matrix after factoring one ε out
of the perturbation. The counters charge scalar arithmetic on
materialized matrices, with one operation per addition, subtraction
or multiplication. -/
namespace Sudoku.Frontier.SimplexJetDet
open Matrix Polynomial Finset SimplexJets SimplexJetArrays
noncomputable section

variable {K : Type*} [CommRing K] {n : ℕ}
local notation "Square" k => Matrix (Fin k) (Fin k) K

def geometric (x : K) : ℕ → K × ℕ
  | 0 => (0, 0)
  | k+1 => let z := geometric x k
           (1 - x * z.1, 2 + z.2)

theorem geometric_eq (x : K) (k : ℕ) :
    (1 + x) * (geometric x k).1 = 1 - (-x)^k ∧ (geometric x k).2 = 2*k := by
  induction k with
  | zero => simp [geometric]
  | succ k ih =>
    rw [geometric, pow_succ]
    dsimp only
    constructor
    · linear_combination -x * ih.1
    · omega

def update (z q : K) (M : Square (n+1)) : Square n :=
  Matrix.of fun i j =>
    M i.succ j.succ - z * M i.succ 0 * q * M 0 j.succ

private def pivotIndex (n : ℕ) : Unit ⊕ Fin n ≃ Fin (n+1) :=
  (Equiv.sumComm _ _).trans
    ((Equiv.optionEquivSumPUnit _).symm.trans (finSuccEquiv n).symm)

private theorem pivot_zero (n : ℕ) (a : Unit) :
    pivotIndex n (Sum.inl a) = 0 := rfl

private theorem pivot_succ (i : Fin n) :
    pivotIndex n (Sum.inr i) = i.succ := by
  change (finSuccEquiv n).symm (some i) = i.succ
  simp

theorem step (z q : K) (M : Square (n+1)) (hq : (1 + z * M 0 0) * q = 1) :
    (1 + z • M).det = (1 + z * M 0 0) * (1 + z • update z q M).det := by
  let A : Matrix Unit Unit K := Matrix.of fun _ _ => 1 + z * M 0 0
  let Q : Matrix Unit Unit K := Matrix.of fun _ _ => q
  let B : Matrix Unit (Fin n) K := Matrix.of fun _ j => z * M 0 j.succ
  let C : Matrix (Fin n) Unit K := Matrix.of fun i _ => z * M i.succ 0
  let D : Square n := 1 + z • M.submatrix Fin.succ Fin.succ
  have qa : Q * A = 1 := by
    ext ⟨⟩ ⟨⟩
    simp [Matrix.mul_apply, Q, A, mul_comm q, hq]
  have aq : A * Q = 1 := by
    ext ⟨⟩ ⟨⟩
    simp [Matrix.mul_apply, Q, A, hq]
  let _ : Invertible A := ⟨Q, qa, aq⟩
  have blk : (1 + z • M).submatrix (pivotIndex n) (pivotIndex n) =
      Matrix.fromBlocks A B C D := by
    ext (⟨⟩|i) (⟨⟩|j) <;> simp [pivot_zero, pivot_succ, A, B, C, D, Matrix.one_apply, Ne.symm (Fin.succ_ne_zero _)]
  have e : D - C * Q * B = 1 + z • update z q M := by
    ext i j
    simp [D, C, B, Q, update, Matrix.mul_apply, Matrix.one_apply]
    ring
  rw [← det_submatrix_equiv_self (pivotIndex n), blk, det_fromBlocks₁₁, det_unique]
  rw [show ⅟A = Q from rfl, e]
  rfl


/-- One pivot product, the geometric sum, four operations per
Schur entry, then an addition and a product. -/
def eliminate (z : K) (H : ℕ) : (n : ℕ) → (Square n) → K × ℕ
  | 0, _ => (1,0)
  | n+1, M =>
    let x := z * M 0 0
    let q := geometric x H
    let r := eliminate z H n (update z q.1 M)
    ((1+x) * r.1, 3 + q.2 + 4 * n^2 + r.2)

theorem eliminate_eq (z : K) (H : ℕ) (hz : z^H = 0) (M : Square n) :
    (eliminate z H n M).1 = (1 + z • M).det := by
  induction n with
  | zero => simp [eliminate, Matrix.det_isEmpty]
  | succ n ih =>
    have q := (geometric_eq (z * M 0 0) H).1
    rw [neg_eq_neg_one_mul (z * M 0 0), mul_pow, mul_pow, hz, zero_mul,
      mul_zero, sub_zero] at q
    rw [eliminate]
    dsimp only
    rw [ih, step _ _ M q]

theorem eliminate_cost (z : K) (H : ℕ) (M : Square n) :
    (eliminate z H n M).2 ≤ n * (3 + 2*H + 4*n^2) := by
  induction n with
  | zero => simp [eliminate]
  | succ n ih =>
    rw [eliminate]
    dsimp only
    rw [(geometric_eq _ _).2]
    refine (Nat.add_le_add_left (ih _) _).trans ?_
    rw [← one_add_mul, Nat.add_comm 1]
    gcongr
    omega

variable {I : Type} [DecidableEq I] [Fintype I]

theorem top (M : Matrix I I K) :
    ((1 + (X : K[X]) • M.map C).det).coeff (Fintype.card I) = M.det := by
  rw [coeff_det_one_add_X_smul_eq_sum_minors]
  have e : univ.powersetCard (Fintype.card I) = ({univ} : Finset (Finset I)) := by
    rw [← card_univ, powersetCard_self]
  rw [e, sum_singleton]
  let E : ↥(univ : Finset I) ≃ I := Equiv.subtypeUnivEquiv (fun i => mem_univ i)
  exact det_submatrix_equiv_self E M

theorem top_jet (M : Matrix I I K) :
    let H := Fintype.card I + 1
    SimplexJets.coeff (H := H)
        (1 + eps K H • M.map (algebraMap K (Jet K H))).det (Fintype.card I) = M.det := by
  intro H
  let φ := AdjoinRoot.mk ((X : K[X]) ^ H)
  have e : 1 + eps K H • M.map (algebraMap K (Jet K H)) =
      φ.mapMatrix (1 + (X : K[X]) • M.map C) := by
    rw [map_add, map_one, RingHom.mapMatrix_apply]
    congr 1
  rw [e, ← RingHom.map_det]
  exact (coeff_mk _ (Nat.lt_succ_self _)).trans (top M)

/-- Arithmetic cost includes the truncated extension arithmetic. Input
entries are embedded as constant arrays. The final extraction is an
array lookup. -/
def run (M : Matrix I I K) : K × ℕ :=
  let n := Fintype.card I
  let H := n+1
  let e := (Fintype.equivFin I).symm
  let A := (M.map (algebraMap K (Jet K H))).submatrix e e
  let r := eliminate (eps K H) H n A
  (SimplexJets.coeff r.1 n, r.2 * (H + convolutionOps H))

theorem run_spec (M : Matrix I I K) :
    (run M).1 = M.det ∧ (run M).2 ≤ 32 * (Fintype.card I + 1)^5 := by
  let n := Fintype.card I
  let H := n+1
  let e := (Fintype.equivFin I).symm
  let A := M.map (algebraMap K (Jet K H))
  constructor
  · change SimplexJets.coeff (eliminate (eps K H) H n (A.submatrix e e)).1 n = _
    have block : 1 + eps K H • A.submatrix e e = (1 + eps K H • A).submatrix e e := by
      ext i j
      simp [Matrix.one_apply, e.injective.eq_iff]
    rw [eliminate_eq _ _ (eps_pow K H), block, det_submatrix_equiv_self]
    exact top_jet M
  · change (eliminate (eps K H) H n (A.submatrix e e)).2 * (H + convolutionOps H) ≤ 32*H^5
    refine (Nat.mul_le_mul (eliminate_cost _ _ _) (Nat.add_le_add_left (convolution_bound H) H)).trans ?_
    unfold H
    ring_nf
    gcongr <;> omega

end
end Sudoku.Frontier.SimplexJetDet
