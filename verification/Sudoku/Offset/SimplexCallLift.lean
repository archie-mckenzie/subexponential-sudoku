import Sudoku.Offset.SimplexCall
import Mathlib.LinearAlgebra.Matrix.Polynomial

/-! Introduce a new polynomial variable only in the active block of a call.
Inherited entries and the merger stay constant. -/
namespace Sudoku.Frontier.SimplexCall
open Matrix Polynomial
noncomputable section

variable {W : Pool} {K I A P F : Type} {u h S J : ℕ} [CommRing K]

def Data.lift (d : Data K P F u h) (z : Fin u → K[X]) (w : P → Fin h → K[X]) :
    Data K[X] P F u h where
  U := d.U.map C
  g := d.g
  a := z
  v := fun t => C ∘ d.v t
  w := w

def update (M : Matrix (I ⊕ A) (I ⊕ A) K) (core : Matrix I I K) :
    Matrix (I ⊕ A) (I ⊕ A) K :=
  Matrix.of fun i j => match i,j with
  | .inl x, .inl y => core x y
  | _, _ => M i j

def deform (r : Route W I P F u h S J) (d : Data K P F u h) (R : ℕ)
    (z : Fin u → K[X]) (w : P → Fin h → K[X])
    (M : Pick W → Matrix (I ⊕ A) (I ⊕ A) K) (a : Pick W) :=
  update ((M a).map C) (((d.lift z w).mat S J R).submatrix (r.addr a) r.col)

variable {r : Route W I P F u h S J} {d : Data K P F u h} {R : ℕ}
  {M : Pick W → Matrix (I ⊕ A) (I ⊕ A) K}

theorem Fits.deform (hm : Fits r d R M)
    (z : Fin u → K[X]) (w : P → Fin h → K[X]) :
    Fits r (d.lift z w) R (SimplexCall.deform r d R z w M) where
  row a b i hi := by
    funext j
    cases j with
    | inl j =>
      change (d.lift z w).mat S J R (r.addr a i) (r.col j) =
        (d.lift z w).mat S J R (r.addr b i) (r.col j)
      rw [r.read a b i hi]
    | inr j =>
      exact congrArg (fun t => C (t (.inr j))) (hm.row a b i hi)
  extra a b i := by
    funext j
    have e := congrArg (fun t => C (t j)) (hm.extra a b i)
    cases j <;> exact e
  main _ _ _ := rfl

end
end Sudoku.Frontier.SimplexCall
