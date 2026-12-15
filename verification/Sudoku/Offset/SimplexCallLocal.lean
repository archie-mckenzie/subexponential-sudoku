import Sudoku.Offset.SimplexCallCut
import Sudoku.Offset.SimplexCallLift

/-! Local replacement of the active entries, preserving the inherited
row dependence and vanishing on opposite bit colors. -/
namespace Sudoku.Frontier.SimplexCall
open Matrix SimplexTaperPacket
noncomputable section

variable {W : Pool} {K I A P F : Type} [CommRing K] {u h S J R : ℕ}

def localM (r : Route W I P F (u+1) h S J) (d : Data K P F (u+1) h)
    (R : ℕ) (i : Fin (u+1))
    (M : Pick W → Matrix (I ⊕ A) (I ⊕ A) K) (a : Pick W) :=
  update (M a) ((d.rest S J R i).submatrix (r.addr a) r.col)

theorem Route.localM_cross (r : Route W I P F (u+1) h S J) (d : Data K P F (u+1) h)
    (R : ℕ) (i : Fin (u+1)) (M : Pick W → Matrix (I ⊕ A) (I ⊕ A) K)
    (a : Pick W) (x y : I)
    (ne : (r.shade i ∘ r.site) x ≠ (r.shade i ∘ r.site) y) :
    localM r d R i M a (.inl x) (.inl y) = 0 :=
  r.rest_cross d R i a x y ne

theorem Fits.localM_reads {r : Route W I P F (u+1) h S J} {d : Data K P F (u+1) h}
    {M : Pick W → Matrix (I ⊕ A) (I ⊕ A) K} (hm : Fits r d R M)
    (i : Fin (u+1)) : Reads r.site (localM r d R i M) where
  row a b x hx := by
    funext j
    cases j with
    | inl j =>
      change d.rest S J R i (r.addr a x) (r.col j) = d.rest S J R i (r.addr b x) (r.col j)
      rw [r.read a b x hx]
    | inr j => exact congrFun (hm.row a b x hx) (.inr j)
  extra a b x := by
    funext j
    cases j with
    | inl j => exact congrFun (hm.extra a b x) (.inl j)
    | inr j => exact congrFun (hm.extra a b x) (.inr j)

end
end Sudoku.Frontier.SimplexCall
