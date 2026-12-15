import Sudoku.Offset.SimplexCallLocal
import Sudoku.Offset.SimplexCallSplit

/-! A bordered determinant selected in one child inherits the restricted
route and the packet with the splitting coordinate deleted. -/
namespace Sudoku.Frontier.SimplexCall
open scoped Classical
noncomputable section

variable {W : Pool} {I K A D P F : Type} {u h S J R : ℕ} [CommRing K] [Fintype A]
  {r : Route W I P F (u+1) h S J} {d : Data K P F (u+1) h}
  {M : Pick W → Matrix (I ⊕ A) (I ⊕ A) K}

theorem Fits.wing_fits (hm : Fits r d R M) (i : Fin (u+1))
    (U : Pick W → Matrix (I ⊕ A) D K) (V : Matrix D (I ⊕ A) K)
    (l : Finset D) (p : SimplexColorPair.Pair (A ⊕ ↥l)) (b : Bool)
    (ru : Reads r.site U) :
    Fits (r.cut i b) (d.drop i) R
      (wing (r.shade i ∘ r.site) (localM r d R i M) U V l p b) := by
  refine ⟨wing_reads r.site (r.shade i) _ U V l p b (hm.localM_reads i) ru, ?_⟩
  intro a x y
  rw [wing_original]
  exact r.rest_same d R i b a x y

end
end Sudoku.Frontier.SimplexCall
