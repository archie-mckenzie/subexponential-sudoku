import Sudoku.Offset.OffsetSeedAlignBase
import Sudoku.Offset.SimplexResidueRoot

/-! The root call can use the explicit column order. The same order
acts on both determinants, so no parity test enters the computation. -/
namespace Sudoku.Frontier.Offset.Seed
open SimplexCall SimplexCallRoot SimplexResidueRoot
open SimplexTaperShellPoly (Key)
open scoped Classical
noncomputable section

variable {b u h S J K B H : ℕ} {P : Type} [Fintype P] [DecidableEq P]
    {board : Board b} {R U E M : Finset (Candidate b)}
    {d : SimplexOffset.Routing (Cell b ⊕ P) (Key h S J) u K B H}
    (prep : d.Prepared E) (z : Catalog board R U E M u)
    (ei : Leaf.Order (Cell b ⊕ P)) (ef : Leaf.Order (Fin K × Fin B))

abbrev aligned := router prep z (Align.perm prep ei ef) (Align.bij prep ei ef) (Align.cols prep ei ef)

theorem start (g : Fin u → Fin h) (r : ℕ) {L : Type} [CommRing L] (φ : Z →+* L) :
    let route := aligned prep z ei ef
    let D := (dataZ d g).change φ
    let A := selected route D r
    Fits route D r A ∧
      φ (total board R U E d.primary d.form M) =
        join (W := pool z) route.active (reducedWeights prep z φ) A A := by
  let e := Align.perm prep ei ef
  let N (a : Pick (pool z)) := matrixZ prep g r e a
  have fit := (root_fit (aligned prep z ei ef) (dataZ d g) r N (fun _ _ _ => rfl)).change φ
  dsimp only
  refine ⟨?_,?_⟩
  · rw [selected_eq fit]
    exact fit
  rw [total, ← joinZ_map prep z g r e, integral_toQ, map_join, reducedWeights_eq, selected_eq fit]
  rfl

end
end Sudoku.Frontier.Offset.Seed
