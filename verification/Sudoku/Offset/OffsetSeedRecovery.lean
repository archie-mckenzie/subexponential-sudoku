import Sudoku.Offset.OffsetSeedView
import Sudoku.Offset.OffsetModuliSolver
import Sudoku.Offset.OffsetCatalog
import Sudoku.Offset.OffsetLayout

/-! Close the primitive-machine bound using a uniform evaluator of
recursive jobs. No catalogue, layout, or arithmetic oracle is supplied. -/
namespace Sudoku.Frontier.Offset.Seed
open OffsetModuli
noncomputable section

theorem solverOfView
    (evaluate : ∀ {ι : Type} {s v : ι → ℕ} {a : Runner.Jobs s v} {x : ι → Bits},
      Runner.View a x → Fast (Runner.fee a) x (fun i => (a i).out))
    (assemble : ∀ (_ : G) (g : OffsetCatalog.Compiled) (d : ∀ y : Site, LayoutAt y)
      (prep : ∀ y, (d y).Prepared (allowed y)), Local.access d →
      Runner.View (job g d prep) input) : OffsetBackend.Verified := by
  have gate : G := OffsetCatalog.nonempty
  obtain ⟨d,prep,tab⟩ := Layout.arrange (side_fast gate) (fun y => y.val.property.2.1)
    (fun y => y.val.property.1) (fun y => y.val.property.2.2) (Size.small_cubic side)
  let g := OffsetCatalog.compile
  have run := evaluate (assemble gate g d prep tab)
  exact OffsetModuli.solver cutoff_ready (fun _ h => h)
    Size.budget (Size.small_cubic id) gate prep (run.congr (out g d prep))

end
end Sudoku.Frontier.Offset.Seed
