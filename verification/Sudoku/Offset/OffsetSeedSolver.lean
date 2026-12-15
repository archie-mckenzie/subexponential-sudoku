import Sudoku.Offset.OffsetSeedRecovery
import Sudoku.Offset.OffsetSeedLocal

/-! All root data is now constructed from the candidate word. -/
namespace Sudoku.Frontier.Offset.Seed
open OffsetModuli

theorem solver
    (evaluate : ∀ {ι : Type} {s v : ι → ℕ} {a : Runner.Jobs s v} {x : ι → Bits},
      Runner.View a x → Fast (Runner.fee a) x (fun i => (a i).out)) : OffsetBackend.Verified :=
  solverOfView @evaluate fun gate g d prep tab =>
    view gate g d prep tab (weights g d prep tab gate)

end Sudoku.Frontier.Offset.Seed
