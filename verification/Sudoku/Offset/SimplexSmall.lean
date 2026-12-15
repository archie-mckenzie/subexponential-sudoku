import Sudoku.Offset.SimplexSizeFinite

/-! Arithmetic precondition of the offset schedule. -/
namespace Sudoku.Frontier.SimplexSearch
open SimplexSize
variable {b : ℕ}

def ready (b : ℕ) := 16 ≤ b.log2 ∧ 67 ≤ kOf b

instance : Decidable (ready b) := by unfold ready; infer_instance

theorem large (h : ready b) : Large 64 (kOf b) :=
  ⟨le_rfl,h.2⟩

end Sudoku.Frontier.SimplexSearch
