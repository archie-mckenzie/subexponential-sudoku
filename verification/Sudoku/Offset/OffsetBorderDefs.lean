import Sudoku.Offset.SimplexColorPair

/-! Allowed sets of correction directions and one determinant's auxiliary
colorings. Using a dependent sum makes the number of choices exact. -/
namespace Sudoku.Frontier.Offset.Border
open Finset SimplexColorPair
variable {D : Type}

abbrev Allowed (d : D → ℕ) (H : ℕ) := {T : Finset D // ∑ t ∈ T, d t < H}

abbrev Term (A : Type) [Fintype A] (d : D → ℕ) (H : ℕ) :=
  Σ t : Allowed d H, Pair (A ⊕ ↥t.val)

end Sudoku.Frontier.Offset.Border
