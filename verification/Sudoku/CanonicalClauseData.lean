import Mathlib.Data.List.Basic

/-! Shared data for the fixed three-counter clause traversal. -/

namespace Sudoku.CanonicalClauseData

def decoded (a b c : ℕ) : List ℕ :=
  ([a, b, c].filter (· ≠ 0)).map (· - 1)

def Valid (a b c : ℕ) : Prop :=
  (b = 0 ∨ 0 < a) ∧ (c = 0 ∨ 0 < b) ∧
    (b = 0 ∨ a < b) ∧ (c = 0 ∨ b < c)

instance (a b c : ℕ) : Decidable (Valid a b c) :=
  inferInstanceAs (Decidable ((b = 0 ∨ 0 < a) ∧ (c = 0 ∨ 0 < b) ∧
    (b = 0 ∨ a < b) ∧ (c = 0 ∨ b < c)))

end Sudoku.CanonicalClauseData
