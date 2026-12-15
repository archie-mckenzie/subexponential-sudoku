import Sudoku.Basic

/-! A joint completion must extend both sets of pinned placements. -/
namespace Sudoku.Frontier.ThirdDigitJoin

open Finset
variable {b : ℕ}

def Pins (Q : Finset (Candidate b)) (h : Completion b) : Prop :=
  ∀ a ∈ Q, h a.1 = a.2

def Joint (B : Board b) (R U : Finset (Candidate b)) (h : Completion b) : Prop :=
  IsSolution B h ∧ Pins (R ∪ U) h

end Sudoku.Frontier.ThirdDigitJoin
