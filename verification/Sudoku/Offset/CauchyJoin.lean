import Sudoku.Offset.PackedExceptionChecks

/-! Split feasibility into row and block conditions, including pins and
the allowed mask, and a separate column condition. -/

namespace Sudoku.Frontier.CauchyJoin

open Finset ThirdDigitJoin
variable {b : ℕ}

def LeftOK (B : Board b) (R U mask : Finset (Candidate b)) (f : Completion b) : Prop :=
  (∀ c s, B c = some s → f c = s) ∧ Pins (R ∪ U) f ∧ candidateSet f ⊆ mask ∧
  (∀ r s, ∃! c, f (r,c) = s) ∧ (∀ z s, ∃! o, f (blockCell z o) = s)

def RightOK (h : Completion b) : Prop := ∀ c s, ∃! r, h (r,c) = s

theorem compatible (B : Board b) (R U mask : Finset (Candidate b)) (f : Completion b) :
    LeftOK B R U mask f ∧ RightOK f ↔ Joint B R U f ∧ candidateSet f ⊆ mask := by
  unfold LeftOK RightOK Joint IsSolution
  tauto

end Sudoku.Frontier.CauchyJoin
