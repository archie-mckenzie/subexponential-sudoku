import Sudoku.GreedyAllFingerprintsExecution
import Sudoku.GreedySelectedDriverProgram

/-!
A fixed polynomial bound for the complete concrete fingerprint pass. The
left-hand side is the sum of the proved family-copy, parser, callback and
final-halt costs. The bounds below do not assign costs to semantic functions.
-/

namespace Sudoku.GreedyAllFingerprintsPolynomial

open GreedyAllFingerprintsCorrectness
open OAI.Algorithms.SubexponentialSAT
open BitProgram
open GreedyAllFingerprintsProgram

/-- Runtime dimensions and the complete preserved core storage allowance. -/
def scale (m r D ell d : ℕ) : ℕ := D + m + r + ell + ell*d + 1

theorem scale_pos (m r D ell d : ℕ) : 0 < scale m r D ell d := by
  unfold scale
  omega

/-- The unread-source plus output capacity is quadratic in the dimensions;
its framing and both list terminator bits are included. -/
theorem capacity_le (m r D ell d : ℕ) :
    capacity m r ≤ 4 * (scale m r D ell d)^2 := by
  let S := scale m r D ell d
  have hs : 0 < S := scale_pos m r D ell d
  have hm : m + 1 ≤ S := by dsimp [S, scale]; omega
  have hr : r ≤ S := by dsimp [S, scale]; omega
  have hp := Nat.mul_le_mul (show 2*m+2 ≤ 2*S by omega) hr
  have hp' : (2*m+2)*r ≤ 2*S^2 := by
    calc
      (2*m+2)*r ≤ (2*S)*S := hp
      _ = 2*S^2 := by ring
  have h1 : 1 ≤ S^2 := by
    exact (by omega : 1 ≤ S).trans (Nat.le_self_pow (by decide : 2 ≠ 0) S)
  change capacity m r ≤ 4*S^2
  unfold capacity
  omega

/-- The input to a selected fingerprint includes the copied source/output
capacity and the parsed mask. Its subsequent real initialization still has
only quadratic storage allowance. -/
theorem selected_input_le (m r D ell d : ℕ) :
    GreedySelectedDriverProgram.initializedBound (D + capacity m r + m) +
        m + r + ell*d + 1 ≤ 10^5 * (scale m r D ell d)^2 := by
  let S := scale m r D ell d
  have hs : 0 < S := scale_pos m r D ell d
  have hs2 : S ≤ S^2 := Nat.le_self_pow (by decide : 2 ≠ 0) S
  have hD : D ≤ S := by dsimp [S, scale]; omega
  have hm : m ≤ S := by dsimp [S, scale]; omega
  have hr : r ≤ S := by dsimp [S, scale]; omega
  have hh : ell*d ≤ S := by dsimp [S, scale]; omega
  have h1 : 1 ≤ S^2 := by omega
  have hc : capacity m r ≤ 4*S^2 := capacity_le m r D ell d
  have hB : D + capacity m r + m ≤ 6*S^2 := by omega
  change GreedySelectedDriverProgram.initializedBound (D + capacity m r + m) +
      m + r + ell*d + 1 ≤ 10^5*S^2
  unfold GreedySelectedDriverProgram.initializedBound
  norm_num only
  omega

/-- Explicit tenth-degree bound for the measured callback budget. The
selected driver's fifth-degree bound is applied to the quadratic storage
allowance above; the filter, branch and cleanup constants are then included. -/
theorem callbackBudget_le (m r D ell d : ℕ) :
    callbackBudget m r D (capacity m r) ell d ≤
      10^57 * (scale m r D ell d)^10 := by
  let S := scale m r D ell d
  have hs : 0 < S := scale_pos m r D ell d
  have hs10 : S ≤ S^10 := Nat.le_self_pow (by decide : 10 ≠ 0) S
  have hm : m ≤ S := by dsimp [S, scale]; omega
  have he : ell ≤ S := by dsimp [S, scale]; omega
  have h1 : 1 ≤ S^10 := by omega
  have hx : GreedySelectedDriverProgram.initializedBound (D + capacity m r + m) +
      m + r + ell*d + 1 ≤ 10^5*S^2 := selected_input_le m r D ell d
  have hsel := GreedySelectedDriverProgram.selectedBudget_le
    m r (D + capacity m r + m) (ell*d)
  have hp := Nat.mul_le_mul_left (10^31) (Nat.pow_le_pow_left hx 5)
  have heq : 10^31 * (10^5*S^2)^5 = 10^56*S^10 := by ring
  rw [heq] at hp
  have hsel' : GreedySelectedDriverProgram.selectedBudget
      m r (D + capacity m r + m) (ell*d) ≤ 10^56*S^10 := hsel.trans hp
  change callbackBudget m r D (capacity m r) ell d ≤ 10^57*S^10
  unfold callbackBudget GreedyFingerprintCallbackProgram.budget
  norm_num only at hsel' ⊢
  omega

/-- A single uniform polynomial dominates the entire pass and final source
halt. The exponent and coefficient are constants of the fixed program and
are independent of the Sudoku board, available set and fingerprint list. -/
theorem budget_le (m r D ell d : ℕ) :
    GreedyAllFingerprintsExecution.budget m r D ell d + 1 ≤
      10^60 * (D + m + r + ell + ell*d + 1)^12 := by
  let S := scale m r D ell d
  have hs : 0 < S := scale_pos m r D ell d
  have hs2 : S ≤ S^2 := Nat.le_self_pow (by decide : 2 ≠ 0) S
  have hs10 : S ≤ S^10 := Nat.le_self_pow (by decide : 10 ≠ 0) S
  have h212 : S^2 ≤ S^12 := Nat.pow_le_pow_right hs (by decide)
  have h1112 : S^11 ≤ S^12 := Nat.pow_le_pow_right hs (by decide)
  have hm : m ≤ S := by dsimp [S, scale]; omega
  have hr : r ≤ S := by dsimp [S, scale]; omega
  have h1 : 1 ≤ S^12 := by omega
  have h110 : 1 ≤ S^10 := by omega
  have hc : capacity m r ≤ 4*S^2 := capacity_le m r D ell d
  have hwire : (2*m+2)*r+1 ≤ 4*S^2 := by
    unfold capacity at hc
    omega
  have hcopy : 7*((2*m+2)*r+1)+11 ≤ 39*S^12 := by omega
  have hcb : callbackBudget m r D (capacity m r) ell d ≤ 10^57*S^10 :=
    callbackBudget_le m r D ell d
  have hinside : 6*m + callbackBudget m r D (capacity m r) ell d + 7 ≤
      (10^57+13)*S^10 := by omega
  have hloop := Nat.mul_le_mul hr hinside
  have heq : S*((10^57+13)*S^10) = (10^57+13)*S^11 := by ring
  rw [heq] at hloop
  have hloop' := hloop.trans (Nat.mul_le_mul_left (10^57+13) h1112)
  change GreedyAllFingerprintsExecution.budget m r D ell d + 1 ≤ 10^60*S^12
  unfold GreedyAllFingerprintsExecution.budget
  norm_num only at hloop' ⊢
  omega

section PrimitiveBound

/-- A constant of the one fixed compiled instruction table. -/
noncomputable def primitiveCoefficient : ℕ := primitiveOverhead Native.program * 10^60

theorem primitiveBudget_le (m r D ell d : ℕ) :
    primitiveOverhead Native.program *
        (GreedyAllFingerprintsExecution.budget m r D ell d + 1) ≤
      primitiveCoefficient * (D + m + r + ell + ell*d + 1)^12 := by
  let C := primitiveOverhead Native.program
  have h := Nat.mul_le_mul_left C (budget_le m r D ell d)
  change C * (GreedyAllFingerprintsExecution.budget m r D ell d + 1) ≤
    (C * 10^60) * (D + m + r + ell + ell*d + 1)^12
  exact h.trans_eq (Nat.mul_assoc C (10^60) ((D + m + r + ell + ell*d + 1)^12)).symm

/-- The polynomial bounds the actual primitive-machine execution of every
fingerprint, with exact serialized output and preserved core invariant. -/
theorem primitive_execution {m : ℕ} (ground : Finset (Fin m))
    (rows : List (Finset (Fin m))) (hn : rows.Nodup) (ell d D : ℕ)
    (hsmall : ∀ row ∈ rows, row.card ≤ ell) (a : GreedyRoundProgram.Data)
    (ha : Ready ground rows ell d D a)
    (hsource : a.stacks Native.Port.source = [])
    (houtput : a.stacks Native.Port.output = []) :
    ∃ b, Ready ground rows ell d D b ∧ b.stacks Native.Port.source = [] ∧
      b.stacks Native.Port.output = outputWire ground rows ell d ∧
      Computation.RunsIn (primitive Native.program).step
        (primitiveCoefficient * (D + m + rows.length + ell + ell*d + 1)^12)
        (primitiveCfg Native.program (a.withPC (some Native.program.entry)))
        (primitiveCfg Native.program (b.withPC none)) := by
  obtain ⟨b, hb, hs, ho, he⟩ := GreedyAllFingerprintsExecution.primitive_execution
    ground rows hn ell d D hsmall a ha hsource houtput
  exact ⟨b, hb, hs, ho, he.mono (primitiveBudget_le m rows.length D ell d)⟩

end PrimitiveBound

end Sudoku.GreedyAllFingerprintsPolynomial
