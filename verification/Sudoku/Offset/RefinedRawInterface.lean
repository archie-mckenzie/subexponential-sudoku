import Sudoku.Digits.Decision.Interface
import Sudoku.Digits.Batch.Rate

/-! Time and output specification for a raw-query generator at a chosen
fingerprint size and board-indexed work exponent. -/
namespace Sudoku.Frontier.RefinedRaw

open OAI.Algorithms.SubexponentialSAT BitProgram
open DigitLeafCount (universeSize)
open DigitDecisionInterface (Word)

/-- The uniform time bound of the generator covers all permitted headers
and masks. The trace starts from their actual one-word query representation. -/
structure Generator (ell : ℕ → ℕ) (W : ℕ → ℝ) where
  r : ℕ
  s : ℕ
  l : ℕ
  program : Program r s l
  bound : ℕ → ℕ
  growth : DigitBatchRate.Majorized W (fun b => (bound b : ℝ))
  source : ∀ b (nb mask : Word), BinaryArithmetic.toNat nb = 4*b^4 →
    nb.length ≤ 4*b^4 + 1 → mask.length = b^6 →
    ∃ (ws : List Word) (t : ℕ) (f : StructuredProgram.State r s),
      Trace program t (initial program (SudokuRecoveryInputProgram.context b nb ++ mask)) (f.withPC none) ∧
      f.stacks program.outputStack = ProgramEncoding.encodeRecords ws ∧ t ≤ bound b ∧
      (∀ w ∈ ws, w.length = b^6) ∧
      SudokuContainerFormulas.decoded b ws = DigitMask.family b (ell (universeSize b)) mask ∧
      ws.length ≤ (if 4 * ell (universeSize b) ≤ universeSize b
        then SubsetTargetProgram.targetCount (universeSize b) (4*ell (universeSize b))
        else 1)

end Sudoku.Frontier.RefinedRaw
