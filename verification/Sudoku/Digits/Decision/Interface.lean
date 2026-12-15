import Sudoku.Digits.Recovery.DigitMask
import Sudoku.Digits.Bounds.LeafCount

/-! The two finite transducers at the native digit decision boundary.
A record is stored in reverse placement order by the container program. -/
namespace Sudoku.Frontier.DigitDecisionInterface

open Filter OAI.Algorithms.SubexponentialSAT BitProgram
open DigitLeafCount (universeSize)

abbrev Word := List Bool

noncomputable def work (k b : ℕ) : ℝ :=
  (universeSize b : ℝ) * LeafRateDigits.rate k (universeSize b)

/-- An encoder reads one forward-order placement mask. Its time is charged
on every call, including calls that produce repeated SAT formulas. -/
structure Encoder (k : ℕ) where
  r : ℕ
  s : ℕ
  l : ℕ
  program : Program r s l
  numVars : ℕ → Word → ℕ
  formula : (b : ℕ) → (w : Word) → SAT.CNF (Fin (numVars b w))
  coeff : ℕ
  power : ℕ
  source : ∀ (b : ℕ) (w : Word), w.length = b ^ 6 →
    ∃ t : ℕ, ∃ f : StructuredProgram.State r s,
      Trace program t (initial program w.reverse) (f.withPC none) ∧
      f.stacks program.outputStack = Encoding.encodeCNF (formula b w) ∧
      t ≤ coeff * (b + 1)^power
  width : ∀ (b : ℕ) (w : Word), w.length = b ^ 6 → SAT.WidthAtMost (max 3 (2*k)) (formula b w)
  size : ∀ (b : ℕ) (w : Word), w.length = b ^ 6 → numVars b w ≤ universeSize b +
    LeafRateDigitsSudoku.variableCount k (LeafRateDigitRecords.leafOfRecord b w)
  correct : ∀ (b : ℕ) (w : Word), w.length = b ^ 6 → (SAT.Satisfiable (formula b w) ↔
    SAT.Satisfiable (LeafRateDigitRecords.formulaOfRecord b k w))

/-- The uniform time bound of the generator covers all permitted headers
and masks. The trace starts from their actual one-word query representation. -/
structure Generator (k : ℕ) where
  r : ℕ
  s : ℕ
  l : ℕ
  program : Program r s l
  bound : ℕ → ℕ
  growth : ∃ (C A : ℝ) (d : ℕ), 0 ≤ C ∧ 0 ≤ A ∧ ∀ᶠ b : ℕ in atTop,
    (bound b : ℝ) ≤ C * ((b : ℝ) + 1)^d * Real.exp (A * work k b)
  source : ∀ b (nb mask : Word), BinaryArithmetic.toNat nb = 4*b^4 →
    nb.length ≤ 4*b^4 + 1 → mask.length = b^6 →
    ∃ (ws : List Word) (t : ℕ) (f : StructuredProgram.State r s),
      Trace program t (initial program (SudokuRecoveryInputProgram.context b nb ++ mask)) (f.withPC none) ∧
      f.stacks program.outputStack = ProgramEncoding.encodeRecords ws ∧ t ≤ bound b ∧
      (∀ w ∈ ws, w.length = b^6) ∧
      SudokuContainerFormulas.decoded b ws = DigitMask.family b (LeafRateDigitSchedule.ell k (universeSize b)) mask ∧
      ws.length ≤ (if 4 * LeafRateDigitSchedule.ell k (universeSize b) ≤ universeSize b
        then SubsetTargetProgram.targetCount (universeSize b) (4*LeafRateDigitSchedule.ell k (universeSize b))
        else 1)

end Sudoku.Frontier.DigitDecisionInterface
