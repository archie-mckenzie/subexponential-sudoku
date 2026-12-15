import Sudoku.Digits.Parameters.Scale
import Sudoku.Digits.Parameters.BankCore
import Sudoku.Digits.Containers.UnarySpec

/-! The native 8-register parameter bank for the exact fixed-digit schedule. -/
namespace Sudoku.Frontier.DigitParamBank

open OAI.Algorithms.SubexponentialSAT BitProgram
open BinaryArithmetic (toNat)
open LeafRateDigitSchedule (ell degree)

abbrev program (k : ℕ) := DigitParamBankCore.program (DigitParamScale.source k)
def timeBound (k _n L : ℕ) := DigitParamBankCore.timeBound (DigitParamScale.source k) L

theorem inputStack (k : ℕ) : (program k).inputStack = 0 := rfl

theorem source_correct (k : ℕ) (input : List Bool) :
    ∃ d : ParameterScheduleProgram.Data,
      RunsIn (program k) (timeBound k (toNat input) input.length)
        (initial (program k) input) (d.withPC none) ∧
      toNat (d.stacks 0) = toNat input ∧
      toNat (d.stacks 6) = ell k (toNat input) ∧
      toNat (d.stacks 10) = degree k (toNat input) ∧
      toNat (d.stacks 12) = 4 * ell k (toNat input) ∧
      ∀ i : Fin 22, 13 ≤ i.val → d.stacks i = [] :=
  DigitParamBankCore.source_correct (DigitParamScale.source k) input

theorem timeBound_poly (k : ℕ) :
    ∃ C D : ℕ, ∀ n L : ℕ, timeBound k n L ≤ C*(n+L+16)^D :=
  DigitParamBankCore.timeBound_poly (DigitParamScale.source k)

theorem binarySpec (k : ℕ) : RawUnary.BinarySpec (program k) (ell k) (degree k) (timeBound k) :=
  ⟨inputStack k, source_correct k⟩

end Sudoku.Frontier.DigitParamBank
