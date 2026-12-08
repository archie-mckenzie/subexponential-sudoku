import Sudoku.Digits.Parameters.ScaleComposition
import Sudoku.Digits.Parameters.ScalePower
import Sudoku.Digits.Parameters.Root
import Sudoku.Digits.Parameters.Embed

/-! A finite table for each fixed digit count. It constructs the integer
scale on the same 8-register, 16-stack machine for every padded input word. -/
namespace Sudoku.Frontier.DigitParamScale

open OAI.Algorithms.SubexponentialSAT BitProgram
open BinaryArithmetic (toNat)

abbrev program (k : ℕ) :=
  programOf (DigitParamRoot.program (2*k+6)) (DigitParamScalePower.program k)

def coeff (k : ℕ) : ℕ :=
  combinedCoeff (DigitParamRoot.coeff (2*k+6)) (DigitParamScalePower.coeff k)

def exponent (_k : ℕ) : ℕ := 3

theorem correct (k : ℕ) (xs : List Bool) :
    ∃ w, toNat w = (Nat.nthRoot (2*k+6) (Nat.log2 (toNat xs)/2))^k ∧
      w.length ≤ (2*k+2)*(xs.length+1) ∧
      RunsIn (program k) (coeff k * (xs.length+2)^exponent k)
        (initial (program k) xs) (terminal (program k) w) :=
  compose k _ _ rfl rfl rfl _ _
    (DigitParamRoot.correct (2*k+6) (by omega)) (DigitParamScalePower.correct k) xs

def source (k : ℕ) : DigitParamEmbed.ScaleSource k where
  labels := _
  program := program k
  inputPort := rfl
  outputPort := rfl
  C := coeff k
  D := exponent k
  run := correct k

end Sudoku.Frontier.DigitParamScale
