import Sudoku.ParameterPreparationProgram

/-! The binary and unary parameter-bank interfaces for the native container program. -/
namespace Sudoku.Frontier.RawUnary

open OAI.Algorithms.SubexponentialSAT BitProgram
open BinaryArithmetic (toNat)

structure BinarySpec {l : ℕ} (p : Program 8 22 l) (ell degree : ℕ → ℕ)
    (T : ℕ → ℕ → ℕ) : Prop where
  inputStack : p.inputStack = 0
  run : ∀ input : List Bool, ∃ d : ParameterScheduleProgram.Data,
    RunsIn p (T (toNat input) input.length) (initial p input) (d.withPC none) ∧
    toNat (d.stacks 0) = toNat input ∧
    toNat (d.stacks 6) = ell (toNat input) ∧
    toNat (d.stacks 10) = degree (toNat input) ∧
    toNat (d.stacks 12) = 4 * ell (toNat input) ∧
    ∀ i : Fin 22, 13 ≤ i.val → d.stacks i = []

structure Result (n e d : ℕ) (a : ParameterPreparationProgram.Data) : Prop where
  size : toNat (a.stacks 0) = n
  binaryEll : toNat (a.stacks 6) = e
  binaryDegree : toNat (a.stacks 10) = d
  binaryQuota : toNat (a.stacks 12) = 4 * e
  «universe» : a.stacks 22 = List.replicate n true
  ellBudget : a.stacks 23 = false :: List.replicate e true
  quota : a.stacks 24 = false :: List.replicate (4 * e) true

end Sudoku.Frontier.RawUnary
