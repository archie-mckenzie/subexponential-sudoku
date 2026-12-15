import Sudoku.OuterPreprocessingPrelude

/-! Interface between a measured parameter prelude and the shared container stages. -/
namespace Sudoku.Frontier.RawOuter

open OAI.Algorithms.SubexponentialSAT BitProgram StructuredCalls
open OuterPreprocessingPorts

structure Prepared (ell d W : ℕ) (size masks weighted retained : Word) (a : Data) : Prop where
  core : CoreEmpty a
  large : a.regs Reg.large = decide (4 * ell ≤ BinaryArithmetic.toNat size)
  highStacks : ∀ j : Fin 160, 89 ≤ j.val → a.stacks j =
    OuterPreprocessingParser.prepared (fun _ => []) size masks weighted retained j
  depth : a.stacks Port.universeUnary = List.replicate (BinaryArithmetic.toNat size) true
  quota : a.stacks Port.targetBudget = false :: List.replicate (4 * ell) true
  unaryEll : a.stacks Port.ellBudget = false :: List.replicate ell true
  binaryEll : BinaryArithmetic.toNat (a.stacks (parameterStacks 6)) = ell
  binaryDegree : BinaryArithmetic.toNat (a.stacks (parameterStacks 10)) = d
  storage : ∀ i : Fin 25, (a.stacks (parameterStacks i)).length ≤ W

def PreludeSpec (ell degree : ℕ → ℕ) (prepTime storage : ℕ → ℕ → ℕ) (pre : Code) : Prop :=
  ∀ size masks weighted retained : Word,
    let n := BinaryArithmetic.toNat size
    ∃ t a, Eval pre t (OuterPreprocessingParser.initialData
      (OuterPreprocessingParser.input size masks weighted retained)) a ∧
      t ≤ OuterPreprocessingParser.cost size masks weighted retained + prepTime n size.length ∧
      Prepared (ell n) (degree n) (storage n size.length) size masks weighted retained a

end Sudoku.Frontier.RawOuter
