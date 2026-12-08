import Sudoku.RecoveryProgramStack
import Sudoku.CallWorkspace
import OAI.Algorithms.SubexponentialSAT.ProgramStateFrames

/-! Fixed caller ports for the raw set-cover preprocessing pipeline. -/
namespace Sudoku.OuterPreprocessingPorts

open OAI.Algorithms.SubexponentialSAT BitProgram StructuredCalls

abbrev Word := List Bool
abbrev Data := State 40 160
abbrev Code := Cmd 40 160

namespace Port
abbrev input : Fin 160 := 128
abbrev parseScratch : Fin 160 := 129
abbrev size : Fin 160 := 130
abbrev globalMasks : Fin 160 := 131
abbrev globalWeighted : Fin 160 := 132
abbrev retained : Fin 160 := 133
abbrev output : Fin 160 := 134
abbrev temporary : Fin 160 := 135
abbrev targets : Fin 160 := 136
abbrev canonical : Fin 160 := 137
abbrev sentinel : Fin 160 := 138
abbrev finiteBudget : Fin 160 := 139
abbrev universeUnary : Fin 160 := 86
abbrev ellBudget : Fin 160 := 87
abbrev targetBudget : Fin 160 := 88
end Port

namespace Reg
abbrev parseValue : Fin 40 := 32
abbrev parsePresent : Fin 40 := 33
abbrev parseFound : Fin 40 := 34
abbrev large : Fin 40 := 35
abbrev value : Fin 40 := 36
abbrev present : Fin 40 := 37
end Reg

def registers {r : ℕ} (h : r ≤ 32) (i : Fin r) : Fin 40 := i.castLE (h.trans (by decide))
def «stacks» {s : ℕ} (h : s ≤ 64) (i : Fin s) : Fin 160 := i.castLE (h.trans (by decide))

theorem registers_injective {r : ℕ} (h : r ≤ 32) : Function.Injective (registers h) := by
  intro a b he
  exact Fin.ext (congrArg (fun i : Fin 40 => i.val) he)

theorem stacks_injective {s : ℕ} (h : s ≤ 64) : Function.Injective («stacks» h) := by
  intro a b he
  exact Fin.ext (congrArg (fun i : Fin 160 => i.val) he)

def parameterStacks (i : Fin 25) : Fin 160 := ⟨64 + i.val, by omega⟩

theorem parameterStacks_injective : Function.Injective parameterStacks := by
  intro a b he
  have hv := congrArg Fin.val he
  apply Fin.ext
  change 64 + a.val = 64 + b.val at hv
  omega

def coreStacks : List (Fin 160) := (List.finRange 64).map («stacks» (by decide))
def coreRegisters : List (Fin 40) := (List.finRange 32).map (registers (by decide))

abbrev resetCore : Code := CallWorkspace.reset Reg.value Reg.present coreStacks coreRegisters

def CoreEmpty (a : Data) : Prop :=
  (∀ i : Fin 64, a.stacks («stacks» (by decide) i) = []) ∧
    (∀ i : Fin 32, a.regs (registers (by decide) i) = false)

abbrev copy (src dst : Fin 160) : Code :=
  RecoveryProgramStack.copy src dst Port.temporary Reg.value Reg.present

end Sudoku.OuterPreprocessingPorts
