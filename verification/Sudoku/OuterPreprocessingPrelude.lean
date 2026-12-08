import Sudoku.OuterPreprocessingParser
import Sudoku.OuterParameterStage

/-!
# Executing the raw-input preprocessing prelude

The fixed parser is composed with the actual parameter-preparation machine.
Starting with one raw input word, the resulting state contains the computed
parameter bank and the four preserved input fields. The reusable core is
empty and the finite-size branch bit has its specified numerical value.

The parameter-bank storage bound comes from its executing source trace.
There is no preloaded schedule or assumed parameter computation in this
stage's input contract.
-/

namespace Sudoku.OuterPreprocessingPrelude

open OAI.Algorithms.SubexponentialSAT
open BitProgram StructuredCalls
open OuterPreprocessingPorts

/-- Neither input dimensions nor their bit lengths affect the control graph. -/
abbrev command : Code := .seq OuterPreprocessingParser.command OuterParameterStage.command

def bound (size masks weighted retained : Word) : ℕ :=
  OuterPreprocessingParser.cost size masks weighted retained +
    OuterParameterStage.bound (BinaryArithmetic.toNat size) size.length

private theorem prepared_low (regs : Fin 40 → Bool)
    (size masks weighted retained : Word) (j : Fin 160) (hj : j.val < 128) :
    (OuterPreprocessingParser.preparedData regs size masks weighted retained).stacks j = [] := by
  have hi : j ≠ Port.input := by intro h; have hv := congrArg Fin.val h; change _ = 128 at hv; omega
  have hu : j ≠ Port.size := by intro h; have hv := congrArg Fin.val h; change _ = 130 at hv; omega
  have hm : j ≠ Port.globalMasks := by
    intro h; have hv := congrArg Fin.val h; change _ = 131 at hv; omega
  have hw : j ≠ Port.globalWeighted := by
    intro h; have hv := congrArg Fin.val h; change _ = 132 at hv; omega
  have hr : j ≠ Port.retained := by
    intro h; have hv := congrArg Fin.val h; change _ = 133 at hv; omega
  simp [OuterPreprocessingParser.preparedData, OuterPreprocessingParser.prepared,
    hi, hu, hm, hw, hr]

/-- All parameter-program preconditions follow from the ordinary parser
endpoint. In particular, no parameter word is provided for free. -/
theorem parser_ready (regs : Fin 40 → Bool) (size masks weighted retained : Word)
    (hregs : ∀ j, OuterPreprocessingParser.UntouchedRegister j → regs j = false) :
    OuterParameterStage.Ready
      (OuterPreprocessingParser.preparedData regs size masks weighted retained) := by
  constructor
  · constructor
    · intro i
      apply prepared_low
      change i.val < 128
      omega
    · exact OuterPreprocessingParser.prepared_core_registers regs hregs
  · intro i
    apply prepared_low
    change 64 + i.val < 128
    omega
  · simp [OuterPreprocessingParser.preparedData, OuterPreprocessingParser.prepared,
      Port.input, Port.size, Port.globalMasks, Port.globalWeighted, Port.retained, Port.temporary]

structure Result (size masks weighted retained : Word) (b : Data)
    (d : ParameterPreparationProgram.Data) : Prop where
  parameters : ParameterPreparationProgram.Result (BinaryArithmetic.toNat size) d
  bank : ∀ i, b.stacks (parameterStacks i) = d.stacks i
  storage : stackBits d.stacks ≤ size.length +
    ParameterPreparationProgram.timeBound (BinaryArithmetic.toNat size) size.length
  core : CoreEmpty b
  large : b.regs Reg.large = decide
    (4 * ComputableContainerSchedule.fingerprintLimit (BinaryArithmetic.toNat size) ≤
      BinaryArithmetic.toNat size)
  highStacks : ∀ j, 89 ≤ j.val → b.stacks j =
    OuterPreprocessingParser.prepared (fun _ => []) size masks weighted retained j

/-- The exact parameter-step count is retained, so this statement directly
composes the two actual source executions. -/
theorem command_eval (size masks weighted retained : Word) :
    ∃ t b d,
      Eval command (OuterPreprocessingParser.cost size masks weighted retained + t)
        (OuterPreprocessingParser.initialData
          (OuterPreprocessingParser.input size masks weighted retained)) b ∧
      t ≤ OuterParameterStage.bound (BinaryArithmetic.toNat size) size.length ∧
      Result size masks weighted retained b d := by
  obtain ⟨regs, hp, hr⟩ := OuterPreprocessingParser.command_initial size masks weighted retained
  let a := OuterPreprocessingParser.preparedData regs size masks weighted retained
  have ha : OuterParameterStage.Ready a := parser_ready regs size masks weighted retained hr
  obtain ⟨t, b, d, ht, htime, hd⟩ := OuterParameterStage.command_eval a ha
  have hsize : a.stacks Port.size = size := by
    simp [a, OuterPreprocessingParser.preparedData, OuterPreprocessingParser.prepared,
      Port.input, Port.size, Port.globalMasks, Port.globalWeighted, Port.retained]
  refine ⟨t, b, d, hp.seq ht, ?_, ?_⟩
  · simpa only [hsize] using htime
  · constructor
    · simpa only [hsize] using hd.parameters
    · exact hd.bank
    · simpa only [hsize] using hd.storage
    · exact hd.core
    · simpa only [hsize] using hd.large
    · intro j hj
      exact hd.highStacks j hj

/-- Complete ordinary-input execution with the sum of the measured stage
budgets. Every destination other than the parameter bank and four fields is
empty, as expressed by `Result.core` and `Result.highStacks`. -/
theorem command_initial (size masks weighted retained : Word) :
    ∃ n b d,
      Eval command n
        (OuterPreprocessingParser.initialData
          (OuterPreprocessingParser.input size masks weighted retained)) b ∧
      n ≤ bound size masks weighted retained ∧
      Result size masks weighted retained b d := by
  obtain ⟨t, b, d, he, ht, hd⟩ := command_eval size masks weighted retained
  exact ⟨OuterPreprocessingParser.cost size masks weighted retained + t, b, d, he,
    Nat.add_le_add_left ht _, hd⟩

abbrev program := compiled command Port.input Port.retained

theorem program_runs (size masks weighted retained : Word) :
    ∃ b d,
      Result size masks weighted retained b d ∧
      RunsIn program (bound size masks weighted retained + 1)
        (BitProgram.initial program (OuterPreprocessingParser.input size masks weighted retained))
        (b.withPC none) := by
  obtain ⟨n, b, d, he, hn, hd⟩ := command_initial size masks weighted retained
  refine ⟨b, d, hd, n + 1, Nat.add_le_add_right hn 1, ?_⟩
  have ht := compiled_halt_trace he Port.input Port.retained
  have hstart :
      (OuterPreprocessingParser.initialData
        (OuterPreprocessingParser.input size masks weighted retained)).withPC (some program.entry) =
      BitProgram.initial program (OuterPreprocessingParser.input size masks weighted retained) := by
    apply congrArg (fun store => BitProgram.Cfg.mk (some program.entry) (fun _ => false) store)
    funext j
    simp only [OuterPreprocessingParser.initialData, BitProgram.initial, Function.update_apply,
      show program.inputStack = Port.input from rfl]
  change Trace program _
    ((OuterPreprocessingParser.initialData
      (OuterPreprocessingParser.input size masks weighted retained)).withPC
        (some program.entry)) _ at ht
  rw [hstart] at ht
  exact ht

theorem primitive_runs (size masks weighted retained : Word) :
    ∃ b d,
      Result size masks weighted retained b d ∧
      Computation.RunsIn (BitProgram.primitive program).step
        (BitProgram.primitiveOverhead program * (bound size masks weighted retained + 1))
        (BitProgram.primitiveCfg program
          (BitProgram.initial program (OuterPreprocessingParser.input size masks weighted retained)))
        (BitProgram.primitiveCfg program (b.withPC none)) := by
  obtain ⟨b, d, hd, he⟩ := program_runs size masks weighted retained
  exact ⟨b, d, hd, BitProgram.primitive_execution program he⟩

/-- The prelude has linear parsing cost and the parameter program's explicit
quadratic envelope, expressed in the decoded universe size and input bits. -/
theorem bound_le_polynomial (size masks weighted retained : Word) :
    bound size masks weighted retained ≤
      9 * ((OuterPreprocessingParser.input size masks weighted retained).length + 1) +
        2 ^ 46 * (BinaryArithmetic.toNat size + size.length + 16) ^ 2 := by
  exact Nat.add_le_add
    (OuterPreprocessingParser.cost_le_input size masks weighted retained)
    (OuterParameterStage.bound_polynomial (BinaryArithmetic.toNat size) size.length)

end Sudoku.OuterPreprocessingPrelude
