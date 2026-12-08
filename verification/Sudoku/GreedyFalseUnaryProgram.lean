import Sudoku.GreedyZeroMaskProgram
import OAI.Algorithms.SubexponentialSAT.CounterConversions
import OAI.Algorithms.SubexponentialSAT.SubexpScanPrimitives

/-!
# Paid binary-to-false-unary conversion

The existing concrete binary counter emits one true bit per positive value.
A second fixed scan changes those unary bits to false, leaving the result in
the original input slot. Both phases execute finite Boolean-stack programs.
-/

namespace Sudoku.GreedyFalseUnaryProgram

open OAI.Algorithms.SubexponentialSAT
open BitProgram StructuredCalls SubexpScanPrimitives

abbrev Data := State 3 3

def zeroRegisters (i : Fin 2) : Fin 3 := i.castLE (by decide)
def zeroStacks : Fin 2 → Fin 3 := ![1, 0]

theorem zeroRegisters_injective : Function.Injective zeroRegisters := by
  intro a b h
  exact Fin.ext (congrArg (fun i : Fin 3 => i.val) h)

theorem zeroStacks_injective : Function.Injective zeroStacks := by decide

abbrev zeroCall : Cmd 3 3 := .call (ProgramLinking.liftProgram
  GreedyZeroMaskProgram.program zeroRegisters zeroStacks)

abbrev command : Cmd 3 3 := .seq (.call CounterConversions.unaryProgram) zeroCall
def program := compiled command 0 0

theorem zero_eval (count : ℕ) :
    Eval zeroCall (4 * count + 3)
      (CounterConversions.state CounterConversions.zeroRegs [] (List.replicate count true))
      (CounterConversions.state CounterConversions.zeroRegs (List.replicate count false) []) := by
  let frame := CounterConversions.state CounterConversions.zeroRegs [] (List.replicate count true)
  let a := GreedyZeroMaskProgram.data false false (List.replicate count true) []
  let b := GreedyZeroMaskProgram.data false false [] (List.replicate count false)
  have ht : Trace GreedyZeroMaskProgram.program (4 * count + 3)
      (a.withPC (some GreedyZeroMaskProgram.program.entry)) (b.withPC none) := by
    simpa [a, b, GreedyZeroMaskProgram.data, GreedyZeroMaskProgram.cfg,
      GreedyZeroMaskProgram.final, GreedyZeroMaskProgram.program,
      StructuredProgram.State.withPC] using
        GreedyZeroMaskProgram.zero_trace (List.replicate count true) [] false false
  have he := eval_call_lifted GreedyZeroMaskProgram.program zeroRegisters zeroStacks frame
    zeroRegisters_injective zeroStacks_injective ht
  have ha : embedState zeroRegisters zeroStacks frame a = frame := by
    apply embedState_eq zeroRegisters zeroStacks zeroRegisters_injective zeroStacks_injective frame frame a
    · intro i
      fin_cases i <;> rfl
    · intro i
      fin_cases i <;> rfl
    · intros; rfl
    · intros; rfl
  have hb : embedState zeroRegisters zeroStacks frame b =
      CounterConversions.state CounterConversions.zeroRegs (List.replicate count false) [] := by
    apply embedState_eq zeroRegisters zeroStacks zeroRegisters_injective zeroStacks_injective frame _ b
    · intro i
      fin_cases i <;> rfl
    · intro i
      fin_cases i <;> rfl
    · intro i hi
      fin_cases i
      · exact False.elim (hi ⟨0, rfl⟩)
      · exact False.elim (hi ⟨1, rfl⟩)
      · rfl
    · intro i hi
      fin_cases i
      · exact False.elim (hi ⟨1, rfl⟩)
      · exact False.elim (hi ⟨0, rfl⟩)
      · rfl
  rwa [ha, hb] at he

/-- The runtime depends polynomially on the numeric value. This converter is
used only for the polynomial-sized greedy threshold and mask parameters. -/
theorem runs (regs : Fin 3 → Bool) (bits : List Bool) :
    RunsIn program (36 * (CounterPrograms.value bits + 1) * (bits.length + 1))
      ((CounterConversions.state regs bits []).withPC (some program.entry))
      ((CounterConversions.state CounterConversions.zeroRegs
        (List.replicate (CounterPrograms.value bits) false) []).withPC none) := by
  obtain ⟨n, hn, ht⟩ := CounterConversions.unary_runs regs bits []
  have hc : Eval (.call CounterConversions.unaryProgram) n
      (CounterConversions.state regs bits [])
      (CounterConversions.state CounterConversions.zeroRegs []
        (List.replicate (CounterPrograms.value bits) true)) := by
    apply Eval.call
    simpa only [List.append_nil] using ht
  have hz := zero_eval (CounterPrograms.value bits)
  have h := compiled_halt_trace (hc.seq hz) 0 0
  refine ⟨n + (4 * CounterPrograms.value bits + 3) + 1, ?_, h⟩
  dsimp [CounterConversions.runtimeBound] at hn
  nlinarith [Nat.zero_le (CounterPrograms.value bits * bits.length)]

theorem runs_toNat (regs : Fin 3 → Bool) (bits : List Bool) :
    RunsIn program (36 * (BinaryArithmetic.toNat bits + 1) * (bits.length + 1))
      ((CounterConversions.state regs bits []).withPC (some program.entry))
      ((CounterConversions.state CounterConversions.zeroRegs
        (List.replicate (BinaryArithmetic.toNat bits) false) []).withPC none) := by
  simpa only [CounterPrograms.value_eq_toNat] using runs regs bits

end Sudoku.GreedyFalseUnaryProgram
