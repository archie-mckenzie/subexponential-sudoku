import Sudoku.OuterPreprocessingPorts
import Sudoku.DPRecordEmitProgram
import OAI.Algorithms.SubexponentialSAT.BitProgramCompile

/-!
# The physical outer preprocessing input adapter

The single input word contains three escaped fields followed by the raw
candidate-membership mask. The fields hold the binary universe size, the
global unweighted mask records and the full global weighted candidate pairs.
Every parser returns its field in forward order. Two paid transfers preserve
the order of the unframed membership suffix.

The command has fixed control and fixed ports. Its source cost includes all
three parsers, both transfers and, in the program theorem, the final halt.
-/

namespace Sudoku.OuterPreprocessingParser

open OAI.Algorithms.SubexponentialSAT
open BitProgram StructuredCalls
open OuterPreprocessingPorts

attribute [local simp] Port.input Port.parseScratch Port.size Port.globalMasks
  Port.globalWeighted Port.retained Port.temporary Reg.parseValue Reg.parsePresent Reg.parseFound

abbrev Stacks := Fin 160 → Word

def input (size masks weighted retained : Word) : Word :=
  Encoding.frame size ++ (Encoding.frame masks ++ (Encoding.frame weighted ++ retained))

def fieldLength (size masks weighted : Word) : ℕ :=
  size.length + masks.length + weighted.length

theorem input_length (size masks weighted retained : Word) :
    (input size masks weighted retained).length =
      2 * fieldLength size masks weighted + retained.length + 3 := by
  simp only [input, fieldLength, List.length_append, Encoding.length_frame]
  omega

def parseRegisters : Fin 3 → Fin 40 := ![Reg.parseValue, Reg.parsePresent, Reg.parseFound]
def parsePorts (destination : Fin 160) : Fin 4 → Fin 160 :=
  ![Port.input, destination, Port.temporary, Port.parseScratch]

theorem parseRegisters_injective : Function.Injective parseRegisters := by decide

theorem parsePorts_injective (destination : Fin 160)
    (hd : destination ≠ Port.input ∧ destination ≠ Port.temporary ∧
      destination ≠ Port.parseScratch) : Function.Injective (parsePorts destination) := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp_all [parsePorts]

abbrev parse (destination : Fin 160) : Code := .call
  (ProgramLinking.liftProgram DPRecordEmitProgram.parseFrameProgram
    parseRegisters (parsePorts destination))

def UntouchedRegister (j : Fin 40) : Prop :=
  j ≠ Reg.parseValue ∧ j ≠ Reg.parsePresent ∧ j ≠ Reg.parseFound

theorem outside_parseRegisters (j : Fin 40) (hj : UntouchedRegister j) :
    ¬ ∃ i, parseRegisters i = j := by
  rintro ⟨i, hi⟩
  fin_cases i <;> simp_all [parseRegisters, UntouchedRegister]

/-- Each field parser physically consumes one frame and preserves all other
caller stacks. Register framing is retained for the outer driver. -/
theorem parse_eval (destination : Fin 160)
    (hd : destination ≠ Port.input ∧ destination ≠ Port.temporary ∧
      destination ≠ Port.parseScratch)
    (a : Data) (bits tail : Word)
    (hsource : a.stacks Port.input = Encoding.frame bits ++ tail)
    (houtput : a.stacks destination = []) (hscratch : a.stacks Port.parseScratch = []) :
    ∃ b, Eval (parse destination) (9 * bits.length + 8) a b ∧
      b.stacks = Function.update (Function.update a.stacks Port.input tail) destination bits ∧
      (∀ j, UntouchedRegister j → b.regs j = a.regs j) := by
  obtain ⟨b, hb, hs, hr⟩ := DPRecordEmitProgram.parseFrame_lifted_eval parseRegisters
    (parsePorts destination) parseRegisters_injective (parsePorts_injective destination hd)
    a bits tail hsource houtput hscratch
  exact ⟨b, hb, hs, fun j hj => hr j (outside_parseRegisters j hj)⟩

abbrev moveRetained : Code :=
  .seq (RecoveryProgramStack.transfer Port.input Port.parseScratch Reg.parseValue Reg.parsePresent)
    (RecoveryProgramStack.transfer Port.parseScratch Port.retained Reg.parseValue Reg.parsePresent)

/-- The two actual transfers cancel their reversals and empty the scratch. -/
theorem moveRetained_eval (a : Data) (retained : Word)
    (hinput : a.stacks Port.input = retained)
    (hscratch : a.stacks Port.parseScratch = [])
    (houtput : a.stacks Port.retained = []) :
    ∃ b, Eval moveRetained (6 * retained.length + 6) a b ∧
      b.stacks = Function.update (Function.update a.stacks Port.input []) Port.retained retained ∧
      (∀ j, UntouchedRegister j → b.regs j = a.regs j) := by
  let middle := RecoveryProgramStack.transferState Port.input Port.parseScratch
    Reg.parseValue Reg.parsePresent a
  let final := RecoveryProgramStack.transferState Port.parseScratch Port.retained
    Reg.parseValue Reg.parsePresent middle
  have h₁ := RecoveryProgramStack.transfer_eval Port.input Port.parseScratch
    Reg.parseValue Reg.parsePresent (by decide) (by decide) a
  have h₂ := RecoveryProgramStack.transfer_eval Port.parseScratch Port.retained
    Reg.parseValue Reg.parsePresent (by decide) (by decide) middle
  refine ⟨final, ?_, ?_, ?_⟩
  · convert h₁.seq h₂ using 1
    simp only [middle, RecoveryProgramStack.transferState, StackRoutines.transferStacks,
      hinput, Function.update_same, hscratch, List.append_nil, List.length_reverse]
    omega
  · funext j
    by_cases hji : j = Port.input <;> by_cases hjs : j = Port.parseScratch <;>
      by_cases hjo : j = Port.retained <;> subst_vars <;>
      simp_all [final, middle, RecoveryProgramStack.transferState, StackRoutines.transferStacks]
  · intro j hj
    simp [final, middle, RecoveryProgramStack.transferState, readRegs, hj.1, hj.2.1]

/-- Runtime dimensions occur only in stack data, never in the finite syntax. -/
abbrev command : Code := .seq (parse Port.size)
  (.seq (parse Port.globalMasks) (.seq (parse Port.globalWeighted) moveRetained))

def cost (size masks weighted retained : Word) : ℕ :=
  9 * fieldLength size masks weighted + 6 * retained.length + 30

def prepared (store : Stacks) (size masks weighted retained : Word) : Stacks :=
  Function.update (Function.update (Function.update (Function.update
    (Function.update store Port.input []) Port.size size) Port.globalMasks masks)
      Port.globalWeighted weighted) Port.retained retained

def EmptyInputs (a : Data) : Prop :=
  ∀ j ∈ ([Port.parseScratch, Port.size, Port.globalMasks, Port.globalWeighted,
    Port.retained] : List (Fin 160)), a.stacks j = []

/-- The complete input adapter is an actual fixed command; all hypotheses
describe its physical starting data, rather than an execution oracle. -/
theorem command_eval (a : Data) (size masks weighted retained : Word)
    (hinput : a.stacks Port.input = input size masks weighted retained)
    (hempty : EmptyInputs a) :
    ∃ b, Eval command (cost size masks weighted retained) a b ∧
      b.stacks = prepared a.stacks size masks weighted retained ∧
      (∀ j, UntouchedRegister j → b.regs j = a.regs j) := by
  have hs := hempty Port.parseScratch (by simp)
  have hu := hempty Port.size (by simp)
  have hm := hempty Port.globalMasks (by simp)
  have hw := hempty Port.globalWeighted (by simp)
  have hr := hempty Port.retained (by simp)
  let tail₁ := Encoding.frame masks ++ (Encoding.frame weighted ++ retained)
  let tail₂ := Encoding.frame weighted ++ retained
  obtain ⟨a₁, he₁, hs₁, hr₁⟩ := parse_eval Port.size (by decide) a size tail₁
    (by simpa only [input, tail₁] using hinput) hu hs
  obtain ⟨a₂, he₂, hs₂, hr₂⟩ := parse_eval Port.globalMasks (by decide) a₁ masks tail₂
    (by simp [hs₁, tail₁, tail₂]) (by simp [hs₁, hm]) (by simp [hs₁, hs])
  obtain ⟨a₃, he₃, hs₃, hr₃⟩ := parse_eval Port.globalWeighted (by decide) a₂ weighted retained
    (by simp [hs₂, tail₂]) (by simp [hs₂, hs₁, hw]) (by simp [hs₂, hs₁, hs])
  obtain ⟨b, he₄, hs₄, hr₄⟩ := moveRetained_eval a₃ retained
    (by simp [hs₃]) (by simp [hs₃, hs₂, hs₁, hs]) (by simp [hs₃, hs₂, hs₁, hr])
  refine ⟨b, ?_, ?_, ?_⟩
  · convert he₁.seq (he₂.seq (he₃.seq he₄)) using 1
    simp only [cost, fieldLength]
    omega
  · rw [hs₄, hs₃, hs₂, hs₁]
    funext j
    by_cases hji : j = Port.input <;> by_cases hju : j = Port.size <;>
      by_cases hjm : j = Port.globalMasks <;> by_cases hjw : j = Port.globalWeighted <;>
      by_cases hjr : j = Port.retained <;> subst_vars <;> simp_all [prepared]
  · intro j hj
    exact (hr₄ j hj).trans ((hr₃ j hj).trans ((hr₂ j hj).trans (hr₁ j hj)))

theorem cost_le_input (size masks weighted retained : Word) :
    cost size masks weighted retained ≤ 9 * ((input size masks weighted retained).length + 1) := by
  rw [input_length]
  unfold cost
  omega

abbrev program := compiled command Port.input Port.retained

def initialData (bits : Word) : Data :=
  ⟨fun _ => false, Function.update (fun _ => []) Port.input bits⟩

def preparedData (regs : Fin 40 → Bool) (size masks weighted retained : Word) : Data :=
  ⟨regs, prepared (fun _ => []) size masks weighted retained⟩

/-- The ordinary single-input convention provides every required empty
workspace. The only registers allowed to change are the three parser bits. -/
theorem command_initial (size masks weighted retained : Word) :
    ∃ regs,
      Eval command (cost size masks weighted retained)
        (initialData (input size masks weighted retained))
        (preparedData regs size masks weighted retained) ∧
      (∀ j, UntouchedRegister j → regs j = false) := by
  let a := initialData (input size masks weighted retained)
  obtain ⟨b, he, hs, hr⟩ := command_eval a size masks weighted retained
    (by simp [a, initialData]) (by
      intro j hj
      have hne : j ≠ Port.input := by intro h; subst j; simp at hj
      simp [a, initialData, hne])
  have hb : b = preparedData b.regs size masks weighted retained := by
    apply congrArg₂ StructuredProgram.State.mk
    · rfl
    · rw [hs]
      funext j
      simp [preparedData, prepared, a, initialData, Function.update_apply]
  refine ⟨b.regs, ?_, ?_⟩
  · rw [hb] at he
    exact he
  · intro j hj
    exact hr j hj

/-- Source execution starts on the single raw input stack. Its endpoint has
exactly the four prepared fields; every other stack is empty. -/
theorem program_runs (size masks weighted retained : Word) :
    ∃ regs,
      RunsIn program (10 * ((input size masks weighted retained).length + 1))
        (BitProgram.initial program (input size masks weighted retained))
        ((preparedData regs size masks weighted retained).withPC none) ∧
      (∀ j, UntouchedRegister j → regs j = false) := by
  obtain ⟨regs, he, hr⟩ := command_initial size masks weighted retained
  have hc := cost_le_input size masks weighted retained
  refine ⟨regs, ⟨cost size masks weighted retained + 1, by omega, ?_⟩, hr⟩
  have ht := compiled_halt_trace he Port.input Port.retained
  have hstart :
      (initialData (input size masks weighted retained)).withPC (some program.entry) =
        BitProgram.initial program (input size masks weighted retained) := by
    apply congrArg (fun store => BitProgram.Cfg.mk (some program.entry) (fun _ => false) store)
    funext j
    simp [initialData, BitProgram.initial, Function.update_apply, program, compiled]
  change Trace program _
    ((initialData (input size masks weighted retained)).withPC (some program.entry)) _ at ht
  rw [hstart] at ht
  exact ht

theorem primitive_runs (size masks weighted retained : Word) :
    ∃ regs,
      Computation.RunsIn (BitProgram.primitive program).step
        (BitProgram.primitiveOverhead program *
          (10 * ((input size masks weighted retained).length + 1)))
        (BitProgram.primitiveCfg program
          (BitProgram.initial program (input size masks weighted retained)))
        (BitProgram.primitiveCfg program
          ((preparedData regs size masks weighted retained).withPC none)) ∧
      (∀ j, UntouchedRegister j → regs j = false) := by
  obtain ⟨regs, he, hr⟩ := program_runs size masks weighted retained
  exact ⟨regs, BitProgram.primitive_execution program he, hr⟩

/-- In particular, all registers of the embedded canonical-family machine
are zero at this physical stage boundary. -/
theorem prepared_core_registers (regs : Fin 40 → Bool)
    (hregs : ∀ j, UntouchedRegister j → regs j = false) :
    ∀ i : Fin 32, regs (registers (by decide) i) = false := by
  intro i
  apply hregs
  unfold UntouchedRegister
  have hi : (registers (by decide) i).val < 32 := i.isLt
  constructor
  · intro h; have hv := congrArg Fin.val h; change _ = 32 at hv; omega
  constructor
  · intro h; have hv := congrArg Fin.val h; change _ = 33 at hv; omega
  · intro h; have hv := congrArg Fin.val h; change _ = 34 at hv; omega

end Sudoku.OuterPreprocessingParser
