import Sudoku.OuterPreprocessingPorts
import Sudoku.CanonicalTargetDriver

/-! The finite-size branch emits the supplied retained mask as one container. -/
namespace Sudoku.OuterFallbackProgram

open OAI.Algorithms.SubexponentialSAT BitProgram StructuredCalls
open OuterPreprocessingPorts

attribute [local simp] Port.retained Port.parseScratch Port.output Port.temporary
  Reg.parseValue Reg.value Reg.present

def emitPorts : RecordPrograms.Ports 40 160 :=
  ⟨32,33,34,129,134,by decide,by decide,by decide,by decide⟩

abbrev command : Code := .seq (copy Port.retained Port.parseScratch)
  (.seq (Subexp.TupleProgram.pushConst Port.output Reg.parseValue false)
    (CanonicalTargetDriver.emit emitPorts))

def copied (a : Data) : Data :=
  RecoveryProgramStack.copyState Port.retained Port.parseScratch Reg.value Reg.present a

def seeded (a : Data) : Data :=
  Subexp.TupleProgram.pushedState Port.output Reg.parseValue false (copied a)

def final (a : Data) : Data := CanonicalTargetDriver.emitted emitPorts (seeded a)

theorem command_eval (a : Data)
    (htmp : a.stacks Port.temporary = [])
    (hscratch : a.stacks Port.parseScratch = [])
    (hout : a.stacks Port.output = []) :
    Eval command (12 * (a.stacks Port.retained).length + 14) a (final a) := by
  have hcopy := RecoveryProgramStack.copy_eval Port.retained Port.parseScratch Port.temporary
    Reg.value Reg.present (by decide) (by decide) (by decide) (by decide) a htmp
  have hseed := Subexp.TupleProgram.pushConst_eval Port.output Reg.parseValue false (copied a)
  have hemit := CanonicalTargetDriver.emit_eval emitPorts (seeded a)
  have hlen : ((seeded a).stacks emitPorts.source).length = (a.stacks Port.retained).length := by
    simp [seeded, copied, emitPorts, Subexp.TupleProgram.pushedState,
      RecoveryProgramStack.copyState, StackRoutines.copyStacks, hscratch]
  have h := hcopy.seq (hseed.seq hemit)
  convert h using 1 <;> simp only [final, hlen] <;> omega

theorem final_stacks (a : Data)
    (hscratch : a.stacks Port.parseScratch = []) (hout : a.stacks Port.output = []) :
    (final a).stacks = Function.update a.stacks Port.output
      (ProgramEncoding.encodeRecords [(a.stacks Port.retained).reverse]) := by
  funext j
  by_cases hjout : j = Port.output
  · subst j
    have h := CanonicalTargetDriver.emitted_payload emitPorts (seeded a)
    simpa [final, seeded, copied, emitPorts, Subexp.TupleProgram.pushedState,
      RecoveryProgramStack.copyState, StackRoutines.copyStacks, hscratch, hout,
      ProgramEncoding.encodeRecords, Encoding.encodeList, Subexp.TupleProgram.prependRecord]
      using h
  · by_cases hjscratch : j = Port.parseScratch
    · subst j
      have h := CanonicalTargetDriver.emitted_consumes emitPorts (seeded a)
      simpa [final, emitPorts, hscratch, hjout] using h
    · simp [final, CanonicalTargetDriver.emitted, emitPorts, seeded, copied,
        Subexp.TupleProgram.pushedState, Subexp.TupleProgram.escapedState,
        RecoveryProgramStack.copyState, StackRoutines.copyStacks, hjout, hjscratch]

theorem final_core_empty (a : Data) (ha : CoreEmpty a)
    (hscratch : a.stacks Port.parseScratch = []) (hout : a.stacks Port.output = []) :
    CoreEmpty (final a) := by
  constructor
  · intro i
    have hn : «stacks» (by decide) i ≠ Port.output := by
      intro h
      have hv := congrArg Fin.val h
      change i.val = 134 at hv
      omega
    simpa [final_stacks a hscratch hout, hn] using ha.1 i
  · intro i
    have h32 : registers (by decide) i ≠ (32 : Fin 40) := by
      intro h
      have hv := congrArg Fin.val h
      change i.val = 32 at hv
      omega
    have h33 : registers (by decide) i ≠ (33 : Fin 40) := by
      intro h
      have hv := congrArg Fin.val h
      change i.val = 33 at hv
      omega
    have h36 : registers (by decide) i ≠ Reg.value := by
      intro h
      have hv := congrArg Fin.val h
      change i.val = 36 at hv
      omega
    have h37 : registers (by decide) i ≠ Reg.present := by
      intro h
      have hv := congrArg Fin.val h
      change i.val = 37 at hv
      omega
    simpa [final, seeded, copied, CanonicalTargetDriver.emitted, emitPorts,
      Subexp.TupleProgram.pushedState, Subexp.TupleProgram.escapedState,
      RecoveryProgramStack.copyState, readRegs, h32, h33, h36, h37] using ha.2 i

end Sudoku.OuterFallbackProgram
