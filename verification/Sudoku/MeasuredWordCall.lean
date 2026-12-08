import Sudoku.MeasuredSATCall
import Sudoku.RecoveryProgramStack

/-!
# A measured call retaining the complete returned word

Recovery returns a status bit followed by a candidate mask. This fixed
wrapper copies the whole output word to a caller-owned stack, then physically
clears every source stack and register. Its only execution premise is an
actual source trace of the called finite program.
-/

namespace Sudoku.MeasuredWordCall

open OAI.Algorithms.SubexponentialSAT
open BitProgram StructuredCalls
open MeasuredSATCall (ports ports_length mem_ports)

variable {r s l R S : ℕ}

def command (p : Program r s l) (register : Fin r → Fin R) (stack : Fin s → Fin S)
    (value present : Fin R) (destination temporary : Fin S) : Cmd R S :=
  .seq (.call (ProgramLinking.liftProgram p register stack))
    (.seq (RecoveryProgramStack.copy (stack p.outputStack) destination temporary value present)
      (CallWorkspace.reset value present (ports stack) (ports register)))

noncomputable def copied (p : Program r s l)
    (register : Fin r → Fin R) (stack : Fin s → Fin S)
    (value present : Fin R) (destination : Fin S)
    (frame : State R S) (final : State r s) : State R S :=
  RecoveryProgramStack.copyState (stack p.outputStack) destination value present
    (embedState register stack frame final)

noncomputable def result (p : Program r s l)
    (register : Fin r → Fin R) (stack : Fin s → Fin S)
    (value present : Fin R) (destination : Fin S)
    (frame : State R S) (final : State r s) : State R S :=
  CallWorkspace.resetState value present (ports stack) (ports register)
    (copied p register stack value present destination frame final)

noncomputable def time (p : Program r s l)
    (register : Fin r → Fin R) (stack : Fin s → Fin S)
    (value present : Fin R) (destination : Fin S)
    (frame : State R S) (final : State r s) (t : ℕ) : ℕ :=
  t + ((7 * (final.stacks p.outputStack).length + 5) +
    (CallWorkspace.clearTime value present (ports stack)
      (copied p register stack value present destination frame final) +
        (ports register).length))

theorem execute_embedded (p : Program r s l)
    (register : Fin r → Fin R) (stack : Fin s → Fin S)
    (value present : Fin R) (destination temporary : Fin S) (frame : State R S)
    (hregister : Function.Injective register) (hstack : Function.Injective stack)
    (hdestination : ¬ ∃ i, stack i = destination)
    (htemporary : ¬ ∃ i, stack i = temporary)
    (htd : temporary ≠ destination) (hvp : value ≠ present)
    (hempty : frame.stacks temporary = [])
    {input : List Bool} {t : ℕ} {final : State r s}
    (htrace : Trace p t (initial p input) (final.withPC none)) :
    Eval (command p register stack value present destination temporary)
      (time p register stack value present destination frame final t)
      (embedState register stack frame (StructuredProgram.ioState p.inputStack input))
      (result p register stack value present destination frame final) := by
  have hsd : stack p.outputStack ≠ destination :=
    fun h => hdestination ⟨p.outputStack, h⟩
  have hst : stack p.outputStack ≠ temporary :=
    fun h => htemporary ⟨p.outputStack, h⟩
  have htmp : (embedState register stack frame final).stacks temporary = [] := by
    rw [embedState_stack_frame register stack frame final temporary htemporary]
    exact hempty
  have hc := RecoveryProgramStack.copy_eval (stack p.outputStack) destination temporary
    value present hsd hst htd hvp (embedState register stack frame final) htmp
  rw [embedState_stack register stack frame final hstack p.outputStack] at hc
  exact (eval_call_lifted p register stack frame hregister hstack htrace).seq
    (hc.seq (CallWorkspace.reset_eval value present (ports stack) (ports register) _))

theorem copied_source_stack (p : Program r s l)
    (register : Fin r → Fin R) (stack : Fin s → Fin S)
    (value present : Fin R) (destination : Fin S)
    (frame : State R S) (final : State r s) (hstack : Function.Injective stack)
    (hdestination : ¬ ∃ i, stack i = destination) (j : Fin s) :
    (copied p register stack value present destination frame final).stacks (stack j) =
      final.stacks j := by
  have hne : stack j ≠ destination := fun h => hdestination ⟨j, h⟩
  simp only [copied, RecoveryProgramStack.copyState, StackRoutines.copyStacks,
    Function.update_of_ne hne]
  exact embedState_stack register stack frame final hstack j

/-- Copying and erasing cannot cost more than a fixed linear function of
the actual source run's input length and transition count. -/
theorem time_le (p : Program r s l)
    (register : Fin r → Fin R) (stack : Fin s → Fin S)
    (value present : Fin R) (destination : Fin S) (frame : State R S)
    (hstack : Function.Injective stack)
    (hdestination : ¬ ∃ i, stack i = destination)
    {input : List Bool} {t : ℕ} {final : State r s}
    (htrace : Trace p t (initial p input) (final.withPC none)) :
    time p register stack value present destination frame final t ≤
      10 * t + 9 * input.length + 3 * s + r + 5 := by
  let b := copied p register stack value present destination frame final
  have hbits : stackBits final.stacks ≤ input.length + t := by
    have hb := trace_dataBits p htrace
    rw [initial_dataBits] at hb
    simpa only [dataBits, StructuredProgram.State.withPC] using hb
  have houtput : (final.stacks p.outputStack).length ≤ stackBits final.stacks := by
    unfold stackBits
    exact Finset.single_le_sum (fun i _ => Nat.zero_le ((final.stacks i).length))
      (Finset.mem_univ p.outputStack)
  have hport (j : Fin s) : (b.stacks (stack j)).length = (final.stacks j).length := by
    rw [copied_source_stack p register stack value present destination frame final
      hstack hdestination]
  have hsum : ((ports stack).map (fun j => (b.stacks j).length)).sum =
      stackBits final.stacks := by
    simp only [ports, List.map_map, Function.comp_def, hport]
    rw [← List.ofFn_eq_map, List.sum_ofFn]
    rfl
  have hc := CallWorkspace.reset_time_le value present (ports stack) (ports register) b
  rw [hsum, ports_length, ports_length] at hc
  unfold time
  change t + ((7 * (final.stacks p.outputStack).length + 5) +
    (CallWorkspace.clearTime value present (ports stack) b + (ports register).length)) ≤ _
  rw [ports_length]
  omega

theorem result_source_stack (p : Program r s l)
    (register : Fin r → Fin R) (stack : Fin s → Fin S)
    (value present : Fin R) (destination : Fin S) (frame : State R S)
    (final : State r s) (j : Fin s) :
    (result p register stack value present destination frame final).stacks (stack j) = [] := by
  rw [result, CallWorkspace.reset_stack]
  simp

theorem result_source_register (p : Program r s l)
    (register : Fin r → Fin R) (stack : Fin s → Fin S)
    (value present : Fin R) (destination : Fin S) (frame : State R S)
    (final : State r s) (j : Fin r) :
    (result p register stack value present destination frame final).regs (register j) = false := by
  apply CallWorkspace.reset_register
  simp

theorem result_word (p : Program r s l)
    (register : Fin r → Fin R) (stack : Fin s → Fin S)
    (value present : Fin R) (destination : Fin S) (frame : State R S)
    (final : State r s) (hstack : Function.Injective stack)
    (hdestination : ¬ ∃ i, stack i = destination) :
    (result p register stack value present destination frame final).stacks destination =
      final.stacks p.outputStack ++ frame.stacks destination := by
  rw [result, CallWorkspace.reset_stack, if_neg (by simpa using hdestination)]
  simp only [copied, RecoveryProgramStack.copyState, StackRoutines.copyStacks,
    Function.update_self]
  rw [embedState_stack register stack frame final hstack p.outputStack,
    embedState_stack_frame register stack frame final destination hdestination]

theorem result_frame_stack (p : Program r s l)
    (register : Fin r → Fin R) (stack : Fin s → Fin S)
    (value present : Fin R) (destination : Fin S) (frame : State R S)
    (final : State r s) (j : Fin S)
    (hj : ¬ ∃ i, stack i = j) (hd : j ≠ destination) :
    (result p register stack value present destination frame final).stacks j = frame.stacks j := by
  rw [result, CallWorkspace.reset_stack, if_neg (by simpa using hj)]
  simp only [copied, RecoveryProgramStack.copyState, StackRoutines.copyStacks,
    Function.update_of_ne hd]
  exact embedState_stack_frame register stack frame final j hj

theorem result_frame_register (p : Program r s l)
    (register : Fin r → Fin R) (stack : Fin s → Fin S)
    (value present : Fin R) (destination : Fin S) (frame : State R S)
    (final : State r s) (j : Fin R)
    (hj : ¬ ∃ i, register i = j) (hv : j ≠ value) (hp : j ≠ present) :
    (result p register stack value present destination frame final).regs j = frame.regs j := by
  simp only [result, CallWorkspace.resetState, RegisterResetProgram.cleared,
    if_neg (show j ∉ ports register by simpa using hj)]
  rw [CallWorkspace.clearedMany_register _ _ _ _ _ hv hp]
  simp only [copied, RecoveryProgramStack.copyState]
  rw [StackRoutines.readRegs_frame _ value present j none hv hp]
  exact embedState_register_frame register stack frame final j hj

/-- The copied word survives on the caller's destination, while the called
program's whole workspace is ready for a fresh invocation. -/
theorem execute_from_state (p : Program r s l)
    (register : Fin r → Fin R) (stack : Fin s → Fin S)
    (value present : Fin R) (destination temporary : Fin S) (a : State R S)
    (hregister : Function.Injective register) (hstack : Function.Injective stack)
    (hdestination : ¬ ∃ i, stack i = destination)
    (htemporary : ¬ ∃ i, stack i = temporary)
    (htd : temporary ≠ destination) (hvp : value ≠ present)
    (hempty : a.stacks temporary = [])
    {input : List Bool} {t : ℕ} {final : State r s}
    (hregs : ∀ i, a.regs (register i) = false)
    (hstacks : ∀ i, a.stacks (stack i) = if i = p.inputStack then input else [])
    (htrace : Trace p t (initial p input) (final.withPC none)) :
    ∃ n b, Eval (command p register stack value present destination temporary) n a b ∧
      n ≤ 10 * t + 9 * input.length + 3 * s + r + 5 ∧
      (∀ i, b.regs (register i) = false) ∧
      (∀ i, b.stacks (stack i) = []) ∧
      b.stacks destination = final.stacks p.outputStack ++ a.stacks destination ∧
      (∀ j, (¬ ∃ i, stack i = j) → j ≠ destination → b.stacks j = a.stacks j) ∧
      (∀ j, (¬ ∃ i, register i = j) → j ≠ value → j ≠ present → b.regs j = a.regs j) := by
  refine ⟨time p register stack value present destination a final t,
    result p register stack value present destination a final, ?_,
    time_le p register stack value present destination a hstack hdestination htrace,
    result_source_register p register stack value present destination a final,
    result_source_stack p register stack value present destination a final,
    result_word p register stack value present destination a final hstack hdestination,
    result_frame_stack p register stack value present destination a final,
    result_frame_register p register stack value present destination a final⟩
  have h := execute_embedded p register stack value present destination temporary a
    hregister hstack hdestination htemporary htd hvp hempty htrace
  rwa [MeasuredSATCall.embedded_initial_eq p register stack a input
    hregister hstack hregs hstacks] at h

end Sudoku.MeasuredWordCall
