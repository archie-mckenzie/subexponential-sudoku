import Sudoku.MeasuredSATCall
import Sudoku.RecoveryProgramStack

/-!
# A measured source call retaining two complete output words

The first canonical-DP call returns both an optimum word and a feasibility
bit. This wrapper physically copies both selected source stacks to caller
stacks, then erases every source stack and register before reuse.
-/

namespace Sudoku.MeasuredPairCall

open OAI.Algorithms.SubexponentialSAT
open BitProgram StructuredCalls
open MeasuredSATCall (ports ports_length mem_ports)

variable {r s l R S : ℕ}

def command (p : Program r s l) (register : Fin r → Fin R) (stack : Fin s → Fin S)
    (first second : Fin s) (dstFirst dstSecond tmp : Fin S)
    (value present : Fin R) : Cmd R S :=
  .seq (.call (ProgramLinking.liftProgram p register stack))
    (.seq (RecoveryProgramStack.copy (stack first) dstFirst tmp value present)
      (.seq (RecoveryProgramStack.copy (stack second) dstSecond tmp value present)
        (CallWorkspace.reset value present (ports stack) (ports register))))

noncomputable def copied (register : Fin r → Fin R) (stack : Fin s → Fin S)
    (first second : Fin s) (dstFirst dstSecond : Fin S) (value present : Fin R)
    (frame : State R S) (final : State r s) : State R S :=
  RecoveryProgramStack.copyState (stack second) dstSecond value present
    (RecoveryProgramStack.copyState (stack first) dstFirst value present
      (embedState register stack frame final))

noncomputable def result (register : Fin r → Fin R) (stack : Fin s → Fin S)
    (first second : Fin s) (dstFirst dstSecond : Fin S) (value present : Fin R)
    (frame : State R S) (final : State r s) : State R S :=
  CallWorkspace.resetState value present (ports stack) (ports register)
    (copied register stack first second dstFirst dstSecond value present frame final)

noncomputable def time (register : Fin r → Fin R) (stack : Fin s → Fin S)
    (first second : Fin s) (dstFirst dstSecond : Fin S) (value present : Fin R)
    (frame : State R S) (final : State r s) (t : ℕ) : ℕ :=
  t + ((7 * (final.stacks first).length + 5) +
    ((7 * (final.stacks second).length + 5) +
      (CallWorkspace.clearTime value present (ports stack)
        (copied register stack first second dstFirst dstSecond value present frame final) +
          (ports register).length)))

theorem execute_embedded (p : Program r s l)
    (register : Fin r → Fin R) (stack : Fin s → Fin S)
    (first second : Fin s) (dstFirst dstSecond tmp : Fin S)
    (value present : Fin R) (frame : State R S)
    (hregister : Function.Injective register) (hstack : Function.Injective stack)
    (hfirst : ¬ ∃ i, stack i = dstFirst) (hsecond : ¬ ∃ i, stack i = dstSecond)
    (htmp : ¬ ∃ i, stack i = tmp)
    (htf : tmp ≠ dstFirst) (hts : tmp ≠ dstSecond) (hvp : value ≠ present)
    (hempty : frame.stacks tmp = [])
    {input : List Bool} {t : ℕ} {final : State r s}
    (htrace : Trace p t (initial p input) (final.withPC none)) :
    Eval (command p register stack first second dstFirst dstSecond tmp value present)
      (time register stack first second dstFirst dstSecond value present frame final t)
      (embedState register stack frame (StructuredProgram.ioState p.inputStack input))
      (result register stack first second dstFirst dstSecond value present frame final) := by
  let a := embedState register stack frame final
  let b := RecoveryProgramStack.copyState (stack first) dstFirst value present a
  have hsourceFirst : stack first ≠ dstFirst := fun h => hfirst ⟨first, h⟩
  have hsourceSecond : stack second ≠ dstSecond := fun h => hsecond ⟨second, h⟩
  have hsourceTmp (i : Fin s) : stack i ≠ tmp := fun h => htmp ⟨i, h⟩
  have ha : a.stacks tmp = [] := by
    rw [embedState_stack_frame register stack frame final tmp htmp]
    exact hempty
  have h₁ := RecoveryProgramStack.copy_eval (stack first) dstFirst tmp value present
    hsourceFirst (hsourceTmp first) htf hvp a ha
  have hb : b.stacks tmp = [] := by
    simp [b, RecoveryProgramStack.copyState, StackRoutines.copyStacks, htf, ha]
  have h₂ := RecoveryProgramStack.copy_eval (stack second) dstSecond tmp value present
    hsourceSecond (hsourceTmp second) hts hvp b hb
  have hfirstLength : (a.stacks (stack first)).length = (final.stacks first).length := by
    rw [embedState_stack register stack frame final hstack first]
  have hsecondLength : (b.stacks (stack second)).length = (final.stacks second).length := by
    have hne : stack second ≠ dstFirst := fun h => hfirst ⟨second, h⟩
    simp only [b, RecoveryProgramStack.copyState, StackRoutines.copyStacks,
      Function.update_of_ne hne]
    rw [embedState_stack register stack frame final hstack second]
  have h := (eval_call_lifted p register stack frame hregister hstack
    (a := StructuredProgram.ioState p.inputStack input) (b := final) htrace).seq
    (h₁.seq (h₂.seq (CallWorkspace.reset_eval value present (ports stack) (ports register) _)))
  simpa only [command, time, result, copied, a, b, hfirstLength, hsecondLength] using h

theorem copied_source (register : Fin r → Fin R) (stack : Fin s → Fin S)
    (first second : Fin s) (dstFirst dstSecond : Fin S) (value present : Fin R)
    (frame : State R S) (final : State r s) (hstack : Function.Injective stack)
    (hfirst : ¬ ∃ i, stack i = dstFirst) (hsecond : ¬ ∃ i, stack i = dstSecond)
    (j : Fin s) :
    (copied register stack first second dstFirst dstSecond value present frame final).stacks
      (stack j) = final.stacks j := by
  have hf : stack j ≠ dstFirst := fun h => hfirst ⟨j, h⟩
  have hs : stack j ≠ dstSecond := fun h => hsecond ⟨j, h⟩
  simp only [copied, RecoveryProgramStack.copyState, StackRoutines.copyStacks,
    Function.update_of_ne hf, Function.update_of_ne hs]
  exact embedState_stack register stack frame final hstack j

/-- Both copied lengths and erasure are bounded by the actual source run's
live stack bits. The generous factor allows even coincident source outputs. -/
theorem time_le (p : Program r s l)
    (register : Fin r → Fin R) (stack : Fin s → Fin S)
    (first second : Fin s) (dstFirst dstSecond : Fin S) (value present : Fin R)
    (frame : State R S) (hstack : Function.Injective stack)
    (hfirst : ¬ ∃ i, stack i = dstFirst) (hsecond : ¬ ∃ i, stack i = dstSecond)
    {input : List Bool} {t : ℕ} {final : State r s}
    (htrace : Trace p t (initial p input) (final.withPC none)) :
    time register stack first second dstFirst dstSecond value present frame final t ≤
      17 * t + 16 * input.length + 3 * s + r + 10 := by
  let b := copied register stack first second dstFirst dstSecond value present frame final
  have hbits : stackBits final.stacks ≤ input.length + t := by
    have hb := trace_dataBits p htrace
    rw [initial_dataBits] at hb
    simpa only [dataBits, StructuredProgram.State.withPC] using hb
  have hfirstLen : (final.stacks first).length ≤ stackBits final.stacks := by
    exact Finset.single_le_sum (fun i _ => Nat.zero_le ((final.stacks i).length))
      (Finset.mem_univ first)
  have hsecondLen : (final.stacks second).length ≤ stackBits final.stacks := by
    exact Finset.single_le_sum (fun i _ => Nat.zero_le ((final.stacks i).length))
      (Finset.mem_univ second)
  have hport (j : Fin s) : (b.stacks (stack j)).length = (final.stacks j).length := by
    rw [copied_source register stack first second dstFirst dstSecond value present
      frame final hstack hfirst hsecond]
  have hsum : ((ports stack).map (fun j => (b.stacks j).length)).sum =
      stackBits final.stacks := by
    simp only [ports, List.map_map, Function.comp_def, hport]
    rw [← List.ofFn_eq_map, List.sum_ofFn]
    rfl
  have hc := CallWorkspace.reset_time_le value present (ports stack) (ports register) b
  rw [hsum, ports_length, ports_length] at hc
  unfold time
  change t + ((7 * (final.stacks first).length + 5) +
    ((7 * (final.stacks second).length + 5) +
      (CallWorkspace.clearTime value present (ports stack) b + (ports register).length))) ≤ _
  rw [ports_length]
  omega

theorem result_source_stack (register : Fin r → Fin R) (stack : Fin s → Fin S)
    (first second : Fin s) (dstFirst dstSecond : Fin S) (value present : Fin R)
    (frame : State R S) (final : State r s) (j : Fin s) :
    (result register stack first second dstFirst dstSecond value present frame final).stacks
      (stack j) = [] := by
  rw [result, CallWorkspace.reset_stack]
  simp

theorem result_source_register (register : Fin r → Fin R) (stack : Fin s → Fin S)
    (first second : Fin s) (dstFirst dstSecond : Fin S) (value present : Fin R)
    (frame : State R S) (final : State r s) (j : Fin r) :
    (result register stack first second dstFirst dstSecond value present frame final).regs
      (register j) = false := by
  apply CallWorkspace.reset_register
  simp

theorem result_first (register : Fin r → Fin R) (stack : Fin s → Fin S)
    (first second : Fin s) (dstFirst dstSecond : Fin S) (value present : Fin R)
    (frame : State R S) (final : State r s) (hstack : Function.Injective stack)
    (hfirst : ¬ ∃ i, stack i = dstFirst) (hsecond : ¬ ∃ i, stack i = dstSecond)
    (hneq : dstFirst ≠ dstSecond) :
    (result register stack first second dstFirst dstSecond value present frame final).stacks
      dstFirst = final.stacks first ++ frame.stacks dstFirst := by
  rw [result, CallWorkspace.reset_stack, if_neg (by simpa using hfirst)]
  simp only [copied, RecoveryProgramStack.copyState, StackRoutines.copyStacks,
    Function.update_of_ne hneq, Function.update_self]
  rw [embedState_stack register stack frame final hstack first,
    embedState_stack_frame register stack frame final dstFirst hfirst]

theorem result_second (register : Fin r → Fin R) (stack : Fin s → Fin S)
    (first second : Fin s) (dstFirst dstSecond : Fin S) (value present : Fin R)
    (frame : State R S) (final : State r s) (hstack : Function.Injective stack)
    (hfirst : ¬ ∃ i, stack i = dstFirst) (hsecond : ¬ ∃ i, stack i = dstSecond)
    (hneq : dstFirst ≠ dstSecond) :
    (result register stack first second dstFirst dstSecond value present frame final).stacks
      dstSecond = final.stacks second ++ frame.stacks dstSecond := by
  have hs : stack second ≠ dstFirst := fun h => hfirst ⟨second, h⟩
  rw [result, CallWorkspace.reset_stack, if_neg (by simpa using hsecond)]
  simp only [copied, RecoveryProgramStack.copyState, StackRoutines.copyStacks,
    Function.update_self, Function.update_of_ne hs, Function.update_of_ne hneq.symm]
  rw [embedState_stack register stack frame final hstack second,
    embedState_stack_frame register stack frame final dstSecond hsecond]

theorem result_frame_stack (register : Fin r → Fin R) (stack : Fin s → Fin S)
    (first second : Fin s) (dstFirst dstSecond : Fin S) (value present : Fin R)
    (frame : State R S) (final : State r s) (j : Fin S)
    (hj : ¬ ∃ i, stack i = j) (hf : j ≠ dstFirst) (hs : j ≠ dstSecond) :
    (result register stack first second dstFirst dstSecond value present frame final).stacks j =
      frame.stacks j := by
  rw [result, CallWorkspace.reset_stack, if_neg (by simpa using hj)]
  simp only [copied, RecoveryProgramStack.copyState, StackRoutines.copyStacks,
    Function.update_of_ne hf, Function.update_of_ne hs]
  exact embedState_stack_frame register stack frame final j hj

theorem result_frame_register (register : Fin r → Fin R) (stack : Fin s → Fin S)
    (first second : Fin s) (dstFirst dstSecond : Fin S) (value present : Fin R)
    (frame : State R S) (final : State r s) (j : Fin R)
    (hj : ¬ ∃ i, register i = j) (hv : j ≠ value) (hp : j ≠ present) :
    (result register stack first second dstFirst dstSecond value present frame final).regs j =
      frame.regs j := by
  simp only [result, CallWorkspace.resetState, RegisterResetProgram.cleared,
    if_neg (show j ∉ ports register by simpa using hj)]
  rw [CallWorkspace.clearedMany_register _ _ _ _ _ hv hp]
  simp only [copied, RecoveryProgramStack.copyState]
  rw [StackRoutines.readRegs_frame _ value present j none hv hp,
    StackRoutines.readRegs_frame _ value present j none hv hp]
  exact embedState_register_frame register stack frame final j hj

/-- Caller-facing interface: the two result words survive outside the
reusable source workspace, and all source workspace is physically empty. -/
theorem execute_from_state (p : Program r s l)
    (register : Fin r → Fin R) (stack : Fin s → Fin S)
    (first second : Fin s) (dstFirst dstSecond tmp : Fin S)
    (value present : Fin R) (a : State R S)
    (hregister : Function.Injective register) (hstack : Function.Injective stack)
    (hfirst : ¬ ∃ i, stack i = dstFirst) (hsecond : ¬ ∃ i, stack i = dstSecond)
    (htmp : ¬ ∃ i, stack i = tmp)
    (hneq : dstFirst ≠ dstSecond) (htf : tmp ≠ dstFirst) (hts : tmp ≠ dstSecond)
    (hvp : value ≠ present) (hempty : a.stacks tmp = [])
    {input : List Bool} {t : ℕ} {final : State r s}
    (hregs : ∀ i, a.regs (register i) = false)
    (hstacks : ∀ i, a.stacks (stack i) = if i = p.inputStack then input else [])
    (htrace : Trace p t (initial p input) (final.withPC none)) :
    ∃ n b,
      Eval (command p register stack first second dstFirst dstSecond tmp value present) n a b ∧
      n ≤ 17 * t + 16 * input.length + 3 * s + r + 10 ∧
      (∀ i, b.stacks (stack i) = []) ∧
      (∀ i, b.regs (register i) = false) ∧
      b.stacks dstFirst = final.stacks first ++ a.stacks dstFirst ∧
      b.stacks dstSecond = final.stacks second ++ a.stacks dstSecond ∧
      (∀ j, (¬ ∃ i, stack i = j) → j ≠ dstFirst → j ≠ dstSecond →
        b.stacks j = a.stacks j) ∧
      (∀ j, (¬ ∃ i, register i = j) → j ≠ value → j ≠ present → b.regs j = a.regs j) := by
  refine ⟨time register stack first second dstFirst dstSecond value present a final t,
    result register stack first second dstFirst dstSecond value present a final, ?_,
    time_le p register stack first second dstFirst dstSecond value present a
      hstack hfirst hsecond htrace,
    result_source_stack register stack first second dstFirst dstSecond value present a final,
    result_source_register register stack first second dstFirst dstSecond value present a final,
    result_first register stack first second dstFirst dstSecond value present a final
      hstack hfirst hsecond hneq,
    result_second register stack first second dstFirst dstSecond value present a final
      hstack hfirst hsecond hneq,
    result_frame_stack register stack first second dstFirst dstSecond value present a final,
    result_frame_register register stack first second dstFirst dstSecond value present a final⟩
  have h := execute_embedded p register stack first second dstFirst dstSecond tmp value present a
    hregister hstack hfirst hsecond htmp htf hts hvp hempty htrace
  rwa [MeasuredSATCall.embedded_initial_eq p register stack a input
    hregister hstack hregs hstacks] at h

end Sudoku.MeasuredPairCall
