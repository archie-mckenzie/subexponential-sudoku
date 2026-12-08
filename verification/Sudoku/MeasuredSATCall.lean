import Sudoku.CallWorkspace

/-!
# An actual SAT subroutine call, answer capture, and measured workspace reset

The only execution premise below is a trace of the called Boolean-stack
program. The wrapper is finite instruction syntax, and all capture and cleanup
instructions are included in its execution bound.
-/

namespace Sudoku.MeasuredSATCall

open OAI.Algorithms.SubexponentialSAT
open BitProgram StructuredCalls

variable {r s l R S : ℕ}

def ports {n N : ℕ} (port : Fin n → Fin N) : List (Fin N) :=
  (List.finRange n).map port

@[simp] theorem ports_length {n N : ℕ} (port : Fin n → Fin N) :
    (ports port).length = n := by simp [ports]

@[simp] theorem mem_ports {n N : ℕ} (port : Fin n → Fin N) (j : Fin N) :
    j ∈ ports port ↔ ∃ i, port i = j := by simp [ports]

def capture (output answerStack : Fin S) (value present : Fin R) : Cmd R S :=
  .base (.seq (.atom (.peek output value present)) (.atom (.push answerStack value)))

def captured (output answerStack : Fin S) (value present : Fin R)
    (a : State R S) : State R S :=
  (StructuredProgram.Atom.push answerStack value).eval
    ((StructuredProgram.Atom.peek output value present).eval a)

theorem capture_eval (output answerStack : Fin S) (value present : Fin R)
    (a : State R S) : Eval (capture output answerStack value present) 2 a
      (captured output answerStack value present a) :=
  .base ((StructuredProgram.Eval.atom _ _).seq (StructuredProgram.Eval.atom _ _))

theorem captured_stack (output answerStack j : Fin S) (value present : Fin R)
    (a : State R S) (hv : value ≠ present) :
    (captured output answerStack value present a).stacks j =
      if j = answerStack then (a.stacks output).head?.getD false :: a.stacks j
      else a.stacks j := by
  simp only [captured, StructuredProgram.Atom.eval, StructuredProgram.Atom.instr,
    execInstr, StructuredProgram.State.ofCfg]
  rw [readRegs_value _ _ _ _ hv]
  by_cases hj : j = answerStack <;> simp [hj]

theorem captured_register (output answerStack : Fin S) (value present j : Fin R)
    (a : State R S) (hv : j ≠ value) (hp : j ≠ present) :
    (captured output answerStack value present a).regs j = a.regs j :=
  StackRoutines.readRegs_frame a.regs value present j _ hv hp

def command (p : Program r s l) (register : Fin r → Fin R) (stack : Fin s → Fin S)
    (value present : Fin R) (answerStack : Fin S) : Cmd R S :=
  .seq (.call (ProgramLinking.liftProgram p register stack))
    (.seq (capture (stack p.outputStack) answerStack value present)
      (CallWorkspace.reset value present (ports stack) (ports register)))

noncomputable def result (p : Program r s l)
    (register : Fin r → Fin R) (stack : Fin s → Fin S)
    (value present : Fin R) (answerStack : Fin S) (frame : State R S)
    (final : State r s) : State R S :=
  CallWorkspace.resetState value present (ports stack) (ports register)
    (captured (stack p.outputStack) answerStack value present
      (embedState register stack frame final))

noncomputable def time (p : Program r s l)
    (register : Fin r → Fin R) (stack : Fin s → Fin S)
    (value present : Fin R) (answerStack : Fin S) (frame : State R S)
    (final : State r s) (t : ℕ) : ℕ :=
  t + (2 + (CallWorkspace.clearTime value present (ports stack)
    (captured (stack p.outputStack) answerStack value present
      (embedState register stack frame final)) + (ports register).length))

theorem execute_embedded (p : Program r s l)
    (register : Fin r → Fin R) (stack : Fin s → Fin S)
    (value present : Fin R) (answerStack : Fin S) (frame : State R S)
    (hregister : Function.Injective register) (hstack : Function.Injective stack)
    {input : List Bool} {t : ℕ} {final : State r s}
    (htrace : Trace p t (initial p input) (final.withPC none)) :
    Eval (command p register stack value present answerStack)
      (time p register stack value present answerStack frame final t)
      (embedState register stack frame (StructuredProgram.ioState p.inputStack input))
      (result p register stack value present answerStack frame final) := by
  exact (eval_call_lifted p register stack frame hregister hstack htrace).seq
    ((capture_eval _ _ _ _ _).seq (CallWorkspace.reset_eval _ _ _ _ _))

theorem time_le (p : Program r s l)
    (register : Fin r → Fin R) (stack : Fin s → Fin S)
    (value present : Fin R) (answerStack : Fin S) (frame : State R S)
    (hstack : Function.Injective stack) (hv : value ≠ present)
    (ha : ¬ ∃ j, stack j = answerStack)
    {input : List Bool} {t : ℕ} {final : State r s}
    (htrace : Trace p t (initial p input) (final.withPC none)) :
    time p register stack value present answerStack frame final t ≤
      3 * t + 2 * input.length + 3 * s + r + 2 := by
  let b := captured (stack p.outputStack) answerStack value present
    (embedState register stack frame final)
  have hbits : stackBits final.stacks ≤ input.length + t := by
    have hb := trace_dataBits p htrace
    rw [initial_dataBits] at hb
    simpa only [dataBits, StructuredProgram.State.withPC] using hb
  have hport (j : Fin s) : (b.stacks (stack j)).length = (final.stacks j).length := by
    have hj : stack j ≠ answerStack := fun h => ha ⟨j, h⟩
    simp only [b, captured_stack _ _ _ _ _ _ hv, if_neg hj,
      embedState_stack register stack frame final hstack j]
  have hsum : ((ports stack).map (fun j => (b.stacks j).length)).sum =
      stackBits final.stacks := by
    simp only [ports, List.map_map, Function.comp_def, hport]
    rw [← List.ofFn_eq_map, List.sum_ofFn]
    rfl
  have hc := CallWorkspace.reset_time_le value present (ports stack) (ports register) b
  rw [hsum, ports_length, ports_length] at hc
  unfold time
  change t + (2 + (CallWorkspace.clearTime value present (ports stack) b +
    (ports register).length)) ≤ _
  rw [ports_length]
  omega

theorem result_source_stack (p : Program r s l)
    (register : Fin r → Fin R) (stack : Fin s → Fin S)
    (value present : Fin R) (answerStack : Fin S) (frame : State R S)
    (final : State r s) (j : Fin s) :
    (result p register stack value present answerStack frame final).stacks (stack j) = [] := by
  rw [result, CallWorkspace.reset_stack]
  simp

theorem result_source_register (p : Program r s l)
    (register : Fin r → Fin R) (stack : Fin s → Fin S)
    (value present : Fin R) (answerStack : Fin S) (frame : State R S)
    (final : State r s) (j : Fin r) :
    (result p register stack value present answerStack frame final).regs (register j) = false := by
  apply CallWorkspace.reset_register
  simp

theorem result_answer (p : Program r s l)
    (register : Fin r → Fin R) (stack : Fin s → Fin S)
    (value present : Fin R) (answerStack : Fin S) (frame : State R S)
    (final : State r s) (hstack : Function.Injective stack) (hv : value ≠ present)
    (ha : ¬ ∃ j, stack j = answerStack) {answer : Bool}
    (hanswer : (final.stacks p.outputStack).head? = some answer) :
    (result p register stack value present answerStack frame final).stacks answerStack =
      answer :: frame.stacks answerStack := by
  rw [result, CallWorkspace.reset_stack, if_neg (by simpa using ha)]
  rw [captured_stack _ _ _ _ _ _ hv, if_pos rfl]
  rw [embedState_stack register stack frame final hstack p.outputStack,
    embedState_stack_frame register stack frame final answerStack ha, hanswer]
  rfl

theorem result_frame_stack (p : Program r s l)
    (register : Fin r → Fin R) (stack : Fin s → Fin S)
    (value present : Fin R) (answerStack : Fin S) (frame : State R S)
    (final : State r s) (hv : value ≠ present) (j : Fin S)
    (hj : ¬ ∃ i, stack i = j) (ha : j ≠ answerStack) :
    (result p register stack value present answerStack frame final).stacks j = frame.stacks j := by
  rw [result, CallWorkspace.reset_stack, if_neg (by simpa using hj)]
  rw [captured_stack _ _ _ _ _ _ hv, if_neg ha]
  exact embedState_stack_frame register stack frame final j hj

theorem result_frame_register (p : Program r s l)
    (register : Fin r → Fin R) (stack : Fin s → Fin S)
    (value present : Fin R) (answerStack : Fin S) (frame : State R S)
    (final : State r s) (j : Fin R)
    (hj : ¬ ∃ i, register i = j) (hv : j ≠ value) (hp : j ≠ present) :
    (result p register stack value present answerStack frame final).regs j = frame.regs j := by
  simp only [result, CallWorkspace.resetState, RegisterResetProgram.cleared,
    if_neg (show j ∉ ports register by simpa using hj)]
  rw [CallWorkspace.clearedMany_register _ _ _ _ _ hv hp,
    captured_register _ _ _ _ _ _ hv hp]
  exact embedState_register_frame register stack frame final j hj

theorem embedded_initial_eq (p : Program r s l)
    (register : Fin r → Fin R) (stack : Fin s → Fin S)
    (a : State R S) (input : List Bool)
    (hregister : Function.Injective register) (hstack : Function.Injective stack)
    (hregs : ∀ i, a.regs (register i) = false)
    (hstacks : ∀ i, a.stacks (stack i) = if i = p.inputStack then input else []) :
    embedState register stack a (StructuredProgram.ioState p.inputStack input) = a := by
  apply congrArg₂ StructuredProgram.State.mk
  · funext j
    by_cases hj : ∃ i, register i = j
    · obtain ⟨i, rfl⟩ := hj
      rw [hregister.extend_apply _ _ _]
      exact (hregs i).symm
    · exact embedState_register_frame register stack a
        (StructuredProgram.ioState p.inputStack input) j hj
  · funext j
    by_cases hj : ∃ i, stack i = j
    · obtain ⟨i, rfl⟩ := hj
      rw [hstack.extend_apply _ _ _]
      exact (hstacks i).symm
    · exact embedState_stack_frame register stack a
        (StructuredProgram.ioState p.inputStack input) j hj

/-- A reusable source-call contract from a caller's actual current state.
The call preserves its unassigned frame, saves the answer, and physically
erases every source register and stack. -/
theorem execute_from_state (p : Program r s l)
    (register : Fin r → Fin R) (stack : Fin s → Fin S)
    (value present : Fin R) (answerStack : Fin S) (a : State R S)
    (hregister : Function.Injective register) (hstack : Function.Injective stack)
    (hv : value ≠ present) (ha : ¬ ∃ j, stack j = answerStack)
    {input : List Bool} {t : ℕ} {final : State r s} {answer : Bool}
    (hregs : ∀ i, a.regs (register i) = false)
    (hstacks : ∀ i, a.stacks (stack i) = if i = p.inputStack then input else [])
    (htrace : Trace p t (initial p input) (final.withPC none))
    (hanswer : (final.stacks p.outputStack).head? = some answer) :
    ∃ n b, Eval (command p register stack value present answerStack) n a b ∧
      n ≤ 3 * t + 2 * input.length + 3 * s + r + 2 ∧
      (∀ i, b.regs (register i) = false) ∧
      (∀ i, b.stacks (stack i) = []) ∧
      b.stacks answerStack = answer :: a.stacks answerStack ∧
      (∀ j, (¬ ∃ i, stack i = j) → j ≠ answerStack → b.stacks j = a.stacks j) ∧
      (∀ j, (¬ ∃ i, register i = j) → j ≠ value → j ≠ present → b.regs j = a.regs j) := by
  refine ⟨time p register stack value present answerStack a final t,
    result p register stack value present answerStack a final, ?_,
    time_le p register stack value present answerStack a hstack hv ha htrace,
    result_source_register p register stack value present answerStack a final,
    result_source_stack p register stack value present answerStack a final,
    result_answer p register stack value present answerStack a final hstack hv ha hanswer,
    result_frame_stack p register stack value present answerStack a final hv,
    result_frame_register p register stack value present answerStack a final⟩
  have h := execute_embedded p register stack value present answerStack a hregister hstack htrace
  rwa [embedded_initial_eq p register stack a input hregister hstack hregs hstacks] at h

end Sudoku.MeasuredSATCall
