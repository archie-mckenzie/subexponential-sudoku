import Sudoku.OuterPreprocessingPorts
import Sudoku.MeasuredWordCall

/-!
# Capturing an output from a prepared finite core program

The local program starts with the actual projected core stacks, which may
contain several prepared input streams. After its run the caller copies the
whole output to master stack 137 and physically clears all 64 core stacks
and 32 core registers. The temporary copy stack and all other master stacks
are preserved. The allowance for copying and erasing is derived from the
actual source trace's bit-growth bound.
-/

namespace Sudoku.OuterPreparedCoreCall

open OAI.Algorithms.SubexponentialSAT
open BitProgram StructuredCalls
open OuterPreprocessingPorts
open MeasuredSATCall (ports ports_length)

variable {l : ℕ}

abbrev register : Fin 32 → Fin 40 := OuterPreprocessingPorts.registers (by decide)
abbrev stack : Fin 64 → Fin 160 := OuterPreprocessingPorts.stacks (by decide)

abbrev project (a : Data) : State 32 64 := projectState register stack a

theorem register_injective : Function.Injective register :=
  OuterPreprocessingPorts.registers_injective (by decide)

theorem stack_injective : Function.Injective stack :=
  OuterPreprocessingPorts.stacks_injective (by decide)

theorem outside_stack (j : Fin 160) (hj : 64 ≤ j.val) : ¬ ∃ i, stack i = j := by
  rintro ⟨i, hi⟩
  have he := congrArg Fin.val hi
  change i.val = j.val at he
  omega

theorem outside_register (j : Fin 40) (hj : 32 ≤ j.val) : ¬ ∃ i, register i = j := by
  rintro ⟨i, hi⟩
  have he := congrArg Fin.val hi
  change i.val = j.val at he
  omega

def command (p : Program 32 64 l) : Code :=
  MeasuredWordCall.command p register stack Reg.value Reg.present Port.canonical Port.temporary

/-- The reset in the reusable wrapper is precisely the outer core reset. -/
theorem command_eq (p : Program 32 64 l) :
    command p = .seq (.call (ProgramLinking.liftProgram p register stack))
      (.seq (OuterPreprocessingPorts.copy (stack p.outputStack) Port.canonical) resetCore) := rfl

noncomputable def result (p : Program 32 64 l) (a : Data) (final : State 32 64) : Data :=
  MeasuredWordCall.result p register stack Reg.value Reg.present Port.canonical a final

noncomputable def time (p : Program 32 64 l) (a : Data) (final : State 32 64)
    (t : ℕ) : ℕ :=
  MeasuredWordCall.time p register stack Reg.value Reg.present Port.canonical a final t

/-- The call begins at the core already present in the caller, rather than
an abstract replacement by a fresh single-input state. -/
theorem execute_prepared (p : Program 32 64 l) (a : Data)
    (hempty : a.stacks Port.temporary = []) {t : ℕ} {final : State 32 64}
    (htrace : Trace p t ((project a).withPC (some p.entry)) (final.withPC none)) :
    Eval (command p) (time p a final t) a (result p a final) := by
  have hcanonical : ¬ ∃ i, stack i = Port.canonical := outside_stack _ (by decide)
  have htemporary : ¬ ∃ i, stack i = Port.temporary := outside_stack _ (by decide)
  have hsd : stack p.outputStack ≠ Port.canonical := fun h => hcanonical ⟨_, h⟩
  have hst : stack p.outputStack ≠ Port.temporary := fun h => htemporary ⟨_, h⟩
  have htmp : (embedState register stack a final).stacks Port.temporary = [] := by
    rw [embedState_stack_frame register stack a final Port.temporary htemporary]
    exact hempty
  have hc := RecoveryProgramStack.copy_eval (stack p.outputStack) Port.canonical
    Port.temporary Reg.value Reg.present hsd hst (by decide) (by decide)
    (embedState register stack a final) htmp
  rw [embedState_stack register stack a final stack_injective p.outputStack] at hc
  exact (eval_call_from_state p register stack a register_injective stack_injective htrace).seq
    (hc.seq (CallWorkspace.reset_eval Reg.value Reg.present (ports stack) (ports register) _))

/-- One core instruction adds at most one bit. This pays for copying the
complete output and erasing every stack that the actual source run touched. -/
theorem time_le_prepared (p : Program 32 64 l) (a : Data)
    {t : ℕ} {final : State 32 64}
    (htrace : Trace p t ((project a).withPC (some p.entry)) (final.withPC none)) :
    time p a final t ≤ 10 * t + 9 * stackBits (project a).stacks + 229 := by
  let b := MeasuredWordCall.copied p register stack Reg.value Reg.present Port.canonical a final
  have hbits : stackBits final.stacks ≤ stackBits (project a).stacks + t := by
    simpa only [dataBits, StructuredProgram.State.withPC] using trace_dataBits p htrace
  have houtput : (final.stacks p.outputStack).length ≤ stackBits final.stacks := by
    unfold stackBits
    exact Finset.single_le_sum (fun i _ => Nat.zero_le ((final.stacks i).length))
      (Finset.mem_univ p.outputStack)
  have hcanonical : ¬ ∃ i, stack i = Port.canonical := outside_stack _ (by decide)
  have hport (j : Fin 64) : (b.stacks (stack j)).length = (final.stacks j).length := by
    rw [MeasuredWordCall.copied_source_stack p register stack Reg.value Reg.present
      Port.canonical a final stack_injective hcanonical]
  have hsum : ((ports stack).map (fun j => (b.stacks j).length)).sum =
      stackBits final.stacks := by
    simp only [ports, List.map_map, Function.comp_def, hport]
    rw [← List.ofFn_eq_map, List.sum_ofFn]
    rfl
  have hc := CallWorkspace.reset_time_le Reg.value Reg.present (ports stack) (ports register) b
  rw [hsum, ports_length, ports_length] at hc
  change t + ((7 * (final.stacks p.outputStack).length + 5) +
    (CallWorkspace.clearTime Reg.value Reg.present (ports stack) b +
      (ports register).length)) ≤ _
  rw [ports_length]
  omega

theorem result_coreEmpty (p : Program 32 64 l) (a : Data) (final : State 32 64) :
    CoreEmpty (result p a final) := by
  constructor
  · exact MeasuredWordCall.result_source_stack p register stack Reg.value Reg.present
      Port.canonical a final
  · exact MeasuredWordCall.result_source_register p register stack Reg.value Reg.present
      Port.canonical a final

theorem result_word (p : Program 32 64 l) (a : Data) (final : State 32 64)
    (hdestination : a.stacks Port.canonical = []) :
    (result p a final).stacks Port.canonical = final.stacks p.outputStack := by
  simpa only [result, hdestination, List.append_nil] using
    MeasuredWordCall.result_word p register stack Reg.value Reg.present Port.canonical
      a final stack_injective (outside_stack _ (by decide))

theorem result_stack_frame (p : Program 32 64 l) (a : Data) (final : State 32 64)
    (j : Fin 160) (hj : 64 ≤ j.val) (hcanonical : j ≠ Port.canonical) :
    (result p a final).stacks j = a.stacks j :=
  MeasuredWordCall.result_frame_stack p register stack Reg.value Reg.present Port.canonical
    a final j (outside_stack j hj) hcanonical

theorem result_register_frame (p : Program 32 64 l) (a : Data) (final : State 32 64)
    (j : Fin 40) (hj : 32 ≤ j.val) (hv : j ≠ Reg.value) (hp : j ≠ Reg.present) :
    (result p a final).regs j = a.regs j :=
  MeasuredWordCall.result_frame_register p register stack Reg.value Reg.present Port.canonical
    a final j (outside_register j hj) hv hp

theorem result_temporary (p : Program 32 64 l) (a : Data) (final : State 32 64)
    (hempty : a.stacks Port.temporary = []) :
    (result p a final).stacks Port.temporary = [] :=
  (result_stack_frame p a final Port.temporary (by decide) (by decide)).trans hempty

/-- Source-call, whole-word capture and complete core cleanup, all measured.
The supplied trace is a linking premise for the generic wrapper; concrete
stages instantiate it with their own proved finite-program execution. -/
theorem execute (p : Program 32 64 l) (a : Data)
    (hempty : a.stacks Port.temporary = []) (hdestination : a.stacks Port.canonical = [])
    {t : ℕ} {final : State 32 64}
    (htrace : Trace p t ((project a).withPC (some p.entry)) (final.withPC none)) :
    ∃ n b, Eval (command p) n a b ∧
      n ≤ 10 * t + 9 * stackBits (project a).stacks + 229 ∧
      CoreEmpty b ∧ b.stacks Port.canonical = final.stacks p.outputStack ∧
      b.stacks Port.temporary = [] ∧
      (∀ j : Fin 160, 64 ≤ j.val → j ≠ Port.canonical → b.stacks j = a.stacks j) ∧
      (∀ j : Fin 40, 32 ≤ j.val → j ≠ Reg.value → j ≠ Reg.present → b.regs j = a.regs j) :=
  ⟨time p a final t, result p a final, execute_prepared p a hempty htrace,
    time_le_prepared p a htrace, result_coreEmpty p a final,
    result_word p a final hdestination, result_temporary p a final hempty,
    result_stack_frame p a final, result_register_frame p a final⟩

/-- A bounded source execution may be used directly, without choosing an
unmeasured cleanup allowance. -/
theorem execute_runsIn (p : Program 32 64 l) (a : Data)
    (hempty : a.stacks Port.temporary = []) (hdestination : a.stacks Port.canonical = [])
    {T : ℕ} {final : State 32 64}
    (htrace : RunsIn p T ((project a).withPC (some p.entry)) (final.withPC none)) :
    ∃ n b, Eval (command p) n a b ∧
      n ≤ 10 * T + 9 * stackBits (project a).stacks + 229 ∧
      CoreEmpty b ∧ b.stacks Port.canonical = final.stacks p.outputStack ∧
      b.stacks Port.temporary = [] ∧
      (∀ j : Fin 160, 64 ≤ j.val → j ≠ Port.canonical → b.stacks j = a.stacks j) ∧
      (∀ j : Fin 40, 32 ≤ j.val → j ≠ Reg.value → j ≠ Reg.present → b.regs j = a.regs j) := by
  obtain ⟨t, ht, htrace⟩ := htrace
  obtain ⟨n, b, he, hn, hc, ho, htmp, hs, hr⟩ := execute p a hempty hdestination htrace
  exact ⟨n, b, he, hn.trans (by omega), hc, ho, htmp, hs, hr⟩

end Sudoku.OuterPreparedCoreCall
