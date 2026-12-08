import Sudoku.CallWorkspace
import OAI.Algorithms.SubexponentialSAT.BitProgramCompile
import OAI.Algorithms.SubexponentialSAT.SubexpScanPrimitives

/-!
Measured subroutine calls and workspace reuse for the greedy round. The
caller fixes the finite port maps and cleanup lists when it builds its code.
Every call premise below is an actual instruction trace; these helpers do not
supply an algorithm for an unimplemented round or assume a unit-cost oracle.
-/

namespace Sudoku.GreedyRoundFrame

open OAI.Algorithms.SubexponentialSAT
open BitProgram StructuredCalls
open scoped BigOperators

variable {r s l R S : ℕ}

/-- Extract the local view of the global stacks and registers. This is a
representation function, not an instruction of the executing program. -/
def project (register : Fin r → Fin R) (stack : Fin s → Fin S)
    (a : State R S) : State r s :=
  ⟨fun i => a.regs (register i), fun i => a.stacks (stack i)⟩

theorem embed_project (register : Fin r → Fin R) (stack : Fin s → Fin S)
    (hregister : Function.Injective register) (hstack : Function.Injective stack)
    (a : State R S) : embedState register stack a (project register stack a) = a := by
  apply SubexpScanPrimitives.embedState_eq register stack hregister hstack
  · intro i; rfl
  · intro i; rfl
  · intro i hi; rfl
  · intro i hi; rfl

/-- A fixed subroutine call followed by physical scratch erasure. -/
def invoke (p : Program r s l) (register : Fin r → Fin R) (stack : Fin s → Fin S)
    (value present : Fin R) (scratchStacks : List (Fin S))
    (scratchRegisters : List (Fin R)) : Cmd R S :=
  .seq (.call (ProgramLinking.liftProgram p register stack))
    (CallWorkspace.reset value present scratchStacks scratchRegisters)

noncomputable def result (register : Fin r → Fin R) (stack : Fin s → Fin S)
    (value present : Fin R) (scratchStacks : List (Fin S))
    (scratchRegisters : List (Fin R)) (frame : State R S) (b : State r s) :
    State R S :=
  CallWorkspace.resetState value present scratchStacks scratchRegisters
    (embedState register stack frame b)

/-- The call and every bit erased by cleanup are counted by the same source
instruction semantics used by the eventual compiled program. -/
theorem invoke_eval (p : Program r s l)
    (register : Fin r → Fin R) (stack : Fin s → Fin S)
    (value present : Fin R) (scratchStacks : List (Fin S))
    (scratchRegisters : List (Fin R)) (frame : State R S)
    (hregister : Function.Injective register) (hstack : Function.Injective stack)
    {n : ℕ} {a b : State r s}
    (h : Trace p n (a.withPC (some p.entry)) (b.withPC none)) :
    Eval (invoke p register stack value present scratchStacks scratchRegisters)
      (n + (CallWorkspace.clearTime value present scratchStacks
        (embedState register stack frame b) + scratchRegisters.length))
      (embedState register stack frame a)
      (result register stack value present scratchStacks scratchRegisters frame b) :=
  (eval_call_lifted p register stack frame hregister hstack h).seq
    (CallWorkspace.reset_eval value present scratchStacks scratchRegisters _)

theorem stack_length_le {s : ℕ} (stk : Fin s → List Bool) (i : Fin s) :
    (stk i).length ≤ stackBits stk := by
  unfold stackBits
  exact Finset.single_le_sum (fun j _ => Nat.zero_le ((stk j).length)) (Finset.mem_univ i)

theorem project_bits_le (register : Fin r → Fin R) (stack : Fin s → Fin S)
    (a : State R S) : stackBits (project register stack a).stacks ≤ s * stackBits a.stacks := by
  unfold stackBits
  calc
    (∑ i : Fin s, ((project register stack a).stacks i).length) ≤
        ∑ _i : Fin s, stackBits a.stacks := by
      apply Finset.sum_le_sum
      intro i _
      exact stack_length_le a.stacks (stack i)
    _ = s * stackBits a.stacks := by simp

theorem copy_bits {R S : ℕ} (a : State R S) (src dst : Fin S) (v p : Fin R) :
    stackBits (SubexpScanPrimitives.afterCopy a src dst v p).stacks =
      stackBits a.stacks + (a.stacks src).length := by
  have h := stackBits_update a.stacks dst (a.stacks src ++ a.stacks dst)
  simp only [List.length_append] at h
  change stackBits (Function.update a.stacks dst (a.stacks src ++ a.stacks dst)) = _
  omega

/-- Both overwritten ports and untouched frame ports have a certified live
bit bound. No discarded source workspace is replaced by an empty word for free. -/
theorem embedded_stack_length_le (register : Fin r → Fin R)
    (stack : Fin s → Fin S) (frame : State R S) (b : State r s)
    (hstack : Function.Injective stack) (j : Fin S) :
    ((embedState register stack frame b).stacks j).length ≤
      stackBits frame.stacks + stackBits b.stacks := by
  by_cases hj : ∃ i, stack i = j
  · obtain ⟨i, rfl⟩ := hj
    rw [embedState_stack register stack frame b hstack i]
    have h := stack_length_le b.stacks i
    omega
  · rw [embedState_stack_frame register stack frame b j hj]
    have h := stack_length_le frame.stacks j
    omega

theorem list_lengths_le (ports : List (Fin S)) (stk : Fin S → List Bool) (B : ℕ)
    (h : ∀ j, (stk j).length ≤ B) :
    (ports.map (fun j => (stk j).length)).sum ≤ ports.length * B := by
  induction ports with
  | nil => simp
  | cons j ports ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul,
      Nat.one_mul]
    have hj := h j
    omega

/-- The cleanup port counts are constants of the fixed caller. The bound is
linear in the actual call time and in the caller's initial live bit count. -/
def invokeBudget (sourceSteps liveBits stackCount registerCount : ℕ) : ℕ :=
  sourceSteps + 2 * (stackCount * (liveBits + sourceSteps)) +
    3 * stackCount + registerCount

theorem invoke_eval_bounded (p : Program r s l)
    (register : Fin r → Fin R) (stack : Fin s → Fin S)
    (value present : Fin R) (scratchStacks : List (Fin S))
    (scratchRegisters : List (Fin R)) (frame : State R S)
    (hregister : Function.Injective register) (hstack : Function.Injective stack)
    {n : ℕ} {a b : State r s}
    (h : Trace p n (a.withPC (some p.entry)) (b.withPC none)) :
    ∃ t ≤ invokeBudget n (stackBits frame.stacks + stackBits a.stacks)
        scratchStacks.length scratchRegisters.length,
      Eval (invoke p register stack value present scratchStacks scratchRegisters) t
        (embedState register stack frame a)
        (result register stack value present scratchStacks scratchRegisters frame b) := by
  have hgrowth : stackBits b.stacks ≤ stackBits a.stacks + n :=
    trace_dataBits p h
  have hwords : ∀ j, ((embedState register stack frame b).stacks j).length ≤
      stackBits frame.stacks + stackBits a.stacks + n := by
    intro j
    have hj := embedded_stack_length_le register stack frame b hstack j
    omega
  have hsum := list_lengths_le scratchStacks (embedState register stack frame b).stacks
    (stackBits frame.stacks + stackBits a.stacks + n) hwords
  have hcleanup := CallWorkspace.reset_time_le value present scratchStacks scratchRegisters
    (embedState register stack frame b)
  refine ⟨_, ?_, invoke_eval p register stack value present scratchStacks
    scratchRegisters frame hregister hstack h⟩
  unfold invokeBudget
  omega

/-- Named outputs survive scratch cleanup and retain the callee's actual
result bits. -/
theorem result_output (register : Fin r → Fin R) (stack : Fin s → Fin S)
    (value present : Fin R) (scratchStacks : List (Fin S))
    (scratchRegisters : List (Fin R)) (frame : State R S) (b : State r s)
    (hstack : Function.Injective stack) (out : Fin s)
    (hout : stack out ∉ scratchStacks) :
    (result register stack value present scratchStacks scratchRegisters frame b).stacks
        (stack out) = b.stacks out := by
  unfold result
  rw [CallWorkspace.reset_stack, if_neg hout]
  exact embedState_stack register stack frame b hstack out

theorem result_frame (register : Fin r → Fin R) (stack : Fin s → Fin S)
    (value present : Fin R) (scratchStacks : List (Fin S))
    (scratchRegisters : List (Fin R)) (frame : State R S) (b : State r s)
    (j : Fin S) (hframe : ¬ ∃ i, stack i = j) (hkeep : j ∉ scratchStacks) :
    (result register stack value present scratchStacks scratchRegisters frame b).stacks j =
      frame.stacks j := by
  unfold result
  rw [CallWorkspace.reset_stack, if_neg hkeep]
  exact embedState_stack_frame register stack frame b j hframe

theorem result_cleared (register : Fin r → Fin R) (stack : Fin s → Fin S)
    (value present : Fin R) (scratchStacks : List (Fin S))
    (scratchRegisters : List (Fin R)) (frame : State R S) (b : State r s)
    (j : Fin S) (hj : j ∈ scratchStacks) :
    (result register stack value present scratchStacks scratchRegisters frame b).stacks j =
      [] := by
  unfold result
  rw [CallWorkspace.reset_stack, if_pos hj]

theorem result_register_frame (register : Fin r → Fin R) (stack : Fin s → Fin S)
    (value present : Fin R) (scratchStacks : List (Fin S))
    (scratchRegisters : List (Fin R)) (frame : State R S) (b : State r s)
    (j : Fin R) (hvalue : j ≠ value) (hpresent : j ≠ present)
    (hregister : j ∉ scratchRegisters) (hframe : ¬ ∃ i, register i = j) :
    (result register stack value present scratchStacks scratchRegisters frame b).regs j =
      frame.regs j := by
  simp only [result, CallWorkspace.resetState, RegisterResetProgram.cleared,
    hregister, ↓reduceIte]
  rw [CallWorkspace.clearedMany_register value present scratchStacks _ j hvalue hpresent]
  exact embedState_register_frame register stack frame b j hframe

abbrev program (p : Program r s l) (register : Fin r → Fin R) (stack : Fin s → Fin S)
    (value present : Fin R) (scratchStacks : List (Fin S))
    (scratchRegisters : List (Fin R)) (input output : Fin S) :=
  compiled (invoke p register stack value present scratchStacks scratchRegisters) input output

/-- Compiling the wrapper gives one finite instruction table, with its own
final halt included in the displayed bound. -/
theorem program_runs (p : Program r s l)
    (register : Fin r → Fin R) (stack : Fin s → Fin S)
    (value present : Fin R) (scratchStacks : List (Fin S))
    (scratchRegisters : List (Fin R)) (input output : Fin S) (frame : State R S)
    (hregister : Function.Injective register) (hstack : Function.Injective stack)
    {n : ℕ} {a b : State r s}
    (h : Trace p n (a.withPC (some p.entry)) (b.withPC none)) :
    let p' := program p register stack value present scratchStacks scratchRegisters input output
    RunsIn p' (invokeBudget n (stackBits frame.stacks + stackBits a.stacks)
        scratchStacks.length scratchRegisters.length + 1)
      ((embedState register stack frame a).withPC (some p'.entry))
      ((result register stack value present scratchStacks scratchRegisters frame b).withPC none) := by
  obtain ⟨t, ht, he⟩ := invoke_eval_bounded p register stack value present scratchStacks
    scratchRegisters frame hregister hstack h
  exact ⟨t + 1, Nat.add_le_add_right ht 1, compiled_halt_trace he input output⟩

end Sudoku.GreedyRoundFrame
