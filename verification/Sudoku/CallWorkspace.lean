import OAI.Algorithms.SubexponentialSAT.StackRoutines
import OAI.Algorithms.SubexponentialSAT.RegisterResetProgram
import OAI.Algorithms.SubexponentialSAT.BitProgramSpace

/-!
# Measured erasure of a called program's workspace

The commands here are finite Boolean-stack instructions. Their costs are
actual `StructuredCalls.Eval` trace lengths. In particular, reusing a SAT
program does not silently replace dirty work stacks by empty stacks.
-/

namespace Sudoku.CallWorkspace

open OAI.Algorithms.SubexponentialSAT
open BitProgram StructuredCalls

variable {r s : ℕ}

def clearOne (port : Fin s) (value present : Fin r) : Cmd r s :=
  .call (StackRoutines.clearProgram port value present)

def clearedOne (port : Fin s) (value present : Fin r) (a : State r s) : State r s :=
  ⟨readRegs a.regs value present none, StackRoutines.clearStacks port a.stacks⟩

theorem clearOne_eval (port : Fin s) (value present : Fin r) (a : State r s) :
    Eval (clearOne port value present) (2 * (a.stacks port).length + 3)
      a (clearedOne port value present a) := by
  have ht := StackRoutines.clearProgram_trace port value present a.regs a.stacks
  have hh := StackRoutines.halt_after_trace (StackRoutines.clearProgram port value present)
    ht (2 : Fin 3) rfl rfl
  apply Eval.call
  simpa only [StackRoutines.clearResult, StructuredProgram.State.withPC,
    clearedOne, StackRoutines.clearProgram, Nat.add_assoc] using hh

def clearMany (value present : Fin r) : List (Fin s) → Cmd r s
  | [] => .base .skip
  | port :: rest => .seq (clearOne port value present) (clearMany value present rest)

def clearedMany (value present : Fin r) : List (Fin s) → State r s → State r s
  | [], a => a
  | port :: rest, a => clearedMany value present rest (clearedOne port value present a)

def clearTime (value present : Fin r) : List (Fin s) → State r s → ℕ
  | [], _ => 0
  | port :: rest, a => 2 * (a.stacks port).length + 3 +
      clearTime value present rest (clearedOne port value present a)

theorem clearMany_eval (value present : Fin r) (ports : List (Fin s)) (a : State r s) :
    Eval (clearMany value present ports) (clearTime value present ports a)
      a (clearedMany value present ports a) := by
  induction ports generalizing a with
  | nil => exact .base (.skip _)
  | cons port rest ih => exact (clearOne_eval port value present a).seq (ih _)

theorem clearedMany_stack (value present : Fin r) (ports : List (Fin s))
    (a : State r s) (port : Fin s) :
    (clearedMany value present ports a).stacks port =
      if port ∈ ports then [] else a.stacks port := by
  induction ports generalizing a with
  | nil => simp [clearedMany]
  | cons q rest ih =>
    rw [clearedMany, ih]
    by_cases hr : port ∈ rest <;> by_cases hq : port = q <;>
      simp [hr, hq, clearedOne, StackRoutines.clearStacks]

theorem clearedMany_register (value present : Fin r) (ports : List (Fin s))
    (a : State r s) (j : Fin r) (hv : j ≠ value) (hp : j ≠ present) :
    (clearedMany value present ports a).regs j = a.regs j := by
  induction ports generalizing a with
  | nil => rfl
  | cons port rest ih =>
    rw [clearedMany, ih]
    exact StackRoutines.readRegs_frame a.regs value present j none hv hp

theorem clearedOne_length_le (port j : Fin s) (value present : Fin r)
    (a : State r s) :
    ((clearedOne port value present a).stacks j).length ≤ (a.stacks j).length := by
  by_cases h : j = port <;> simp [clearedOne, StackRoutines.clearStacks, h]

/-- Every selected stack is scanned and erased, with all branch and halt
instructions included. Duplicate ports only make the displayed bound looser. -/
theorem clearTime_le (value present : Fin r) (ports : List (Fin s)) (a : State r s) :
    clearTime value present ports a ≤
      2 * (ports.map (fun port => (a.stacks port).length)).sum + 3 * ports.length := by
  induction ports generalizing a with
  | nil => simp [clearTime]
  | cons port rest ih =>
    have hrest := ih (clearedOne port value present a)
    have hlength :
        (rest.map (fun j => ((clearedOne port value present a).stacks j).length)).sum ≤
        (rest.map (fun j => (a.stacks j).length)).sum := by
      apply List.sum_le_sum
      intro n hn
      exact clearedOne_length_le port n value present a
    simp only [clearTime, List.map_cons, List.sum_cons, List.length_cons]
    omega

/-- Clear the named stack workspace, then reset the named Boolean registers. -/
def reset (value present : Fin r) (stackPorts : List (Fin s))
    (registerPorts : List (Fin r)) : Cmd r s :=
  .seq (clearMany value present stackPorts) (RegisterResetProgram.clear registerPorts)

def resetState (value present : Fin r) (stackPorts : List (Fin s))
    (registerPorts : List (Fin r)) (a : State r s) : State r s :=
  RegisterResetProgram.cleared registerPorts (clearedMany value present stackPorts a)

theorem reset_eval (value present : Fin r) (stackPorts : List (Fin s))
    (registerPorts : List (Fin r)) (a : State r s) :
    Eval (reset value present stackPorts registerPorts)
      (clearTime value present stackPorts a + registerPorts.length)
      a (resetState value present stackPorts registerPorts a) :=
  (clearMany_eval value present stackPorts a).seq
    (RegisterResetProgram.clear_eval registerPorts _)

theorem reset_stack (value present : Fin r) (stackPorts : List (Fin s))
    (registerPorts : List (Fin r)) (a : State r s) (j : Fin s) :
    (resetState value present stackPorts registerPorts a).stacks j =
      if j ∈ stackPorts then [] else a.stacks j :=
  clearedMany_stack value present stackPorts a j

theorem reset_register (value present : Fin r) (stackPorts : List (Fin s))
    (registerPorts : List (Fin r)) (a : State r s) (j : Fin r)
    (hj : j ∈ registerPorts) :
    (resetState value present stackPorts registerPorts a).regs j = false := by
  simp [resetState, RegisterResetProgram.cleared, hj]

/-- The measured cleanup allowance is linear in the selected live stack
bits, with a fixed allowance per stack and per register. -/
theorem reset_time_le (value present : Fin r) (stackPorts : List (Fin s))
    (registerPorts : List (Fin r)) (a : State r s) :
    clearTime value present stackPorts a + registerPorts.length ≤
      2 * (stackPorts.map (fun port => (a.stacks port).length)).sum +
        3 * stackPorts.length + registerPorts.length :=
  Nat.add_le_add_right (clearTime_le value present stackPorts a) _

end Sudoku.CallWorkspace
