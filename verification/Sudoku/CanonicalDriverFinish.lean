import Sudoku.CanonicalDriverSetup

/-!
# Paid cleanup and final reversal for canonical CNF production

The output accumulator contains reversed header and clause records. This fixed
routine writes the final list delimiter, reverses the entire bit stream, clears
the three retained work words, and resets every Boolean register. Its endpoint
is the strong single-output-stack convention used by the SAT machine linker.
-/

namespace Sudoku.CanonicalDriverFinish

open OAI.Algorithms.SubexponentialSAT
open BitProgram StructuredCalls
open CanonicalDriverSetup (Data Code unary readyStacks push pushed push_eval)

def clear (src : Fin 40) : Code := .call (StackRoutines.clearProgram src 0 1)
def cleared (src : Fin 40) (d : Data) : Data :=
  ⟨readRegs d.regs 0 1 none, Function.update d.stacks src []⟩

theorem clear_eval (src : Fin 40) (d : Data) :
    Eval (clear src) (2 * (d.stacks src).length + 3) d (cleared src d) := by
  exact .call _ (ListRegisterProgram.clear_run src 0 1 d.regs d.stacks)

def resetList : List (Fin 15) → Code
  | [] => .base .skip
  | i :: is => .seq (.base (.atom (.set i false))) (resetList is)

def resetState (is : List (Fin 15)) (d : Data) : Data :=
  ⟨fun i => if i ∈ is then false else d.regs i, d.stacks⟩

theorem resetList_eval (is : List (Fin 15)) (d : Data) :
    Eval (resetList is) is.length d (resetState is d) := by
  induction is generalizing d with
  | nil => simpa [resetList, resetState] using
      (Eval.base (StructuredProgram.Eval.skip d))
  | cons i is ih =>
    let e : Data := ⟨Function.update d.regs i false, d.stacks⟩
    have hset : Eval (.base (.atom (.set i false))) 1 d e := .base (.atom _ _)
    have h := hset.seq (ih e)
    have he : resetState is e = resetState (i :: is) d := by
      apply congrArg₂ StructuredProgram.State.mk
      · funext j
        by_cases hji : j = i <;> by_cases hj : j ∈ is <;>
          simp [resetState, e, hji, hj]
      · rfl
    simpa only [resetList, List.length_cons, Nat.add_comm, he] using h

def resetRegisters : Code := resetList (List.finRange 15)

theorem resetRegisters_eval (d : Data) :
    Eval resetRegisters 15 d ⟨fun _ => false, d.stacks⟩ := by
  simpa [resetRegisters, resetState] using resetList_eval (List.finRange 15) d

def command : Code := .seq (clear 0) (.seq (clear 15) (.seq (clear 16)
  (.seq (push 1 false) (.seq (RecoveryProgramStack.transfer 1 0 0 1) resetRegisters))))

def source (r : Fin 15 → Bool) (n : ℕ) (body accumulator : List Bool) : Data :=
  ⟨r, Function.update (readyStacks n body) 1 accumulator⟩

def instructionCost (n : ℕ) (body accumulator : List Bool) : ℕ :=
  6 * n + 2 * body.length + 3 * accumulator.length + 34

/-- All input words and all cleanup steps are present in the actual trace.
The result is clean even when the incoming registers are arbitrary. -/
theorem command_eval (r : Fin 15 → Bool) (n : ℕ) (body accumulator : List Bool) :
    Eval command (instructionCost n body accumulator) (source r n body accumulator)
      (StructuredProgram.ioState 0 (false :: accumulator).reverse) := by
  let a := source r n body accumulator
  let b := cleared 0 a
  let c := cleared 15 b
  let d := cleared 16 c
  let e := pushed 1 false d
  let f := RecoveryProgramStack.transferState 1 0 0 1 e
  have h := (clear_eval 0 a).seq ((clear_eval 15 b).seq
    ((clear_eval 16 c).seq ((push_eval 1 false d).seq
      ((RecoveryProgramStack.transfer_eval 1 0 0 1 (by decide) (by decide) e).seq
        (resetRegisters_eval f)))))
  have hf : f.stacks = fun i : Fin 40 =>
      if i = 0 then (false :: accumulator).reverse else [] := by
    funext i
    by_cases h0 : i = 0
    · subst i
      simp [f, e, d, c, b, a, cleared, source, pushed, readyStacks,
        RecoveryProgramStack.transferState, StackRoutines.transferStacks]
    by_cases h1 : i = 1
    · subst i
      simp [f, e, d, c, b, a, cleared, source, pushed, readyStacks,
        RecoveryProgramStack.transferState, StackRoutines.transferStacks]
    by_cases h15 : i = 15
    · subst i
      simp [f, e, d, c, b, a, cleared, source, pushed, readyStacks,
        RecoveryProgramStack.transferState, StackRoutines.transferStacks]
    by_cases h16 : i = 16
    · subst i
      simp [f, e, d, c, b, a, cleared, source, pushed, readyStacks,
        RecoveryProgramStack.transferState, StackRoutines.transferStacks]
    · simp [f, e, d, c, b, a, cleared, source, pushed, readyStacks,
        RecoveryProgramStack.transferState, StackRoutines.transferStacks,
        h0, h1, h15, h16]
  have hcost : (2 * (a.stacks 0).length + 3) + ((2 * (b.stacks 15).length + 3) +
      ((2 * (c.stacks 16).length + 3) + (2 + ((3 * (e.stacks 1).length + 3) + 15)))) =
      instructionCost n body accumulator := by
    simp [e, d, c, b, a, cleared, source, pushed, readyStacks, unary, instructionCost]
    omega
  rw [hcost] at h
  simpa only [command, hf, StructuredProgram.ioState] using h

end Sudoku.CanonicalDriverFinish
