import Sudoku.GreedyContainers
import OAI.Algorithms.SubexponentialSAT.SqrtLog.HashSelectProgramLoop
import OAI.Algorithms.SubexponentialSAT.Subexp.UnaryCompare

/-!
# A fixed fuel controller for the greedy container recurrence

The runtime fuel word drives a fixed loop. Once the stopping threshold is
reached, later rounds preserve the state, so this loop agrees exactly with the
early-stopping finite recurrence. The controller integration theorem explicitly
requires a proved execution of the round command; it does not assert that the
family scans and state updates are free or already implemented.
-/

namespace Sudoku.GreedyControllerProgram

open OAI.Algorithms.SubexponentialSAT
open BitProgram StructuredCalls

variable {E : Type*} [LinearOrder E]

/-- A stopped round is the identity, allowing the fixed fuel controller to
finish consuming its runtime counter without additional semantic changes. -/
def next (ground : Finset E) (family : Finset (Finset E)) (ell d : ℕ)
    (target : Finset E) (st : GreedyContainers.State E) : GreedyContainers.State E :=
  let a := GreedyContainers.active ground family st
  if h : ell * d < a.card then
    let v := GreedyContainers.query a (GreedyContainers.candidates family ell st)
      (Finset.card_pos.mp (by omega))
    if v ∈ target then GreedyContainers.accept st v else GreedyContainers.reject st v
  else st

theorem run_stopped (ground : Finset E) (family : Finset (Finset E)) (ell d : ℕ)
    (target : Finset E) (fuel : ℕ) (st : GreedyContainers.State E)
    (h : ¬ ell * d < (GreedyContainers.active ground family st).card) :
    (GreedyContainers.run ground family ell d target fuel st).1 = st := by
  cases fuel <;> simp [GreedyContainers.run, h]

theorem next_stopped (ground : Finset E) (family : Finset (Finset E)) (ell d : ℕ)
    (target : Finset E) (st : GreedyContainers.State E)
    (h : ¬ ell * d < (GreedyContainers.active ground family st).card) :
    next ground family ell d target st = st := by
  simp [next, h]

theorem run_succ_state (ground : Finset E) (family : Finset (Finset E)) (ell d : ℕ)
    (target : Finset E) (fuel : ℕ) (st : GreedyContainers.State E) :
    (GreedyContainers.run ground family ell d target (fuel + 1) st).1 =
      (GreedyContainers.run ground family ell d target fuel
        (next ground family ell d target st)).1 := by
  by_cases h : ell * d < (GreedyContainers.active ground family st).card
  · simp [GreedyContainers.run, next, h]
  · rw [next_stopped ground family ell d target st h,
      run_stopped ground family ell d target fuel st h]
    simp [GreedyContainers.run, h]

/-- Exact agreement between the fixed counted loop and the existing greedy
algorithm, including rounds after its semantic stopping condition. -/
theorem iter_eq_run (ground : Finset E) (family : Finset (Finset E)) (ell d : ℕ)
    (target : Finset E) (fuel : ℕ) (st : GreedyContainers.State E) :
    SqrtLog.HashSelectProgram.iter (next ground family ell d target) fuel st =
      (GreedyContainers.run ground family ell d target fuel st).1 := by
  induction fuel generalizing st with
  | zero => rfl
  | succ fuel ih =>
    change SqrtLog.HashSelectProgram.iter (next ground family ell d target) fuel
      (next ground family ell d target st) = _
    rw [ih, run_succ_state]

/-- Conditional integration of an actual round implementation. The only
round premise is the concrete `StructuredCalls.Eval` contract, whose caller
must discharge by composing the measured family and degree programs. -/
theorem controller_trace {r s : ℕ} (p : SqrtLog.HashSelectProgram.LoopPorts r s)
    (body : Cmd r s) (output : Fin s)
    (ground : Finset E) (family : Finset (Finset E)) (ell d : ℕ) (target : Finset E)
    (invariant : GreedyContainers.State E → State r s → Prop) (cost : ℕ)
    (h : SqrtLog.HashSelectProgram.RoundSpec p body (next ground family ell d target) invariant cost)
    (st : GreedyContainers.State E) (fuel : List Bool) (a : State r s)
    (hi : invariant st a) (hf : a.stacks p.counter = fuel) :
    ∃ n ≤ fuel.length * (cost + 2) + 3, ∃ b,
      invariant (GreedyContainers.run ground family ell d target fuel.length st).1 b ∧
      b.stacks p.counter = [] ∧
      Trace (SqrtLog.HashSelectProgram.roundsProgram p body output) n
        (a.withPC (some (SqrtLog.HashSelectProgram.roundsProgram p body output).entry)) (b.withPC none) := by
  obtain ⟨n, hn, b, hb, hf', ht⟩ := SqrtLog.HashSelectProgram.roundsProgram_trace p body output
    (next ground family ell d target) invariant cost h st fuel a hi hf
  rw [iter_eq_run] at hb
  exact ⟨n, by simpa [SqrtLog.HashSelectProgram.roundsBudget, Nat.add_assoc] using hn, b, hb, hf', ht⟩

/-- The same conditional controller theorem on the fixed primitive machine.
Its overhead is a constant once the fixed body and port layout are fixed. -/
theorem controller_primitive {r s : ℕ} (p : SqrtLog.HashSelectProgram.LoopPorts r s)
    (body : Cmd r s) (output : Fin s)
    (ground : Finset E) (family : Finset (Finset E)) (ell d : ℕ) (target : Finset E)
    (invariant : GreedyContainers.State E → State r s → Prop) (cost : ℕ)
    (h : SqrtLog.HashSelectProgram.RoundSpec p body (next ground family ell d target) invariant cost)
    (st : GreedyContainers.State E) (fuel : List Bool) (a : State r s)
    (hi : invariant st a) (hf : a.stacks p.counter = fuel) :
    ∃ b, invariant (GreedyContainers.run ground family ell d target fuel.length st).1 b ∧
      b.stacks p.counter = [] ∧
      Computation.RunsIn (primitive (SqrtLog.HashSelectProgram.roundsProgram p body output)).step
        (primitiveOverhead (SqrtLog.HashSelectProgram.roundsProgram p body output) *
          (fuel.length * (cost + 2) + 3))
        (primitiveCfg (SqrtLog.HashSelectProgram.roundsProgram p body output)
          (a.withPC (some (SqrtLog.HashSelectProgram.roundsProgram p body output).entry)))
        (primitiveCfg (SqrtLog.HashSelectProgram.roundsProgram p body output) (b.withPC none)) := by
  obtain ⟨n, hn, b, hb, hf', ht⟩ :=
    controller_trace p body output ground family ell d target invariant cost h st fuel a hi hf
  exact ⟨b, hb, hf', primitive_execution _ ⟨n, hn, ht⟩⟩

namespace Threshold

/-- Two scratch unary words hold the active count and the stopping threshold.
The actual comparison consumes them and the final Boolean instruction negates
`activeCount ≤ threshold` to obtain the greedy continuation condition. -/
def command : Cmd 4 2 :=
  .seq (.call Subexp.UnaryCompare.program) (.base (.atom (.bnot 3 3)))

abbrev program := compiled command 0 0

def input (regs : Fin 4 → Bool) (active threshold : List Bool) : State 4 2 :=
  ⟨regs, Subexp.UnaryCompare.pairStacks active threshold⟩

theorem command_eval (regs : Fin 4 → Bool) (active threshold : List Bool) :
    ∃ n ≤ 4 * min active.length threshold.length + 7, ∃ b : State 4 2,
      Eval command n (input regs active threshold) b ∧
      b.regs 3 = decide (threshold.length < active.length) := by
  obtain ⟨n, hn, c, ht, hp, hout⟩ := Subexp.UnaryCompare.runs regs active threshold
  let a := input regs active threshold
  let b : State 4 2 := ⟨c.regs, c.stacks⟩
  have hcfg : b.withPC none = c := by
    cases c
    simp_all [b, StructuredProgram.State.withPC]
  have ht' : Trace Subexp.UnaryCompare.program n
      (a.withPC (some Subexp.UnaryCompare.program.entry)) (b.withPC none) := by
    rw [hcfg]
    exact ht
  let e := (StructuredProgram.Atom.bnot (3 : Fin 4) (3 : Fin 4)).eval b
  have he : Eval command (n + 1) a e :=
    .seq (.call _ ht') (.base (.atom _ _))
  refine ⟨n + 1, by omega, e, he, ?_⟩
  simp only [e, b, StructuredProgram.Atom.eval, StructuredProgram.Atom.instr,
    StructuredProgram.State.ofCfg, execInstr, Function.update_same, hout]
  by_cases h : active.length ≤ threshold.length
  · simp [h, Nat.not_lt.mpr h]
  · simp [h, Nat.lt_of_not_ge h]

/-- Complete fixed threshold program, charging the call, Boolean negation,
and final halt. The caller supplies the two actual unary scratch words. -/
theorem threshold_trace (regs : Fin 4 → Bool) (active threshold : List Bool) :
    ∃ n ≤ 4 * min active.length threshold.length + 8, ∃ b : State 4 2,
      Trace program n ((input regs active threshold).withPC (some program.entry))
        (b.withPC none) ∧ b.regs 3 = decide (threshold.length < active.length) := by
  obtain ⟨n, hn, b, he, hout⟩ := command_eval regs active threshold
  exact ⟨n + 1, by omega, b, compiled_halt_trace he 0 0, hout⟩

theorem greedy_threshold_trace (regs : Fin 4 → Bool) (activeCount ell d : ℕ) :
    ∃ n ≤ 4 * activeCount + 8, ∃ b : State 4 2,
      Trace program n
        ((input regs (Subexp.UnaryCompare.encode activeCount)
          (Subexp.UnaryCompare.encode (ell * d))).withPC (some program.entry))
        (b.withPC none) ∧ b.regs 3 = decide (ell * d < activeCount) := by
  obtain ⟨n, hn, b, ht, hout⟩ := threshold_trace regs
    (Subexp.UnaryCompare.encode activeCount) (Subexp.UnaryCompare.encode (ell * d))
  simp only [Subexp.UnaryCompare.encode_length] at hn hout
  exact ⟨n, hn.trans (by omega), b, ht, hout⟩

end Threshold

end Sudoku.GreedyControllerProgram
