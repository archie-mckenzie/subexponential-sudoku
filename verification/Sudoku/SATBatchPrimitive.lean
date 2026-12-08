import Sudoku.SATBatchController

/-!
# Primitive-tape execution of the fixed SAT batch controller

The input consists of the framed SAT instance words. `Run` certificates
are used only to prove the execution theorem: they are not inputs to the
machine or part of its finite instruction table.
-/

namespace Sudoku.SATBatchPrimitive

open OAI.Algorithms.SubexponentialSAT
open BitProgram SATBatchController

variable {r s l : ℕ}

/-- One fixed primitive machine for one fixed source SAT instruction table. -/
noncomputable abbrev machine (p : Program r s l) : Computation.PrimitiveMachine :=
  primitive (program p)

noncomputable abbrev overhead (p : Program r s l) : ℕ :=
  primitiveOverhead (program p)

theorem overhead_pos (p : Program r s l) : 0 < overhead p :=
  primitiveOverhead_pos _

/-- The finite controller executes its parser, linked SAT calls, answer
tests, and physical work-space resets before returning the disjunction. -/
theorem outputsInTime (p : Program r s l) (runs : List (Run p)) :
    (machine p).OutputsInTime (wireWords (words runs)) (resultBit runs)
      (overhead p * (budget runs + 9)) := by
  obtain ⟨n, b, ht, hn, ho⟩ := program_trace p runs
  apply primitive_outputs_of_halted (program p) ⟨n, hn, ht⟩ rfl
  change (b.stacks (answer s)).head? = some (resultBit runs)
  rw [ho]
  rfl

/-- The machine and its compilation constant are chosen before the input
list, its length, or any source execution certificate. -/
theorem fixed_machine (p : Program r s l) :
    ∃ M : Computation.PrimitiveMachine, ∃ κ : ℕ, 0 < κ ∧
      ∀ runs : List (Run p),
        M.OutputsInTime (wireWords (words runs)) (resultBit runs)
          (κ * (budget runs + 9)) :=
  ⟨machine p, overhead p, overhead_pos p, outputsInTime p⟩

/-- All calls, including repeated identical words, contribute to this sum. -/
theorem budget_eq (p : Program r s l) (runs : List (Run p)) :
    budget runs =
      3 * (runs.map Run.steps).sum +
      9 * (runs.map (fun run => run.word.length)).sum +
      (3 * s + r + 20) * runs.length := by
  induction runs with
  | nil => simp [budget]
  | cons run runs ih =>
      simp only [budget_cons, List.map_cons, List.sum_cons, List.length_cons]
      rw [ih]
      unfold allowance
      ring

/-- A primitive runtime statement with source instructions, input bits,
and call-count overhead separated explicitly. -/
theorem outputsInTime_expanded (p : Program r s l) (runs : List (Run p)) :
    (machine p).OutputsInTime (wireWords (words runs)) (resultBit runs)
      (overhead p *
        (3 * (runs.map Run.steps).sum +
         9 * (runs.map (fun run => run.word.length)).sum +
         (3 * s + r + 20) * runs.length + 9)) := by
  rw [← budget_eq p runs]
  exact outputsInTime p runs

/-- The exact length of the already framed machine input. -/
theorem wireWords_length (ws : List (List Bool)) :
    (wireWords ws).length = 2 * (ws.map List.length).sum + ws.length :=
  SATBatchController.wireWords_length ws

theorem budget_le (p : Program r s l) (runs : List (Run p)) (T L : ℕ)
    (ht : ∀ run ∈ runs, run.steps ≤ T)
    (hl : ∀ run ∈ runs, run.word.length ≤ L) :
    budget runs ≤ (3 * T + 9 * L + 3 * s + r + 20) * runs.length := by
  revert ht hl
  induction runs with
  | nil => intro _ _; simp
  | cons run runs ih =>
      intro ht hl
      have hr := ht run (List.mem_cons_self ..)
      have hw := hl run (List.mem_cons_self ..)
      have hi := ih (fun x hx => ht x (List.mem_cons_of_mem _ hx))
        (fun x hx => hl x (List.mem_cons_of_mem _ hx))
      simp only [budget_cons, allowance, List.length_cons, Nat.mul_add, Nat.mul_one]
      omega

/-- Uniform source-call bounds yield one bound for the whole actual
primitive execution, with no deduplication assumption. -/
theorem outputsInTime_uniform (p : Program r s l) (runs : List (Run p)) (T L : ℕ)
    (ht : ∀ run ∈ runs, run.steps ≤ T)
    (hl : ∀ run ∈ runs, run.word.length ≤ L) :
    (machine p).OutputsInTime (wireWords (words runs)) (resultBit runs)
      (overhead p * ((3 * T + 9 * L + 3 * s + r + 20) * runs.length + 9)) := by
  apply Computation.PrimitiveMachine.outputsInTime_mono (outputsInTime p runs)
  exact Nat.mul_le_mul_left _ (Nat.add_le_add_right (budget_le p runs T L ht hl) 9)

theorem resultBit_eq_true (p : Program r s l) (runs : List (Run p)) :
    resultBit runs = true ↔ ∃ run ∈ runs, run.bit = true := by
  simp [resultBit]

end Sudoku.SATBatchPrimitive
