import OAI.Algorithms.SubexponentialSAT.BinaryArithmetic

/-!
# A fixed finite Boolean-stack equality machine

The machine consumes the two supplied words, compares their Boolean heads
(including missing-head markers), and emits one equality bit. Its register
type is finite. The measured bound below counts actual one-constructor TM2
micro-transitions, not a charge attached to list equality. Compilation from
these stack microsteps to a primitive tape machine remains a separate layer.
-/

namespace Sudoku.BitEqualityMachine

open OAI.Algorithms.SubexponentialSAT
open Computation

def equalBits : List Bool → List Bool → Bool
  | [], [] => true
  | a :: xs, b :: ys => decide (a = b) && equalBits xs ys
  | _, _ => false

theorem equalBits_eq_decide (xs ys : List Bool) :
    equalBits xs ys = decide (xs = ys) := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp [equalBits]
  | cons a xs ih => cases ys <;> simp [equalBits, ih]

structure Cfg where
  control : Option Bool
  left : List Bool
  right : List Bool
  output : List Bool

def start (acc : Bool) (xs ys out : List Bool) : Cfg := ⟨some acc, xs, ys, out⟩
def done (out : List Bool) : Cfg := ⟨none, [], [], out⟩

def step : Cfg → Option Cfg
  | ⟨none, _, _, _⟩ => none
  | ⟨some acc, [], [], out⟩ => some (done (acc :: out))
  | ⟨some _acc, [], _b :: ys, out⟩ => some (start false [] ys out)
  | ⟨some _acc, _a :: xs, [], out⟩ => some (start false xs [] out)
  | ⟨some acc, a :: xs, b :: ys, out⟩ =>
      some (start (acc && decide (a = b)) xs ys out)

theorem left_nil_trace (acc : Bool) (ys out : List Bool) :
    Trace step (ys.length + 1) (start acc [] ys out)
      (done ((acc && equalBits [] ys) :: out)) := by
  induction ys generalizing acc with
  | nil =>
    simpa [equalBits] using Trace.cons
      (show step (start acc [] [] out) = some (done (acc :: out)) from rfl)
      (Trace.refl _)
  | cons b ys ih =>
    have h := Trace.cons
      (show step (start acc [] (b :: ys) out) = some (start false [] ys out) from rfl)
      (ih false)
    simpa [equalBits, Nat.add_assoc] using h

/-- Exact trace length, with both inputs consumed and a single answer bit
prepended to the existing output stack. -/
theorem equality_trace (acc : Bool) (xs ys out : List Bool) :
    Trace step (max xs.length ys.length + 1) (start acc xs ys out)
      (done ((acc && equalBits xs ys) :: out)) := by
  induction xs generalizing acc ys with
  | nil => simpa using left_nil_trace acc ys out
  | cons a xs ih =>
    cases ys with
    | nil =>
      have h := Trace.cons
        (show step (start acc (a :: xs) [] out) = some (start false xs [] out) from rfl)
        (ih false [])
      simpa [equalBits, Nat.add_assoc] using h
    | cons b ys =>
      have h := Trace.cons
        (show step (start acc (a :: xs) (b :: ys) out) =
          some (start (acc && decide (a = b)) xs ys out) from rfl)
        (ih (acc && decide (a = b)) ys)
      simpa [equalBits, Bool.and_assoc, Nat.add_assoc, max_add_add_right] using h

abbrev Registers := Bool × Option Bool × Option Bool
def cleanRegisters (acc : Bool) : Registers := (acc, none, none)

def program : Turing.TM2.Stmt (fun _ : Fin 3 => Bool) Unit Registers :=
  .pop 0 (fun r a => (r.1, a, r.2.2))
    (.pop 1 (fun r b => (r.1, r.2.1, b))
      (.branch (fun r => r.2.1.isNone && r.2.2.isNone)
        (.push 2 (fun r => r.1) (.load (fun _ => cleanRegisters false) .halt))
        (.load (fun r => cleanRegisters (r.1 && decide (r.2.1 = r.2.2)))
          (.goto (fun _ => ())))))

def machine : Turing.FinTM2 where
  K := Fin 3
  k₀ := 0
  k₁ := 2
  Γ := fun _ => Bool
  Λ := Unit
  main := ()
  σ := Registers
  initialState := cleanRegisters true
  m := fun _ => program

def stackState (xs ys out : List Bool) (k : Fin 3) : List Bool :=
  if k = 0 then xs else if k = 1 then ys else out

@[simp] private theorem stacks_zero (xs ys out : List Bool) :
    stackState xs ys out 0 = xs := by simp [stackState]
@[simp] private theorem stacks_one (xs ys out : List Bool) :
    stackState xs ys out 1 = ys := by simp [stackState]
@[simp] private theorem stacks_two (xs ys out : List Bool) :
    stackState xs ys out 2 = out := by simp [stackState]

def embed (c : Cfg) : machine.Cfg :=
  ⟨c.control.map (fun _ => ()), cleanRegisters (c.control.getD false),
    stackState c.left c.right c.output⟩

@[simp] private theorem stacks_update_left (xs ys out next : List Bool) :
    Function.update (stackState xs ys out) 0 next = stackState next ys out := by
  funext k
  fin_cases k <;> simp [stackState]
@[simp] private theorem stacks_update_right (xs ys out next : List Bool) :
    Function.update (stackState xs ys out) 1 next = stackState xs next out := by
  funext k
  fin_cases k <;> simp [stackState]
@[simp] private theorem stacks_update_output (xs ys out next : List Bool) :
    Function.update (stackState xs ys out) 2 next = stackState xs ys next := by
  funext k
  fin_cases k <;> simp [stackState]

/-- One finite TM2 block implements exactly one Boolean-head iteration. -/
theorem machine_step (c : Cfg) :
    machine.step (embed c) = (step c).map embed := by
  rcases c with ⟨state, xs, ys, out⟩
  cases state with
  | none => rfl
  | some acc =>
    cases xs with
    | nil =>
      cases ys <;> cases acc <;>
        simp [machine, embed, program, Turing.TM2.step, Turing.TM2.stepAux,
          cleanRegisters, step, start, done, Option.map_some] <;>
        congr 3 <;> funext k <;> fin_cases k <;> rfl
    | cons a xs =>
      cases ys with
      | nil =>
        cases acc <;>
          simp [machine, embed, program, Turing.TM2.step, Turing.TM2.stepAux,
            cleanRegisters, step, start, done, Option.map_some] <;>
          congr 3 <;> funext k <;> fin_cases k <;> rfl
      | cons b ys =>
        cases a <;> cases b <;> cases acc <;>
          simp [machine, embed, program, Turing.TM2.step, Turing.TM2.stepAux,
            cleanRegisters, step, start, done, Option.map_some] <;>
          congr 3 <;> funext k <;> fin_cases k <;> rfl

theorem machine_trace {n : ℕ} {a b : Cfg} (h : Trace step n a b) :
    Trace machine.step n (embed a) (embed b) := by
  induction h with
  | refl a => exact Trace.refl _
  | cons hs ht ih =>
    apply Trace.cons _ ih
    rw [machine_step, hs]
    rfl

/-- The actual finite stack machine emits the correct equality bit. -/
theorem equality_correct (xs ys : List Bool) :
    Trace machine.step (max xs.length ys.length + 1)
      (embed (start true xs ys [])) (embed (done [decide (xs = ys)])) := by
  simpa [equalBits_eq_decide] using machine_trace (equality_trace true xs ys [])

theorem blockOverhead_eq : FixedParameters.blockOverhead machine = 8 := by decide

/-- A linear bound on actual one-constructor stack micro-transitions.
No natural-number arithmetic or entire-word equality is executed by a step:
the sole equality test in the program is on the finite `Option Bool` register. -/
theorem equality_micro_correct (xs ys : List Bool) :
    RunsIn (FixedParameters.microStep machine) (8 * (max xs.length ys.length + 1))
      (FixedParameters.embed machine (embed (start true xs ys [])))
      (FixedParameters.embed machine (embed (done [decide (xs = ys)]))) := by
  have hrun : RunsIn machine.step (max xs.length ys.length + 1)
      (embed (start true xs ys [])) (embed (done [decide (xs = ys)])) :=
    ⟨_, le_rfl, equality_correct xs ys⟩
  simpa only [blockOverhead_eq] using FixedParameters.micro_execution machine hrun

end Sudoku.BitEqualityMachine
