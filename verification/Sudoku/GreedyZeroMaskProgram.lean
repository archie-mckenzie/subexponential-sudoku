import OAI.Algorithms.SubexponentialSAT.StructuredCalls

/-!
# A fixed program producing an empty mask of a runtime width

Each consumed input bit causes one false bit to be pushed. The input bits may
be an available-set mask or an intermediate unary word; only their number is
used. A caller preserves a master input by paying for an actual copy.
-/

namespace Sudoku.GreedyZeroMaskProgram

open OAI.Algorithms.SubexponentialSAT
open BitProgram StructuredCalls

def program : Program 2 2 5 where
  inputStack := 0
  outputStack := 1
  entry := 0
  code := ![.pop 0 0 1 1, .branch 1 2 4, .set 0 false 3, .push 1 0 0, .halt]

def cfg (q : Fin 5) (v p : Bool) (input output : List Bool) : Cfg 2 2 5 :=
  ⟨some q, ![v, p], ![input, output]⟩

def final (output : List Bool) : Cfg 2 2 5 := ⟨none, ![false, false], ![[], output]⟩

theorem pop_step (v p : Bool) (input output : List Bool) :
    step program (cfg 0 v p input output) =
      some (cfg 1 (input.head?.getD false) input.head?.isSome input.tail output) := by
  simp only [step, cfg, Option.map_some, program, Matrix.cons_val_zero, execInstr]
  congr 2
  · funext i
    fin_cases i <;> simp [readRegs]
  · funext i
    fin_cases i <;> simp

theorem set_step (v p : Bool) (input output : List Bool) :
    step program (cfg 2 v p input output) = some (cfg 3 false p input output) := by
  change some (⟨some 3, Function.update ![v, p] (0 : Fin 2) false,
    ![input, output]⟩ : Cfg 2 2 5) = _
  congr 2
  funext i
  fin_cases i <;> simp

theorem push_step (input output : List Bool) :
    step program (cfg 3 false true input output) =
      some (cfg 0 false true input (false :: output)) := by
  change some (⟨some 0, ![false, true],
    Function.update ![input, output] (1 : Fin 2) (false :: output)⟩ : Cfg 2 2 5) = _
  congr 2
  funext i
  fin_cases i <;> simp

theorem one_bit (v p b : Bool) (input output : List Bool) :
    Trace program 4 (cfg 0 v p (b :: input) output)
      (cfg 0 false true input (false :: output)) := by
  exact .cons (pop_step v p (b :: input) output)
    (.cons rfl (.cons (set_step b true input output)
      (.cons (push_step input output) (.refl _))))

theorem empty (v p : Bool) (output : List Bool) :
    Trace program 3 (cfg 0 v p [] output) (final output) := by
  exact .cons (pop_step v p [] output) (.cons rfl (.cons rfl (.refl _)))

/-- The exact cost includes every input read, guard, constant assignment,
output push and final halt. -/
theorem zero_trace (input output : List Bool) (v p : Bool) :
    Trace program (4 * input.length + 3) (cfg 0 v p input output)
      (final (List.replicate input.length false ++ output)) := by
  induction input generalizing output v p with
  | nil => simpa using empty v p output
  | cons b input ih =>
    have h := (one_bit v p b input output).trans (ih (false :: output) false true)
    simpa [List.length_cons, Nat.mul_add, Nat.add_assoc, Nat.add_comm,
      Nat.add_left_comm, List.replicate_succ', List.append_assoc] using h

def data (v p : Bool) (input output : List Bool) : State 2 2 :=
  ⟨![v, p], ![input, output]⟩

theorem zero_eval (input output : List Bool) (v p : Bool) :
    Eval (.call program) (4 * input.length + 3) (data v p input output)
      (data false false [] (List.replicate input.length false ++ output)) :=
  .call _ (zero_trace input output v p)

end Sudoku.GreedyZeroMaskProgram
