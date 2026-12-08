import OAI.Algorithms.SubexponentialSAT.BitProgramCompile

/-!
# A measured bit program for greedy degree counts

The input is an explicitly supplied column of the small-family incidence
matrix. This fixed five-label program consumes it and puts one `true` on
the output stack for each set containing the queried element. Both the
source instruction trace and the primitive-machine execution are proved.
Constructing the column and the surrounding greedy driver are separate.
-/

namespace Sudoku.GreedyDegreeProgram

open OAI.Algorithms.SubexponentialSAT
open BitProgram

def program : Program 2 2 5 where
  inputStack := 0
  outputStack := 1
  entry := 0
  code := ![.pop 0 0 1 1, .branch 1 2 4, .branch 0 3 0,
    .push 1 0 0, .halt]

def cfg (q : Fin 5) (v p : Bool) (xs ys : List Bool) : Cfg 2 2 5 :=
  ⟨some q, ![v, p], ![xs, ys]⟩

theorem pop_step (v p : Bool) (xs ys : List Bool) :
    step program (cfg 0 v p xs ys) =
      some (cfg 1 (xs.head?.getD false) xs.head?.isSome xs.tail ys) := by
  simp only [step, cfg, Option.map_some, program, Matrix.cons_val_zero, execInstr]
  congr 2
  · funext i
    fin_cases i <;> simp [readRegs]
  · funext i
    fin_cases i <;> simp

theorem empty_branch (v : Bool) (xs ys : List Bool) :
    step program (cfg 1 v false xs ys) = some (cfg 4 v false xs ys) := rfl

theorem present_branch (v : Bool) (xs ys : List Bool) :
    step program (cfg 1 v true xs ys) = some (cfg 2 v true xs ys) := rfl

theorem false_branch (xs ys : List Bool) :
    step program (cfg 2 false true xs ys) = some (cfg 0 false true xs ys) := rfl

theorem true_branch (xs ys : List Bool) :
    step program (cfg 2 true true xs ys) = some (cfg 3 true true xs ys) := rfl

theorem push_step (xs ys : List Bool) :
    step program (cfg 3 true true xs ys) = some (cfg 0 true true xs (true :: ys)) := by
  change some (⟨some 0, ![true, true],
    Function.update ![xs, ys] (1 : Fin 2) (true :: ys)⟩ : Cfg 2 2 5) = _
  congr 2
  funext i
  fin_cases i <;> simp

/-- The exact measured source cost includes every pop, branch and push. -/
theorem count_trace (xs ys : List Bool) (v p : Bool) :
    Trace program (3 * xs.length + xs.count true + 2) (cfg 0 v p xs ys)
      (cfg 4 false false [] (List.replicate (xs.count true) true ++ ys)) := by
  induction xs generalizing ys v p with
  | nil =>
    exact .cons (pop_step v p [] ys)
      (.cons (empty_branch false [] ys) (.refl _))
  | cons b xs ih =>
    cases b with
    | false =>
      have h := Computation.Trace.cons (pop_step v p (false :: xs) ys)
        (.cons (present_branch false xs ys)
          (.cons (false_branch xs ys) (ih ys false true)))
      have hc : (false :: xs).count true = xs.count true := by simp
      simp only [List.length_cons, hc]
      convert h using 1 <;> omega
    | true =>
      have h := Computation.Trace.cons (pop_step v p (true :: xs) ys)
        (.cons (present_branch true xs ys)
          (.cons (true_branch xs ys) (.cons (push_step xs ys) (ih (true :: ys) true true))))
      have hout : List.replicate (xs.count true) true ++ true :: ys =
          List.replicate (xs.count true + 1) true ++ ys := by
        rw [List.replicate_add]
        simp [List.append_assoc]
      have hc : (true :: xs).count true = xs.count true + 1 := by simp
      simp only [List.length_cons, hc]
      rw [hout] at h
      convert h using 1 <;> omega

def final (xs : List Bool) : Cfg 2 2 5 :=
  ⟨none, ![false, false], ![[], List.replicate (xs.count true) true]⟩

theorem initial_eq (xs : List Bool) : initial program xs = cfg 0 false false xs [] := by
  unfold initial cfg program
  congr 1
  · funext i; fin_cases i <;> rfl
  · funext i; fin_cases i <;> rfl

theorem halt_trace (xs : List Bool) :
    Trace program (3 * xs.length + xs.count true + 3)
      (initial program xs) (final xs) := by
  rw [initial_eq]
  have h := (count_trace xs [] false false).trans
    (Computation.Trace.cons (show step program
      (cfg 4 false false [] (List.replicate (xs.count true) true ++ [])) =
        some (final xs) by simp [step, cfg, program, execInstr, final]) (.refl _))
  simpa [Nat.add_assoc] using h

/-- The compiled primitive machine reaches the encoded final configuration
in a fixed multiple of the input length. The final source stack contains
exactly the unary degree, whose representation is handled by the compiler. -/
theorem primitive_count (xs : List Bool) :
    Computation.RunsIn (primitive program).step
      (primitiveOverhead program * (4 * xs.length + 3))
      ((primitive program).init xs) (primitiveCfg program (final xs)) := by
  have h := primitive_trace program (halt_trace xs)
  rw [primitive_initial] at h
  apply h.mono
  apply Nat.mul_le_mul_left
  have hcount : xs.count true ≤ xs.length := List.count_le_length
  omega

end Sudoku.GreedyDegreeProgram
