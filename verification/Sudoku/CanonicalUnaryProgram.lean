import OAI.Algorithms.SubexponentialSAT.StackRoutines

/-!
# A fixed bit program comparing unary natural fields

The program has three one-bit registers, three Boolean stacks, and eight
control labels. It consumes unary fields until their first unequal boundary,
then pushes their comparison onto the output stack. The theorem below is an
actual `BitProgram.Trace`, charging every pop, branch, set, push, and halt.
It is not a cost annotation on the mathematical comparison function.

This is one destructive comparison subroutine, not a complete sorting program.
The exact unconsumed field suffixes and input tails are included in its result.
-/

namespace Sudoku.CanonicalUnaryProgram

open OAI.Algorithms.SubexponentialSAT
open BitProgram

def regs (value present answer : Bool) : Fin 3 → Bool := ![value, present, answer]
def stackData (left right output : List Bool) : Fin 3 → List Bool := ![left, right, output]

def data (pc : Option (Fin 8)) (value present answer : Bool)
    (left right output : List Bool) : Cfg 3 3 8 :=
  ⟨pc, regs value present answer, stackData left right output⟩

@[simp] theorem regs_zero (v p a : Bool) : regs v p a 0 = v := rfl
@[simp] theorem regs_one (v p a : Bool) : regs v p a 1 = p := rfl
@[simp] theorem regs_two (v p a : Bool) : regs v p a 2 = a := rfl
@[simp] theorem stackData_zero (x y z : List Bool) : stackData x y z 0 = x := rfl
@[simp] theorem stackData_one (x y z : List Bool) : stackData x y z 1 = y := rfl
@[simp] theorem stackData_two (x y z : List Bool) : stackData x y z 2 = z := rfl

@[simp] theorem update_regs_zero (v p a x : Bool) :
    Function.update (regs v p a) 0 x = regs x p a := by
  funext i
  fin_cases i <;> simp [regs, Function.update]

@[simp] theorem update_regs_one (v p a x : Bool) :
    Function.update (regs v p a) 1 x = regs v x a := by
  funext i
  fin_cases i <;> simp [regs, Function.update]

@[simp] theorem update_regs_two (v p a x : Bool) :
    Function.update (regs v p a) 2 x = regs v p x := by
  funext i
  fin_cases i <;> simp [regs, Function.update]

@[simp] theorem update_stacks_zero (x y z w : List Bool) :
    Function.update (stackData x y z) 0 w = stackData w y z := by
  funext i
  fin_cases i <;> simp [stackData, Function.update]

@[simp] theorem update_stacks_one (x y z w : List Bool) :
    Function.update (stackData x y z) 1 w = stackData x w z := by
  funext i
  fin_cases i <;> simp [stackData, Function.update]

@[simp] theorem update_stacks_two (x y z w : List Bool) :
    Function.update (stackData x y z) 2 w = stackData x y w := by
  funext i
  fin_cases i <;> simp [stackData, Function.update]

def program : Program 3 3 8 where
  inputStack := 0
  outputStack := 2
  entry := 0
  code := fun label => match label.val with
    | 0 => .pop 0 0 1 1
    | 1 => .branch 0 2 4
    | 2 => .pop 1 0 1 3
    | 3 => .branch 0 0 5
    | 4 => .set 2 true 6
    | 5 => .set 2 false 6
    | 6 => .push 2 2 7
    | _ => .halt

theorem pop_left (v p a x : Bool) (xs ys zs : List Bool) :
    step program (data (some 0) v p a (x :: xs) ys zs) =
      some (data (some 1) x true a xs ys zs) := by
  simp [step, program, execInstr, data, readRegs]

theorem branch_left (v p a : Bool) (xs ys zs : List Bool) :
    step program (data (some 1) v p a xs ys zs) =
      some (data (some (if v then 2 else 4)) v p a xs ys zs) := by
  cases v <;> simp [step, program, execInstr, data]

theorem pop_right (v p a y : Bool) (xs ys zs : List Bool) :
    step program (data (some 2) v p a xs (y :: ys) zs) =
      some (data (some 3) y true a xs ys zs) := by
  simp [step, program, execInstr, data, readRegs]

theorem branch_right (v p a : Bool) (xs ys zs : List Bool) :
    step program (data (some 3) v p a xs ys zs) =
      some (data (some (if v then 0 else 5)) v p a xs ys zs) := by
  cases v <;> simp [step, program, execInstr, data]

theorem set_true (v p a : Bool) (xs ys zs : List Bool) :
    step program (data (some 4) v p a xs ys zs) =
      some (data (some 6) v p true xs ys zs) := by
  simp [step, program, execInstr, data]

theorem set_false (v p a : Bool) (xs ys zs : List Bool) :
    step program (data (some 5) v p a xs ys zs) =
      some (data (some 6) v p false xs ys zs) := by
  simp [step, program, execInstr, data]

theorem push_answer (v p a : Bool) (xs ys zs : List Bool) :
    step program (data (some 6) v p a xs ys zs) =
      some (data (some 7) v p a xs ys (a :: zs)) := by
  simp [step, program, execInstr, data]

theorem halt (v p a : Bool) (xs ys zs : List Bool) :
    step program (data (some 7) v p a xs ys zs) =
      some (data none v p a xs ys zs) := by
  simp [step, program, execInstr, data]

theorem left_zero_trace (v p a : Bool) (xs ys zs : List Bool) :
    Trace program 5 (data (some 0) v p a (false :: xs) ys zs)
      (data none false true true xs ys (true :: zs)) := by
  exact .cons (pop_left v p a false xs ys zs)
    (.cons (branch_left false true a xs ys zs)
      (.cons (set_true false true a xs ys zs)
        (.cons (push_answer false true true xs ys zs)
          (.cons (halt false true true xs ys (true :: zs)) (.refl _)))))

theorem right_zero_trace (v p a : Bool) (xs ys zs : List Bool) :
    Trace program 7 (data (some 0) v p a (true :: xs) (false :: ys) zs)
      (data none false true false xs ys (false :: zs)) := by
  exact .cons (pop_left v p a true xs (false :: ys) zs)
    (.cons (branch_left true true a xs (false :: ys) zs)
      (.cons (pop_right true true a false xs ys zs)
        (.cons (branch_right false true a xs ys zs)
          (.cons (set_false false true a xs ys zs)
            (.cons (push_answer false true false xs ys zs)
              (.cons (halt false true false xs ys (false :: zs)) (.refl _)))))))

theorem successor_trace (v p a : Bool) (xs ys zs : List Bool) :
    Trace program 4 (data (some 0) v p a (true :: xs) (true :: ys) zs)
      (data (some 0) true true a xs ys zs) := by
  exact .cons (pop_left v p a true xs (true :: ys) zs)
    (.cons (branch_left true true a xs (true :: ys) zs)
      (.cons (pop_right true true a true xs ys zs)
        (.cons (branch_right true true a xs ys zs) (.refl _))))

def input (a b : ℕ) (v p answer : Bool) (leftTail rightTail output : List Bool) : Cfg 3 3 8 :=
  data (some 0) v p answer (Encoding.encodeNat a ++ leftTail)
    (Encoding.encodeNat b ++ rightTail) output

def result (a b : ℕ) (leftTail rightTail output : List Bool) : Cfg 3 3 8 :=
  if a ≤ b then
    data none false true true leftTail (Encoding.encodeNat (b - a) ++ rightTail) (true :: output)
  else
    data none false true false (Encoding.encodeNat (a - b - 1) ++ leftTail) rightTail (false :: output)

def steps : ℕ → ℕ → ℕ
  | 0, _ => 5
  | _ + 1, 0 => 7
  | a + 1, b + 1 => steps a b + 4

@[simp] theorem encodeNat_zero : Encoding.encodeNat 0 = [false] := rfl

@[simp] theorem encodeNat_succ (n : ℕ) :
    Encoding.encodeNat (n + 1) = true :: Encoding.encodeNat n := rfl

@[simp] theorem result_succ_succ (a b : ℕ) (leftTail rightTail output : List Bool) :
    result (a + 1) (b + 1) leftTail rightTail output = result a b leftTail rightTail output := by
  simp [result]

/-- Exact execution of the same fixed program for all field lengths. The
input suffixes are retained in the explicitly described result stacks. -/
theorem compare_trace (a b : ℕ) (v p answer : Bool)
    (leftTail rightTail output : List Bool) :
    Trace program (steps a b) (input a b v p answer leftTail rightTail output)
      (result a b leftTail rightTail output) := by
  induction a generalizing b v p with
  | zero =>
    simpa [steps, input, result, Encoding.encodeNat] using
      left_zero_trace v p answer leftTail (Encoding.encodeNat b ++ rightTail) output
  | succ a ih =>
    cases b with
    | zero =>
      simpa [steps, input, result] using
        right_zero_trace v p answer (Encoding.encodeNat a ++ leftTail) rightTail output
    | succ b =>
      have hfirst := successor_trace v p answer
        (Encoding.encodeNat a ++ leftTail) (Encoding.encodeNat b ++ rightTail) output
      have hlast := ih b true true
      have h := hfirst.trans hlast
      simpa [steps, input, Nat.add_comm] using h

/-- The charged trace has at most four instructions per matched unary pair
and seven final instructions, including the halt. -/
theorem steps_le (a b : ℕ) : steps a b ≤ 4 * min a b + 7 := by
  induction a generalizing b with
  | zero => simp [steps]
  | succ a ih =>
    cases b with
    | zero => simp [steps]
    | succ b =>
      simp only [steps, Nat.succ_min_succ]
      have := ih b
      omega

theorem result_output (a b : ℕ) (leftTail rightTail output : List Bool) :
    (result a b leftTail rightTail output).stacks 2 = decide (a ≤ b) :: output := by
  by_cases h : a ≤ b <;> simp [result, h, data, stackData]

theorem result_halts (a b : ℕ) (leftTail rightTail output : List Bool) :
    step program (result a b leftTail rightTail output) = none := by
  by_cases h : a ≤ b <;> simp [result, h, data, step]

/-- A uniform real bit-program execution certificate, with no assumed
comparison routine and no user-supplied running-time premise. -/
theorem compare_runsIn (a b : ℕ) (v p answer : Bool)
    (leftTail rightTail output : List Bool) :
    RunsIn program (4 * min a b + 7) (input a b v p answer leftTail rightTail output)
      (result a b leftTail rightTail output) :=
  ⟨steps a b, steps_le a b, compare_trace a b v p answer leftTail rightTail output⟩

end Sudoku.CanonicalUnaryProgram
