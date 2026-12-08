import Sudoku.CanonicalWeightBits
import OAI.Algorithms.SubexponentialSAT.BitProgramCompile

/-!
# Linear-time construction of the largest finite cover-query budget

For the sentinel `B = 2^(2*m+1)`, a first optimum query uses budget `B-1`.
This fixed program consumes a word of length `m` and writes exactly `2*m+1`
one-bits. Its runtime depends on the binary word length, not on `B`.
-/

namespace Sudoku.CoverFiniteBudgetProgram

open OAI.Algorithms.SubexponentialSAT
open BitProgram

def word (m : ℕ) : List Bool := List.replicate (2 * m + 1) true

theorem word_length (m : ℕ) : (word m).length = 2 * m + 1 := by simp [word]

theorem replicate_true_value_succ (k : ℕ) :
    BinaryArithmetic.toNat (List.replicate k true) + 1 = 2 ^ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
      simp only [List.replicate_succ, BinaryArithmetic.toNat_cons,
        BinaryArithmetic.bitVal_true, Nat.pow_succ]
      omega

theorem word_value_succ (m : ℕ) :
    BinaryArithmetic.toNat (word m) + 1 = 2 ^ (2 * m + 1) :=
  replicate_true_value_succ (2 * m + 1)

theorem word_value (m : ℕ) :
    BinaryArithmetic.toNat (word m) = 2 ^ (2 * m + 1) - 1 := by
  have h := word_value_succ m
  omega

abbrev program : Program 2 2 8 where
  inputStack := 0
  outputStack := 1
  entry := 0
  code := ![.set 0 true 1, .push 1 0 2,
    .pop 0 0 1 3, .branch 1 4 7, .set 0 true 5,
    .push 1 0 6, .push 1 0 2, .halt]

def cfg (pc : Fin 8) (v p : Bool) (input output : List Bool) : Cfg 2 2 8 :=
  ⟨some pc, ![v, p], ![input, output]⟩

def done (output : List Bool) : Cfg 2 2 8 :=
  ⟨none, ![false, false], ![[], output]⟩

private theorem step_pop_nil (v p : Bool) (output : List Bool) :
    step program (cfg 2 v p [] output) = some (cfg 3 false false [] output) := by
  simp [step, program, cfg, execInstr, readRegs, funext_iff, Fin.forall_fin_succ]

private theorem step_pop_cons (v p bit : Bool) (rest output : List Bool) :
    step program (cfg 2 v p (bit :: rest) output) =
      some (cfg 3 bit true rest output) := by
  simp [step, program, cfg, execInstr, readRegs, funext_iff, Fin.forall_fin_succ]

private theorem step_branch_true (v : Bool) (rest output : List Bool) :
    step program (cfg 3 v true rest output) = some (cfg 4 v true rest output) := by
  rfl

private theorem step_set_true (v : Bool) (rest output : List Bool) :
    step program (cfg 4 v true rest output) = some (cfg 5 true true rest output) := by
  simp [step, program, cfg, execInstr, funext_iff, Fin.forall_fin_succ]

private theorem step_push_first (rest output : List Bool) :
    step program (cfg 5 true true rest output) =
      some (cfg 6 true true rest (true :: output)) := by
  simp [step, program, cfg, execInstr, funext_iff, Fin.forall_fin_succ]

private theorem step_push_second (rest output : List Bool) :
    step program (cfg 6 true true rest output) =
      some (cfg 2 true true rest (true :: output)) := by
  simp [step, program, cfg, execInstr, funext_iff, Fin.forall_fin_succ]

theorem loop_trace (input output : List Bool) (v p : Bool) :
    Trace program (5 * input.length + 3) (cfg 2 v p input output)
      (done (List.replicate (2 * input.length) true ++ output)) := by
  induction input generalizing output v p with
  | nil =>
      exact .cons (step_pop_nil v p output)
        (.cons rfl (.cons rfl (.refl _)))
  | cons bit rest ih =>
      have ht := ih (true :: true :: output) true true
      have hr := Computation.Trace.cons (step_pop_cons v p bit rest output)
        (.cons (step_branch_true bit rest output)
          (.cons (step_set_true bit rest output)
            (.cons (step_push_first rest output)
              (.cons (step_push_second rest (true :: output)) ht))))
      have hw : List.replicate (2 * rest.length) true ++ (true :: true :: output) =
          List.replicate (2 * (rest.length + 1)) true ++ output := by
        rw [Nat.mul_add, Nat.mul_one, List.replicate_add]
        simp [List.append_assoc]
      rw [hw] at hr
      convert hr using 1 <;> simp only [List.length_cons] <;> omega

theorem entry_trace (input : List Bool) (v p : Bool) :
    Trace program (5 * input.length + 5)
      (cfg 0 v p input []) (done (word input.length)) := by
  have hp : Trace program 2 (cfg 0 v p input [])
      (cfg 2 true p input [true]) := by
    refine .cons (b := cfg 1 true p input []) ?_ (.cons ?_ (.refl _))
    all_goals simp [step, program, cfg, execInstr, funext_iff, Fin.forall_fin_succ]
  have hl := loop_trace input [true] true p
  have hw : List.replicate (2 * input.length) true ++ [true] = word input.length := by
    simp [word, List.replicate_add]
  rw [hw] at hl
  convert hp.trans hl using 1 <;> omega

theorem source_trace (input : List Bool) :
    Trace program (5 * input.length + 5)
      (BitProgram.initial program input) (done (word input.length)) := by
  have heq : BitProgram.initial program input = cfg 0 false false input [] := by
    simp [BitProgram.initial, program, cfg, funext_iff, Fin.forall_fin_succ]
  rw [heq]
  exact entry_trace input false false

/-- Exact binary output and an actual primitive execution, including halt. -/
theorem constructs (m : ℕ) :
    Computation.RunsIn (BitProgram.primitive program).step
      (BitProgram.primitiveOverhead program * (5 * m + 5))
      ((BitProgram.primitive program).init (List.replicate m true))
      (BitProgram.primitiveCfg program (done (word m))) ∧
    BinaryArithmetic.toNat (word m) = 2 ^ (2 * m + 1) - 1 ∧
    (word m).length = 2 * m + 1 := by
  refine ⟨?_, word_value m, word_length m⟩
  simpa only [BitProgram.primitive_initial, List.length_replicate] using
    BitProgram.primitive_trace program (source_trace (List.replicate m true))

end Sudoku.CoverFiniteBudgetProgram
