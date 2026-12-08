import Sudoku.CanonicalWeightBits
import OAI.Algorithms.SubexponentialSAT.BitProgramCompile

/-!
# Linear-time construction of the cover-DP infinity sentinel

The fixed program consumes a unary length witness of length `m` and creates
the little-endian word for `2^(2*m+1)`. There are no unary weight values in
the input or output. Every bit read and written is counted in the trace.
-/

namespace Sudoku.CoverSentinelProgram

open OAI.Algorithms.SubexponentialSAT
open BitProgram

def word (m : ℕ) : List Bool := List.replicate (2 * m + 1) false ++ [true]

theorem word_length (m : ℕ) : (word m).length = 2 * m + 2 := by simp [word]

theorem word_value (m : ℕ) : BinaryArithmetic.toNat (word m) = 2 ^ (2 * m + 1) := by
  simp [word, CanonicalWeightBits.toNat_append]

abbrev program : Program 2 2 10 where
  inputStack := 0
  outputStack := 1
  entry := 0
  code := ![.set 0 true 1, .push 1 0 2, .set 0 false 3, .push 1 0 4,
    .pop 0 0 1 5, .branch 1 6 9, .set 0 false 7, .push 1 0 8,
    .push 1 0 4, .halt]

def cfg (pc : Fin 10) (v p : Bool) (input output : List Bool) : Cfg 2 2 10 :=
  ⟨some pc, ![v, p], ![input, output]⟩

def done (output : List Bool) : Cfg 2 2 10 :=
  ⟨none, ![false, false], ![[], output]⟩

private theorem step_pop_nil (v p : Bool) (output : List Bool) :
    step program (cfg 4 v p [] output) = some (cfg 5 false false [] output) := by
  simp [step, program, cfg, execInstr, readRegs, funext_iff, Fin.forall_fin_succ]

private theorem step_pop_cons (v p bit : Bool) (rest output : List Bool) :
    step program (cfg 4 v p (bit :: rest) output) =
      some (cfg 5 bit true rest output) := by
  simp [step, program, cfg, execInstr, readRegs, funext_iff, Fin.forall_fin_succ]

private theorem step_branch_true (v : Bool) (rest output : List Bool) :
    step program (cfg 5 v true rest output) = some (cfg 6 v true rest output) := by
  rfl

private theorem step_set_false (v : Bool) (rest output : List Bool) :
    step program (cfg 6 v true rest output) = some (cfg 7 false true rest output) := by
  simp [step, program, cfg, execInstr, funext_iff, Fin.forall_fin_succ]

private theorem step_push_first (rest output : List Bool) :
    step program (cfg 7 false true rest output) =
      some (cfg 8 false true rest (false :: output)) := by
  simp [step, program, cfg, execInstr, funext_iff, Fin.forall_fin_succ]

private theorem step_push_second (rest output : List Bool) :
    step program (cfg 8 false true rest output) =
      some (cfg 4 false true rest (false :: output)) := by
  simp [step, program, cfg, execInstr, funext_iff, Fin.forall_fin_succ]

theorem loop_trace (input output : List Bool) (v p : Bool) :
    Trace program (5 * input.length + 3) (cfg 4 v p input output)
      (done (List.replicate (2 * input.length) false ++ output)) := by
  induction input generalizing output v p with
  | nil =>
      exact .cons (step_pop_nil v p output)
        (.cons rfl (.cons rfl (.refl _)))
  | cons bit rest ih =>
      have ht := ih (false :: false :: output) false true
      have hr := Computation.Trace.cons (step_pop_cons v p bit rest output)
        (.cons (step_branch_true bit rest output)
          (.cons (step_set_false bit rest output)
            (.cons (step_push_first rest output)
              (.cons (step_push_second rest (false :: output)) ht))))
      have hw : List.replicate (2 * rest.length) false ++ (false :: false :: output) =
          List.replicate (2 * (rest.length + 1)) false ++ output := by
        rw [Nat.mul_add, Nat.mul_one, List.replicate_add]
        simp [List.append_assoc]
      rw [hw] at hr
      convert hr using 1 <;> simp only [List.length_cons] <;> omega

theorem entry_trace (input : List Bool) (v p : Bool) :
    Trace program (5 * input.length + 7)
      (cfg 0 v p input []) (done (word input.length)) := by
  have hp : Trace program 4 (cfg 0 v p input [])
      (cfg 4 false p input [false, true]) := by
    refine .cons (b := cfg 1 true p input []) ?_
      (.cons (b := cfg 2 true p input [true]) ?_
        (.cons (b := cfg 3 false p input [true]) ?_
          (.cons ?_ (.refl _))))
    all_goals simp [step, program, initial, cfg, execInstr, funext_iff, Fin.forall_fin_succ]
  have hl := loop_trace input [false, true] false p
  have hw : List.replicate (2 * input.length) false ++ [false, true] = word input.length := by
    simp [word, List.replicate_add, List.append_assoc]
  rw [hw] at hl
  convert hp.trans hl using 1 <;> omega

theorem source_trace (input : List Bool) :
    Trace program (5 * input.length + 7)
      (BitProgram.initial program input) (done (word input.length)) := by
  have heq : BitProgram.initial program input = cfg 0 false false input [] := by
    simp [BitProgram.initial, program, cfg, funext_iff, Fin.forall_fin_succ]
  rw [heq]
  exact entry_trace input false false

/-- The result is a binary word of linear length, although its represented
natural is exponentially large. -/
theorem constructs (m : ℕ) :
    Computation.RunsIn (BitProgram.primitive program).step
      (BitProgram.primitiveOverhead program * (5 * m + 7))
      ((BitProgram.primitive program).init (List.replicate m true))
      (BitProgram.primitiveCfg program (done (word m))) ∧
    BinaryArithmetic.toNat (word m) = 2 ^ (2 * m + 1) ∧
    (word m).length = 2 * m + 2 := by
  refine ⟨?_, word_value m, word_length m⟩
  simpa only [BitProgram.primitive_initial, List.length_replicate] using
    BitProgram.primitive_trace program (source_trace (List.replicate m true))

end Sudoku.CoverSentinelProgram
