import OAI.Algorithms.SubexponentialSAT.SubexpClauseMastersProgram
import OAI.Algorithms.SubexponentialSAT.SubexpParameterProgram

/-!
# Measured loading of the unary sparsification counters

Three preserved binary words provide the universe size and the two strict
subset bounds. Three actual binary-to-unary loops fill fixed output stacks.
A fixed suffix adds one bit to each strict bound; consumers inspect lengths,
so those additional bits can be false. All conversion scratch is cleared.
-/

namespace Sudoku.ParameterUnaryProgram

open OAI.Algorithms.SubexponentialSAT
open BitProgram StructuredCalls
open SubexpClauseMastersProgram (unaryCopy unaryCopyBound unary write zeroRegs)

abbrev Data := State 3 14

def Ready (d : Data) : Prop :=
  d.stacks 4 = [] ∧ d.stacks 5 = [] ∧ d.stacks 6 = [] ∧
    d.stacks 11 = [] ∧ d.stacks 12 = [] ∧ d.stacks 13 = []

def afterFirst (d : Data) : Data := write d 4 (unary (d.stacks 0))

def afterSecond (d : Data) : Data :=
  write (afterFirst d) 5 (unary (d.stacks 1))

def afterThird (d : Data) : Data :=
  write (afterSecond d) 6 (unary (d.stacks 2))

def output (d : Data) : Data :=
  ⟨zeroRegs, Function.update (Function.update (Function.update d.stacks
    4 (unary (d.stacks 0))) 5 (false :: unary (d.stacks 1)))
      6 (false :: unary (d.stacks 2))⟩

abbrev strictSuffix : Cmd 3 14 := .base
  (.seq (.atom (.set 0 false))
    (.seq (.atom (.push 5 0)) (.atom (.push 6 0))))

theorem strictSuffix_eval (d : Data) :
    Eval strictSuffix 3 (afterThird d) (output d) := by
  have h := (StructuredProgram.Eval.atom (.set (0 : Fin 3) false) (afterThird d)).seq
    ((StructuredProgram.Eval.atom (.push (5 : Fin 14) 0) _).seq
      (StructuredProgram.Eval.atom (.push (6 : Fin 14) 0) _))
  apply Eval.base
  convert h using 1
  apply congrArg₂ StructuredProgram.State.mk
  · funext i
    fin_cases i <;> rfl
  · funext i
    fin_cases i <;> rfl

abbrev command : Cmd 3 14 :=
  .seq (unaryCopy 0 4)
    (.seq (unaryCopy 1 5) (.seq (unaryCopy 2 6) strictSuffix))

def exactBound (d : Data) : ℕ :=
  unaryCopyBound (d.stacks 0) +
    (unaryCopyBound (d.stacks 1) + (unaryCopyBound (d.stacks 2) + 3))

/-- Every count is emitted by the verified conversion loop, with no unary
counter or parameter word supplied as unpaid advice. -/
theorem command_eval (d : Data) (hd : Ready d) :
    ∃ t ≤ exactBound d, Eval command t d (output d) := by
  obtain ⟨h4, h5, h6, h11, h12, h13⟩ := hd
  obtain ⟨t0, ht0, he0⟩ := SubexpClauseMastersProgram.unaryCopy_eval 0 4 d
    (by decide) (by decide) (by decide) (by decide) h4 h11 h12 h13
  change Eval (unaryCopy 0 4) t0 d (afterFirst d) at he0
  obtain ⟨t1, ht1, he1⟩ := SubexpClauseMastersProgram.unaryCopy_eval 1 5 (afterFirst d)
    (by decide) (by decide) (by decide) (by decide)
    (by simp [afterFirst, write, h5]) (by simp [afterFirst, write, h11])
    (by simp [afterFirst, write, h12]) (by simp [afterFirst, write, h13])
  change Eval (unaryCopy 1 5) t1 (afterFirst d) (afterSecond d) at he1
  change t1 ≤ unaryCopyBound (d.stacks 1) at ht1
  obtain ⟨t2, ht2, he2⟩ := SubexpClauseMastersProgram.unaryCopy_eval 2 6 (afterSecond d)
    (by decide) (by decide) (by decide) (by decide)
    (by simp [afterSecond, afterFirst, write, h6])
    (by simp [afterSecond, afterFirst, write, h11])
    (by simp [afterSecond, afterFirst, write, h12])
    (by simp [afterSecond, afterFirst, write, h13])
  change Eval (unaryCopy 2 6) t2 (afterSecond d) (afterThird d) at he2
  change t2 ≤ unaryCopyBound (d.stacks 2) at ht2
  refine ⟨t0 + (t1 + (t2 + 3)), ?_, he0.seq (he1.seq (he2.seq (strictSuffix_eval d)))⟩
  dsimp [exactBound]
  omega

def maxLength (d : Data) : ℕ :=
  max (d.stacks 0).length (max (d.stacks 1).length (d.stacks 2).length)

def valueSum (d : Data) : ℕ :=
  BinaryArithmetic.toNat (d.stacks 0) + BinaryArithmetic.toNat (d.stacks 1) +
    BinaryArithmetic.toNat (d.stacks 2)

def bound (d : Data) : ℕ := 128 * (valueSum d + 1) * (maxLength d + 1)

theorem unaryCopyBound_le (bits : List Bool) (L : ℕ) (hL : bits.length ≤ L) :
    unaryCopyBound bits ≤ 40 * (BinaryArithmetic.toNat bits + 1) * (L + 1) := by
  have hmul := Nat.mul_le_mul_left
    (32 * (BinaryArithmetic.toNat bits + 1)) (Nat.add_le_add_right hL 1)
  unfold unaryCopyBound CounterConversions.runtimeBound
  rw [SubexpParameterProgram.value_eq_toNat]
  nlinarith

theorem exactBound_le (d : Data) : exactBound d ≤ bound d := by
  have h0 := unaryCopyBound_le (d.stacks 0) (maxLength d) (le_max_left _ _)
  have h1 := unaryCopyBound_le (d.stacks 1) (maxLength d)
    ((le_max_left _ _).trans (le_max_right _ _))
  have h2 := unaryCopyBound_le (d.stacks 2) (maxLength d)
    ((le_max_right _ _).trans (le_max_right _ _))
  unfold exactBound bound valueSum
  nlinarith

theorem command_eval_bounded (d : Data) (hd : Ready d) :
    ∃ t ≤ bound d, Eval command t d (output d) := by
  obtain ⟨t, ht, he⟩ := command_eval d hd
  exact ⟨t, ht.trans (exactBound_le d), he⟩

theorem output_registers (d : Data) : (output d).regs = zeroRegs := rfl

theorem output_universe (d : Data) :
    (output d).stacks 4 = List.replicate (BinaryArithmetic.toNat (d.stacks 0)) true := by
  simp [output, unary, SubexpParameterProgram.value_eq_toNat]

theorem output_fingerprint (d : Data) :
    (output d).stacks 5 =
      false :: List.replicate (BinaryArithmetic.toNat (d.stacks 1)) true := by
  simp [output, unary, SubexpParameterProgram.value_eq_toNat]

theorem output_target (d : Data) :
    (output d).stacks 6 =
      false :: List.replicate (BinaryArithmetic.toNat (d.stacks 2)) true := by
  simp [output, unary, SubexpParameterProgram.value_eq_toNat]

theorem output_lengths (d : Data) :
    ((output d).stacks 4).length = BinaryArithmetic.toNat (d.stacks 0) ∧
      ((output d).stacks 5).length = BinaryArithmetic.toNat (d.stacks 1) + 1 ∧
      ((output d).stacks 6).length = BinaryArithmetic.toNat (d.stacks 2) + 1 := by
  simp [output_universe, output_fingerprint, output_target]

theorem output_frame (d : Data) (i : Fin 14) (h4 : i ≠ 4) (h5 : i ≠ 5) (h6 : i ≠ 6) :
    (output d).stacks i = d.stacks i := by
  simp [output, h4, h5, h6]

theorem output_work_empty (d : Data) (hd : Ready d) :
    (output d).stacks 11 = [] ∧ (output d).stacks 12 = [] ∧
      (output d).stacks 13 = [] := by
  obtain ⟨_, _, _, h11, h12, h13⟩ := hd
  simp [output, h11, h12, h13]

def program := compiled command (0 : Fin 14) 6

theorem source_runs (d : Data) (hd : Ready d) :
    RunsIn program (bound d + 1) (d.withPC (some program.entry))
      ((output d).withPC none) := by
  obtain ⟨t, ht, he⟩ := command_eval_bounded d hd
  exact ⟨t + 1, Nat.add_le_add_right ht 1, compiled_halt_trace he 0 6⟩

theorem lifted_execution {R S : ℕ} (register : Fin 3 → Fin R)
    (stack : Fin 14 → Fin S) (hregister : Function.Injective register)
    (hstack : Function.Injective stack) (frame : State R S) (d : Data) (hd : Ready d) :
    ∃ t ≤ bound d + 1,
      Eval (.call (ProgramLinking.liftProgram program register stack)) t
        (embedState register stack frame d) (embedState register stack frame (output d)) := by
  obtain ⟨t, ht, he⟩ := source_runs d hd
  exact ⟨t, ht, eval_call_lifted program register stack frame hregister hstack he⟩

/-- The simulation constant belongs to this single fixed program. -/
theorem primitive_runs (d : Data) (hd : Ready d) :
    Computation.RunsIn (primitive program).step
      (primitiveOverhead program * (bound d + 1))
      (primitiveCfg program (d.withPC (some program.entry)))
      (primitiveCfg program ((output d).withPC none)) :=
  primitive_execution program (source_runs d hd)

end Sudoku.ParameterUnaryProgram
