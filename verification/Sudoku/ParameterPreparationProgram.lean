import Sudoku.ParameterScheduleProgram
import Sudoku.ParameterUnaryProgram

/-!
# Complete measured preparation of the sparsification parameters

A fixed program first computes the binary parameters from the binary universe
size, then loads the unary iteration counters into three new stacks. The
second call uses the first call's actual output ports; no intermediate input
word or reset state is supplied without execution.
-/

namespace Sudoku.ParameterPreparationProgram

open OAI.Algorithms.SubexponentialSAT
open BitProgram StructuredCalls
open BinaryArithmetic (toNat)
open ComputableContainerSchedule

abbrev Data := State 8 25

def scheduleStacks : Fin 22 ↪ Fin 25 where
  toFun := Fin.castAdd 3
  inj' := by
    intro i j h
    exact Fin.ext (congrArg (fun k : Fin 25 => k.val) h)

def unaryRegisters : Fin 3 ↪ Fin 8 where
  toFun := Fin.castAdd 5
  inj' := by
    intro i j h
    exact Fin.ext (congrArg (fun k : Fin 8 => k.val) h)

def unaryStacks : Fin 14 ↪ Fin 25 where
  toFun := ![0, 6, 12, 16, 22, 23, 24, 17, 18, 19, 20, 13, 14, 15]
  inj' := by decide

abbrev scheduleCall : Cmd 8 25 :=
  .call (ProgramLinking.liftProgram ParameterScheduleProgram.program id scheduleStacks)

abbrev unaryCall : Cmd 8 25 :=
  .call (ProgramLinking.liftProgram ParameterUnaryProgram.program unaryRegisters unaryStacks)

abbrev command : Cmd 8 25 := .seq scheduleCall unaryCall

def program := compiled command (0 : Fin 25) 24

def extended (d : ParameterScheduleProgram.Data) : Data :=
  ⟨d.regs, fun i => if h : i.val < 22 then d.stacks ⟨i.val, h⟩ else []⟩

@[simp] theorem extended_stack (d : ParameterScheduleProgram.Data) (i : Fin 22) :
    (extended d).stacks (scheduleStacks i) = d.stacks i := by
  change (if h : i.val < 22 then d.stacks ⟨i.val, h⟩ else []) = d.stacks i
  rw [dite_eq_left i.isLt]

theorem extended_high (d : ParameterScheduleProgram.Data) (i : Fin 25)
    (hi : 22 ≤ i.val) : (extended d).stacks i = [] := by
  simp [extended, show ¬i.val < 22 by omega]

theorem embed_schedule (d : ParameterScheduleProgram.Data) :
    embedState id scheduleStacks (StructuredProgram.ioState (0 : Fin 25) []) d =
      extended d := by
  apply embedState_eq_of_ports _ _ _ _ _ Function.injective_id scheduleStacks.injective
  · intro i; rfl
  · intro i hi
    exact (hi ⟨i, rfl⟩).elim
  · intro i
    exact extended_stack d i
  · intro i hi
    have hhigh : 22 ≤ i.val := by
      by_contra hn
      have hlt : i.val < 22 := by omega
      exact hi ⟨⟨i.val, hlt⟩, Fin.ext rfl⟩
    rw [extended_high d i hhigh]
    simp

theorem extended_initial (input : List Bool) :
    extended (StructuredProgram.ioState (ParameterScheduleProgram.low 0) input) =
      StructuredProgram.ioState (0 : Fin 25) input := by
  apply congrArg₂ StructuredProgram.State.mk
  · rfl
  · funext i
    fin_cases i <;> rfl

def unaryInput (a : Data) : ParameterUnaryProgram.Data :=
  ⟨a.regs ∘ unaryRegisters, a.stacks ∘ unaryStacks⟩

theorem embed_unary_input (a : Data) :
    embedState unaryRegisters unaryStacks a (unaryInput a) = a := by
  apply embedState_eq_of_ports _ _ _ _ _ unaryRegisters.injective unaryStacks.injective <;>
    intros <;> rfl

def completed (a : Data) : Data :=
  ⟨fun i => if i.val < 3 then false else a.regs i,
    Function.update (Function.update (Function.update a.stacks
      22 (SubexpClauseMastersProgram.unary (a.stacks 0)))
        23 (false :: SubexpClauseMastersProgram.unary (a.stacks 6)))
        24 (false :: SubexpClauseMastersProgram.unary (a.stacks 12))⟩

theorem completed_frame (a : Data) (i : Fin 25)
    (h22 : i ≠ 22) (h23 : i ≠ 23) (h24 : i ≠ 24) :
    (completed a).stacks i = a.stacks i := by
  simp [completed, h22, h23, h24]

theorem embed_unary_output (a : Data) :
    embedState unaryRegisters unaryStacks a (ParameterUnaryProgram.output (unaryInput a)) =
      completed a := by
  apply embedState_eq_of_ports _ _ _ _ _ unaryRegisters.injective unaryStacks.injective
  · intro i
    fin_cases i <;> rfl
  · intro i hi
    have hhigh : 3 ≤ i.val := by
      by_contra hn
      have hlt : i.val < 3 := by omega
      exact hi ⟨⟨i.val, hlt⟩, Fin.ext rfl⟩
    simp [completed, show ¬i.val < 3 by omega]
  · intro i
    fin_cases i <;> rfl
  · intro i hi
    exact completed_frame a i
      (fun h => hi ⟨4, by simpa [unaryStacks] using h.symm⟩)
      (fun h => hi ⟨5, by simpa [unaryStacks] using h.symm⟩)
      (fun h => hi ⟨6, by simpa [unaryStacks] using h.symm⟩)

theorem unary_ready (d : ParameterScheduleProgram.Data)
    (hwork : ∀ i : Fin 22, 13 ≤ i.val → d.stacks i = []) :
    ParameterUnaryProgram.Ready (unaryInput (extended d)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact extended_high d 22 (by decide)
  · exact extended_high d 23 (by decide)
  · exact extended_high d 24 (by decide)
  · change d.stacks 13 = []
    exact hwork 13 (by decide)
  · change d.stacks 14 = []
    exact hwork 14 (by decide)
  · change d.stacks 15 = []
    exact hwork 15 (by decide)

def timeBound (n L : ℕ) : ℕ :=
  ParameterScheduleProgram.timeBound L +
    128 * (6 * n + 6) * (2 ^ 12 * (L + 16) + 1) + 2

theorem unary_bound (n L : ℕ) (d : ParameterScheduleProgram.Data)
    (hn : toNat (d.stacks 0) = n)
    (he : toNat (d.stacks 6) = fingerprintLimit n)
    (h4 : toNat (d.stacks 12) = 4 * fingerprintLimit n)
    (hwidth : ∀ i : Fin 22, (d.stacks i).length ≤ 2 ^ 12 * (L + 16)) :
    ParameterUnaryProgram.bound (unaryInput (extended d)) ≤
      128 * (6 * n + 6) * (2 ^ 12 * (L + 16) + 1) := by
  have hell : fingerprintLimit n ≤ n + 1 :=
    Nat.add_le_add_right (Nat.div_le_self n (scale n)) 1
  have hvalues : ParameterUnaryProgram.valueSum (unaryInput (extended d)) + 1 ≤
      6 * n + 6 := by
    change toNat ((extended d).stacks 0) + toNat ((extended d).stacks 6) +
      toNat ((extended d).stacks 12) + 1 ≤ _
    change toNat (d.stacks 0) + toNat (d.stacks 6) + toNat (d.stacks 12) + 1 ≤ _
    rw [hn, he, h4]
    omega
  have hlength : ParameterUnaryProgram.maxLength (unaryInput (extended d)) ≤
      2 ^ 12 * (L + 16) := by
    change max (d.stacks 0).length (max (d.stacks 6).length (d.stacks 12).length) ≤ _
    exact max_le (hwidth 0) (max_le (hwidth 6) (hwidth 12))
  exact Nat.mul_le_mul (Nat.mul_le_mul_left 128 hvalues)
    (Nat.add_le_add_right hlength 1)

def Result (n : ℕ) (d : Data) : Prop :=
  toNat (d.stacks 0) = n ∧
    toNat (d.stacks 3) = scale n ∧
    toNat (d.stacks 6) = fingerprintLimit n ∧
    toNat (d.stacks 10) = degree n ∧
    toNat (d.stacks 12) = 4 * fingerprintLimit n ∧
    d.stacks 22 = List.replicate n true ∧
    d.stacks 23 = false :: List.replicate (fingerprintLimit n) true ∧
    d.stacks 24 = false :: List.replicate (4 * fingerprintLimit n) true ∧
    ∀ i : Fin 25, 13 ≤ i.val → i.val < 22 → d.stacks i = []

theorem result_lengths {n : ℕ} {d : Data} (h : Result n d) :
    (d.stacks 22).length = n ∧
      (d.stacks 23).length = fingerprintLimit n + 1 ∧
      (d.stacks 24).length = 4 * fingerprintLimit n + 1 := by
  obtain ⟨_, _, _, _, _, h22, h23, h24, _⟩ := h
  simp [h22, h23, h24]

theorem completed_result (n : ℕ) (d : ParameterScheduleProgram.Data)
    (hn : toNat (d.stacks 0) = n) (hs : toNat (d.stacks 3) = scale n)
    (he : toNat (d.stacks 6) = fingerprintLimit n)
    (hd : toNat (d.stacks 10) = degree n)
    (h4 : toNat (d.stacks 12) = 4 * fingerprintLimit n)
    (hwork : ∀ i : Fin 22, 13 ≤ i.val → d.stacks i = []) :
    Result n (completed (extended d)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact hn
  · exact hs
  · exact he
  · exact hd
  · exact h4
  · change SubexpClauseMastersProgram.unary (d.stacks 0) = List.replicate n true
    rw [SubexpClauseMastersProgram.unary, SubexpParameterProgram.value_eq_toNat, hn]
  · change false :: SubexpClauseMastersProgram.unary (d.stacks 6) =
      false :: List.replicate (fingerprintLimit n) true
    rw [SubexpClauseMastersProgram.unary, SubexpParameterProgram.value_eq_toNat, he]
  · change false :: SubexpClauseMastersProgram.unary (d.stacks 12) =
      false :: List.replicate (4 * fingerprintLimit n) true
    rw [SubexpClauseMastersProgram.unary, SubexpParameterProgram.value_eq_toNat, h4]
  · intro i hlow hhigh
    rw [completed_frame _ i (by intro h; subst i; norm_num at hhigh)
      (by intro h; subst i; norm_num at hhigh) (by intro h; subst i; norm_num at hhigh)]
    change (if h : i.val < 22 then d.stacks ⟨i.val, h⟩ else []) = []
    rw [dite_eq_left hhigh]
    exact hwork _ hlow

/-- Source execution starts from a single raw binary universe-size word.
Both component calls and the final halt are paid in the displayed bound. -/
theorem source_correct (input : List Bool) :
    ∃ d : Data, RunsIn program (timeBound (toNat input) input.length)
      (initial program input) (d.withPC none) ∧ Result (toNat input) d := by
  obtain ⟨d, ⟨ts, hts, hsTrace⟩, hn, hs, he, hd, h4, hwork, hwidth⟩ :=
    ParameterScheduleProgram.source_correct input
  have hsCall := eval_call_lifted ParameterScheduleProgram.program id scheduleStacks
    (StructuredProgram.ioState (0 : Fin 25) []) Function.injective_id scheduleStacks.injective
    (a := StructuredProgram.ioState (ParameterScheduleProgram.low 0) input) (b := d) hsTrace
  rw [embed_schedule, embed_schedule, extended_initial] at hsCall
  have hready := unary_ready d hwork
  obtain ⟨tu, htu, huCall⟩ := ParameterUnaryProgram.lifted_execution unaryRegisters unaryStacks
    unaryRegisters.injective unaryStacks.injective (extended d) (unaryInput (extended d)) hready
  rw [embed_unary_input, embed_unary_output] at huCall
  have hbound := unary_bound (toNat input) input.length d hn he h4 hwidth
  have htrace := compiled_halt_trace (hsCall.seq huCall) (0 : Fin 25) 24
  refine ⟨completed (extended d), ⟨ts + tu + 1, ?_, htrace⟩,
    completed_result (toNat input) d hn hs he hd h4 hwork⟩
  dsimp [timeBound]
  norm_num only at hbound ⊢
  omega

/-- One fixed primitive machine computes the binary schedule and its unary
counter inputs, including their actual preparation costs. -/
theorem primitive_correct (input : List Bool) :
    ∃ d : Data, Computation.RunsIn (primitive program).step
      (primitiveOverhead program * timeBound (toNat input) input.length)
      ((primitive program).init input) (primitiveCfg program (d.withPC none)) ∧
      Result (toNat input) d := by
  obtain ⟨d, hr, hres⟩ := source_correct input
  refine ⟨d, ?_, hres⟩
  simpa only [primitive_initial] using primitive_execution program hr

end Sudoku.ParameterPreparationProgram
