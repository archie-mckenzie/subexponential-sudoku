import OAI.Algorithms.SubexponentialSAT.ArithmeticCalls
import OAI.Algorithms.SubexponentialSAT.RegisterResetProgram
import OAI.Algorithms.SubexponentialSAT.SubexpParameterProgram

/-!
# A measured double-logarithm call for the integer schedule

The fixed finite program copies its source word, resets the three registers
used by the logarithm routine, and invokes the verified binary double-log
program. Source words and all unrelated stacks are preserved. Its input may
contain arbitrary zero padding; no arithmetic operation is treated as one
instruction.
-/

namespace Sudoku.ScheduleLogCall

open OAI.Algorithms.SubexponentialSAT
open BitProgram StructuredCalls

abbrev Data (S : ℕ) := State 8 S

structure Ports (S : ℕ) where
  source : Fin S
  out : Fin S
  work : Fin 2 ↪ Fin S
  out_ne_source : out ≠ source
  work_ne_source : ∀ i, work i ≠ source
  work_ne_out : ∀ i, work i ≠ out

def Ready {S : ℕ} (p : Ports S) (d : Data S) : Prop :=
  d.stacks p.out = [] ∧ ∀ i, d.stacks (p.work i) = []

def registers : Fin 3 ↪ Fin 8 where
  toFun := Fin.castAdd 5
  inj' := by
    intro i j h
    exact Fin.ext (congrArg (fun k : Fin 8 => k.val) h)

@[simp] theorem out_ne_work {S : ℕ} (p : Ports S) (i : Fin 2) :
    p.out ≠ p.work i := (p.work_ne_out i).symm

def stackMap {S : ℕ} (p : Ports S) : Fin 3 → Fin S :=
  ![p.out, p.work 0, p.work 1]

theorem stackMap_injective {S : ℕ} (p : Ports S) :
    Function.Injective (stackMap p) := by
  intro i j h
  fin_cases i <;> fin_cases j <;>
    simp_all [stackMap, p.work.injective.eq_iff, p.work_ne_out]

abbrev resetFirst {S : ℕ} : Cmd 8 S :=
  RegisterResetProgram.clear [0, 1, 2]

def resetData {S : ℕ} (d : Data S) : Data S :=
  RegisterResetProgram.cleared [0, 1, 2] d

theorem reset_eval {S : ℕ} (d : Data S) : Eval resetFirst 3 d (resetData d) :=
  RegisterResetProgram.clear_eval [0, 1, 2] d

@[simp] theorem reset_register {S : ℕ} (d : Data S) (i : Fin 3) :
    (resetData d).regs (registers i) = false := by
  fin_cases i <;> rfl

@[simp] theorem reset_stacks {S : ℕ} (d : Data S) :
    (resetData d).stacks = d.stacks := rfl

abbrev inPlace {S : ℕ} (p : Ports S) : Cmd 8 S :=
  .seq resetFirst
    (.call (ProgramLinking.liftProgram SubexpParameterProgram.doubleLogProgram
      registers (stackMap p)))

/-- The destructive part is run only on the copied output word. All its
work stacks are restored to their incoming empty state. -/
theorem inPlace_eval {S : ℕ} (p : Ports S) (d : Data S)
    (hwork : ∀ i, d.stacks (p.work i) = []) :
    ∃ t word,
      Eval (inPlace p) t d
        ⟨(resetData d).regs, Function.update d.stacks p.out word⟩ ∧
      BinaryArithmetic.toNat word =
        Nat.log2 (Nat.log2 (BinaryArithmetic.toNat (d.stacks p.out))) ∧
      word.length ≤ (d.stacks p.out).length ∧
      t ≤ 3 + 2 * SubexpParameterProgram.logBound (d.stacks p.out).length := by
  obtain ⟨word, hv, hl, t, ht, hr⟩ :=
    SubexpParameterProgram.doubleLog_correct (d.stacks p.out)
  let a := resetData d
  let b : Data S := ⟨a.regs, Function.update d.stacks p.out word⟩
  have hi : embedState registers (stackMap p) a
      (StructuredProgram.ioState (0 : Fin 3) (d.stacks p.out)) = a := by
    apply embedState_eq_of_ports _ _ _ _ _ registers.injective (stackMap_injective p)
    · intro i
      exact reset_register d i
    · intros; rfl
    · intro i
      fin_cases i <;> simp [a, stackMap, hwork]
    · intros; rfl
  have ho : embedState registers (stackMap p) a
      (StructuredProgram.ioState (0 : Fin 3) word) = b := by
    apply embedState_eq_of_ports _ _ _ _ _ registers.injective (stackMap_injective p)
    · intro i
      exact reset_register d i
    · intros; rfl
    · intro i
      fin_cases i <;> simp [b, stackMap, p.work_ne_out, hwork]
    · intro j hj
      have hjo : j ≠ p.out := fun h => hj ⟨0, by simpa [stackMap] using h.symm⟩
      simp [b, a, hjo]
  have he := eval_call_lifted SubexpParameterProgram.doubleLogProgram
    registers (stackMap p) a registers.injective (stackMap_injective p)
    (a := StructuredProgram.ioState (0 : Fin 3) (d.stacks p.out))
    (b := StructuredProgram.ioState (0 : Fin 3) word) hr
  change Eval _ t
    (embedState registers (stackMap p) a
      (StructuredProgram.ioState (0 : Fin 3) (d.stacks p.out)))
    (embedState registers (stackMap p) a
      (StructuredProgram.ioState (0 : Fin 3) word)) at he
  rw [hi, ho] at he
  refine ⟨3 + t, word, (reset_eval d).seq he, ?_, hl, by omega⟩
  simpa only [SubexpPackingParameters.s, SubexpParameterProgram.value_eq_toNat] using hv

abbrev command {S : ℕ} (p : Ports S) : Cmd 8 S :=
  .seq (ArithmeticCalls.copyAt p.source p.out (p.work 1)) (inPlace p)

/-- A source-preserving logarithm call with an actual finite instruction
trace and a bound depending on the represented word's length. -/
theorem command_eval {S : ℕ} (p : Ports S) (d : Data S) (hd : Ready p d) :
    ∃ (t : ℕ) (rf : Fin 8 → Bool) (word : List Bool),
      Eval (command p) t d ⟨rf, Function.update d.stacks p.out word⟩ ∧
      BinaryArithmetic.toNat word =
        Nat.log2 (Nat.log2 (BinaryArithmetic.toNat (d.stacks p.source))) ∧
      word.length ≤ (d.stacks p.source).length ∧
      t ≤ 7 * (d.stacks p.source).length + 8 +
        2 * SubexpParameterProgram.logBound (d.stacks p.source).length := by
  let a := ArithmeticCalls.afterCopy p.source p.out d
  have hc := ArithmeticCalls.copyAt_eval p.source p.out (p.work 1) d
    p.out_ne_source.symm (p.work_ne_source 1).symm (p.work_ne_out 1) hd.1 (hd.2 1)
  have ha : a.stacks p.out = d.stacks p.source := by
    simp [a, ArithmeticCalls.afterCopy]
  obtain ⟨t, word, he, hv, hl, ht⟩ := inPlace_eval p a (by
    intro i
    simp [a, ArithmeticCalls.afterCopy, p.work_ne_out, hd.2])
  have hs : Function.update a.stacks p.out word = Function.update d.stacks p.out word := by
    simp [a, ArithmeticCalls.afterCopy, Function.update_idem]
  rw [hs] at he
  rw [ha] at hv hl ht
  exact ⟨7 * (d.stacks p.source).length + 5 + t, (resetData a).regs, word,
    hc.seq he, hv, hl, by omega⟩

theorem command_eval_polynomial {S : ℕ} (p : Ports S) (d : Data S) (hd : Ready p d) :
    ∃ (t : ℕ) (rf : Fin 8 → Bool) (word : List Bool),
      Eval (command p) t d ⟨rf, Function.update d.stacks p.out word⟩ ∧
      BinaryArithmetic.toNat word =
        Nat.log2 (Nat.log2 (BinaryArithmetic.toNat (d.stacks p.source))) ∧
      word.length ≤ (d.stacks p.source).length ∧
      t ≤ 64 * ((d.stacks p.source).length + 1) ^ 2 := by
  obtain ⟨t, rf, word, he, hv, hl, ht⟩ := command_eval p d hd
  refine ⟨t, rf, word, he, hv, hl, ?_⟩
  rw [SubexpParameterProgram.logBound_eq] at ht
  nlinarith

def program {S : ℕ} (p : Ports S) := compiled (command p) p.source p.out

theorem program_primitive {S : ℕ} (p : Ports S) (d : Data S) (hd : Ready p d) :
    ∃ (rf : Fin 8 → Bool) (word : List Bool),
      Computation.RunsIn (primitive (program p)).step
        (primitiveOverhead (program p) *
          (64 * ((d.stacks p.source).length + 1) ^ 2 + 1))
        (primitiveCfg (program p) (d.withPC (some (program p).entry)))
        (primitiveCfg (program p)
          ((⟨rf, Function.update d.stacks p.out word⟩ : Data S).withPC none)) ∧
      BinaryArithmetic.toNat word =
        Nat.log2 (Nat.log2 (BinaryArithmetic.toNat (d.stacks p.source))) ∧
      word.length ≤ (d.stacks p.source).length := by
  obtain ⟨t, rf, word, he, hv, hl, ht⟩ := command_eval_polynomial p d hd
  exact ⟨rf, word, BitProgram.primitive_execution _
    ⟨t + 1, Nat.add_le_add_right ht 1, compiled_halt_trace he p.source p.out⟩, hv, hl⟩

end Sudoku.ScheduleLogCall
