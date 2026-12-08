import Sudoku.CanonicalWeightBits
import Sudoku.RecoveryProgramStack
import Sudoku.UnaryPulseProgram

/-!
# Binary canonical weights from two physical counters

The counter contents are immaterial: only their lengths are read. Two paid
preserving copies and two fixed pulse programs construct the two one-bits
at positions `i` and `m`. Neither the numeric weight nor a one-hot mask is
supplied as advice. The candidate-record iterator supplies its physical
visited and remaining counters and retains both for its next iteration.
-/

namespace Sudoku.CanonicalWeightCounterProgram

open OAI.Algorithms.SubexponentialSAT
open BitProgram StructuredCalls

variable {r s : ℕ}

/-- Ports: index counter, following-index counter, output, work, copy temp. -/
abbrev command (port : Fin 5 → Fin s) (value present : Fin r) : Cmd r s :=
  .seq (RecoveryProgramStack.copy (port 1) (port 3) (port 4) value present)
    (.seq (UnaryPulseProgram.command (port 3) (port 2) value present)
      (.seq (RecoveryProgramStack.copy (port 0) (port 3) (port 4) value present)
        (UnaryPulseProgram.command (port 3) (port 2) value present)))

def word (i j : ℕ) : List Bool :=
  List.replicate i false ++ true :: (List.replicate j false ++ [true])

def final (port : Fin 5 → Fin s) (value present : Fin r) (a : State r s) : State r s :=
  ⟨readRegs a.regs value present none,
    Function.update a.stacks (port 2)
      (word (a.stacks (port 0)).length (a.stacks (port 1)).length ++ a.stacks (port 2))⟩

def time (port : Fin 5 → Fin s) (a : State r s) : ℕ :=
  11 * ((a.stacks (port 0)).length + (a.stacks (port 1)).length) + 20

/-- Every copied bit and every literal false/true output bit is charged. -/
theorem eval (port : Fin 5 → Fin s) (hinj : Function.Injective port)
    (value present : Fin r) (hvp : value ≠ present) (a : State r s)
    (hwork : a.stacks (port 3) = []) (htmp : a.stacks (port 4) = []) :
    Eval (command port value present) (time port a) a (final port value present a) := by
  have hne {i j : Fin 5} (h : i ≠ j) : port i ≠ port j := fun he => h (hinj he)
  let a₁ := RecoveryProgramStack.copyState (port 1) (port 3) value present a
  let a₂ := UnaryPulseProgram.after (port 3) (port 2) value present a₁
  let a₃ := RecoveryProgramStack.copyState (port 0) (port 3) value present a₂
  let a₄ := UnaryPulseProgram.after (port 3) (port 2) value present a₃
  have h₁ := RecoveryProgramStack.copy_eval (port 1) (port 3) (port 4) value present
    (hne (by decide)) (hne (by decide)) (hne (by decide)) hvp a htmp
  have h₂ := UnaryPulseProgram.eval (port 3) (port 2) value present
    (hne (by decide)) hvp a₁
  have ht₂ : a₂.stacks (port 4) = [] := by
    simp [a₂, a₁, UnaryPulseProgram.after, UnaryPulseProgram.pulseStacks,
      RecoveryProgramStack.copyState, StackRoutines.copyStacks, hinj.eq_iff, htmp]
  have h₃ := RecoveryProgramStack.copy_eval (port 0) (port 3) (port 4) value present
    (hne (by decide)) (hne (by decide)) (hne (by decide)) hvp a₂ ht₂
  have h₄ := UnaryPulseProgram.eval (port 3) (port 2) value present
    (hne (by decide)) hvp a₃
  have hfinal : a₄ = final port value present a := by
    apply congrArg₂ StructuredProgram.State.mk
    · simp [a₄, a₃, a₂, a₁, final, UnaryPulseProgram.after,
        RecoveryProgramStack.copyState, StackRoutines.readRegs_reset]
    · funext j
      by_cases ho : j = port 2
      · subst j
        simp [a₄, a₃, a₂, a₁, final, word, UnaryPulseProgram.after,
          UnaryPulseProgram.pulseStacks, RecoveryProgramStack.copyState,
          StackRoutines.copyStacks, hinj.eq_iff, hwork, List.append_assoc]
      · by_cases hw : j = port 3
        · subst j
          simp [a₄, a₃, a₂, a₁, final, UnaryPulseProgram.after,
            UnaryPulseProgram.pulseStacks, RecoveryProgramStack.copyState,
            StackRoutines.copyStacks, hinj.eq_iff, hwork]
        · simp [a₄, a₃, a₂, a₁, final, UnaryPulseProgram.after,
            UnaryPulseProgram.pulseStacks, RecoveryProgramStack.copyState,
            StackRoutines.copyStacks, ho, hw]
  have h := h₁.seq (h₂.seq (h₃.seq h₄))
  change Eval (command port value present) _ a a₄ at h
  rw [hfinal] at h
  convert h using 1
  simp [time, a₃, a₂, a₁, UnaryPulseProgram.after, UnaryPulseProgram.pulseStacks,
    RecoveryProgramStack.copyState, StackRoutines.copyStacks, hinj.eq_iff, hwork] <;> omega

theorem final_output (port : Fin 5 → Fin s) (value present : Fin r) (a : State r s) :
    (final port value present a).stacks (port 2) =
      word (a.stacks (port 0)).length (a.stacks (port 1)).length ++ a.stacks (port 2) := by
  simp [final]

theorem final_frame (port : Fin 5 → Fin s) (value present : Fin r) (a : State r s)
    (i : Fin s) (hi : i ≠ port 2) :
    (final port value present a).stacks i = a.stacks i := by
  simp [final, hi]

theorem word_eq {m : ℕ} (i : Fin m) : word i.val (m - i.val - 1) =
    CanonicalWeightBits.word i := by
  simp [word, CanonicalWeightBits.word, List.append_assoc]

theorem word_value {m : ℕ} (i : Fin m) :
    BinaryArithmetic.toNat (word i.val (m - i.val - 1)) = CanonicalWeights.weight i := by
  rw [word_eq, CanonicalWeightBits.word_value]

theorem time_le (port : Fin 5 → Fin s) (a : State r s) (m : ℕ)
    (h : (a.stacks (port 0)).length + (a.stacks (port 1)).length + 1 = m) :
    time port a ≤ 11 * m + 20 := by
  unfold time
  omega

abbrev program (port : Fin 5 → Fin s) (value present : Fin r) :=
  compiled (command port value present) (port 0) (port 2)

/-- A fixed machine, independent of the counter lengths, performs this stage. -/
theorem primitive (port : Fin 5 → Fin s) (hinj : Function.Injective port)
    (value present : Fin r) (hvp : value ≠ present) (a : State r s)
    (hwork : a.stacks (port 3) = []) (htmp : a.stacks (port 4) = []) :
    Computation.RunsIn (BitProgram.primitive (program port value present)).step
      (primitiveOverhead (program port value present) * (time port a + 1))
      (primitiveCfg (program port value present)
        (a.withPC (some (program port value present).entry)))
      (primitiveCfg (program port value present) ((final port value present a).withPC none)) :=
  primitive_trace _ (compiled_halt_trace (eval port hinj value present hvp a hwork htmp)
    (port 0) (port 2))

end Sudoku.CanonicalWeightCounterProgram
