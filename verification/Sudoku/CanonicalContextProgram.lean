import Sudoku.FramedWordEmitter
import Sudoku.RecoveryProgramStack

/-!
# Paid construction of canonical-DP query contexts

The context contains five framed words: the global state basis, the target,
the original family with stable weights, the optimum budget, and infinity's
binary sentinel. Five is part of the finite program, not a runtime count.
Each field is preserved by a real copy before physical frame emission.
-/

namespace Sudoku.CanonicalContextProgram

open OAI.Algorithms.SubexponentialSAT
open BitProgram StructuredCalls

variable {r s : ℕ}

def frameCopy (src work tmp dst : Fin s) (value present : Fin r) : Cmd r s :=
  .seq (RecoveryProgramStack.copy src work tmp value present)
    (.call (FramedWordEmitter.program work tmp dst value present))

def framed (src dst : Fin s) (value present : Fin r) (a : State r s) : State r s :=
  ⟨readRegs a.regs value present none,
    Function.update a.stacks dst (FramedWordParser.wire (a.stacks src) ++ a.stacks dst)⟩

/-- The fourteen instructions per bit include preserving the source,
reversing the copied word, escaping it and writing its frame delimiter. -/
theorem frameCopy_eval (src work tmp dst : Fin s) (value present : Fin r)
    (hsw : src ≠ work) (hst : src ≠ tmp) (hsd : src ≠ dst)
    (hwt : work ≠ tmp) (hwd : work ≠ dst) (htd : tmp ≠ dst)
    (hvp : value ≠ present) (a : State r s)
    (hw : a.stacks work = []) (ht : a.stacks tmp = []) :
    Eval (frameCopy src work tmp dst value present)
      (14 * (a.stacks src).length + 11) a (framed src dst value present a) := by
  let b := RecoveryProgramStack.copyState src work value present a
  have hc := RecoveryProgramStack.copy_eval src work tmp value present
    hsw hst hwt.symm hvp a ht
  have hb : b.stacks work = a.stacks src := by
    simp [b, RecoveryProgramStack.copyState, StackRoutines.copyStacks, hw]
  have hbt : b.stacks tmp = [] := by
    simp [b, RecoveryProgramStack.copyState, StackRoutines.copyStacks, hwt.symm, ht]
  have he := FramedWordEmitter.call_eval work tmp dst value present
    hwt hwd htd hvp (a.stacks src) b.regs b.stacks hb hbt
  have hf : (⟨readRegs b.regs value present none,
      FramedWordEmitter.emittedStacks work tmp dst b.stacks (a.stacks src)⟩ : State r s) =
      framed src dst value present a := by
    apply congrArg₂ StructuredProgram.State.mk
    · exact FramedWordParser.readRegs_overwrite a.regs value present none none
    · funext i
      by_cases hd : i = dst
      · subst i
        simp [framed, FramedWordEmitter.emittedStacks, b,
          RecoveryProgramStack.copyState, StackRoutines.copyStacks, hwd.symm]
      · by_cases hwork : i = work
        · subst i
          simp [framed, FramedWordEmitter.emittedStacks, hwd, hwt, hw]
        · by_cases htmp : i = tmp
          · subst i
            simp [framed, FramedWordEmitter.emittedStacks, htd, ht]
          · simp [framed, FramedWordEmitter.emittedStacks, b,
              RecoveryProgramStack.copyState, StackRoutines.copyStacks, hd, hwork, htmp]
  rw [hf] at he
  have h := hc.seq he
  change Eval (frameCopy src work tmp dst value present) _ a _ at h
  convert h using 1 <;> omega

theorem framed_stack {src dst : Fin s} {value present : Fin r}
    (a : State r s) (i : Fin s) (hi : i ≠ dst) :
    (framed src dst value present a).stacks i = a.stacks i := by
  simp [framed, hi]

/-- Ports zero through four hold the five immutable fields; ports five,
six and seven are the copy work stack, temporary stack and context output. -/
def command (port : Fin 8 → Fin s) (value present : Fin r) : Cmd r s :=
  .seq (frameCopy (port 4) (port 5) (port 6) (port 7) value present)
    (.seq (frameCopy (port 3) (port 5) (port 6) (port 7) value present)
      (.seq (frameCopy (port 2) (port 5) (port 6) (port 7) value present)
        (.seq (frameCopy (port 1) (port 5) (port 6) (port 7) value present)
          (frameCopy (port 0) (port 5) (port 6) (port 7) value present))))

def context (port : Fin 8 → Fin s) (a : State r s) : List Bool :=
  FramedWordParser.wire (a.stacks (port 0)) ++
  FramedWordParser.wire (a.stacks (port 1)) ++
  FramedWordParser.wire (a.stacks (port 2)) ++
  FramedWordParser.wire (a.stacks (port 3)) ++
  FramedWordParser.wire (a.stacks (port 4))

def totalFieldBits (port : Fin 8 → Fin s) (a : State r s) : ℕ :=
  (a.stacks (port 0)).length + (a.stacks (port 1)).length +
  (a.stacks (port 2)).length + (a.stacks (port 3)).length +
  (a.stacks (port 4)).length

def final (port : Fin 8 → Fin s) (value present : Fin r) (a : State r s) : State r s :=
  ⟨readRegs a.regs value present none,
    Function.update a.stacks (port 7) (context port a ++ a.stacks (port 7))⟩

theorem context_length (port : Fin 8 → Fin s) (a : State r s) :
    (context port a).length = 2 * totalFieldBits port a + 5 := by
  simp only [context, totalFieldBits, List.length_append, FramedWordParser.wire_length]
  omega

/-- A single fixed program writes the complete context while preserving all
five source fields and restoring both temporary stacks to empty. -/
theorem command_eval (port : Fin 8 → Fin s) (hinj : Function.Injective port)
    (value present : Fin r) (hvp : value ≠ present) (a : State r s)
    (hw : a.stacks (port 5) = []) (ht : a.stacks (port 6) = []) :
    Eval (command port value present) (14 * totalFieldBits port a + 55)
      a (final port value present a) := by
  have hne {i j : Fin 8} (h : i ≠ j) : port i ≠ port j := fun he => h (hinj he)
  let a₁ := framed (port 4) (port 7) value present a
  let a₂ := framed (port 3) (port 7) value present a₁
  let a₃ := framed (port 2) (port 7) value present a₂
  let a₄ := framed (port 1) (port 7) value present a₃
  let a₅ := framed (port 0) (port 7) value present a₄
  have h₁ := frameCopy_eval (port 4) (port 5) (port 6) (port 7) value present
    (hne (by decide)) (hne (by decide)) (hne (by decide)) (hne (by decide))
    (hne (by decide)) (hne (by decide)) hvp a hw ht
  have hw₁ : a₁.stacks (port 5) = [] := by simp [a₁, framed, hinj.eq_iff, hw]
  have ht₁ : a₁.stacks (port 6) = [] := by simp [a₁, framed, hinj.eq_iff, ht]
  have h₂ := frameCopy_eval (port 3) (port 5) (port 6) (port 7) value present
    (hne (by decide)) (hne (by decide)) (hne (by decide)) (hne (by decide))
    (hne (by decide)) (hne (by decide)) hvp a₁ hw₁ ht₁
  have hw₂ : a₂.stacks (port 5) = [] := by simp [a₂, framed, hinj.eq_iff, hw₁]
  have ht₂ : a₂.stacks (port 6) = [] := by simp [a₂, framed, hinj.eq_iff, ht₁]
  have h₃ := frameCopy_eval (port 2) (port 5) (port 6) (port 7) value present
    (hne (by decide)) (hne (by decide)) (hne (by decide)) (hne (by decide))
    (hne (by decide)) (hne (by decide)) hvp a₂ hw₂ ht₂
  have hw₃ : a₃.stacks (port 5) = [] := by simp [a₃, framed, hinj.eq_iff, hw₂]
  have ht₃ : a₃.stacks (port 6) = [] := by simp [a₃, framed, hinj.eq_iff, ht₂]
  have h₄ := frameCopy_eval (port 1) (port 5) (port 6) (port 7) value present
    (hne (by decide)) (hne (by decide)) (hne (by decide)) (hne (by decide))
    (hne (by decide)) (hne (by decide)) hvp a₃ hw₃ ht₃
  have hw₄ : a₄.stacks (port 5) = [] := by simp [a₄, framed, hinj.eq_iff, hw₃]
  have ht₄ : a₄.stacks (port 6) = [] := by simp [a₄, framed, hinj.eq_iff, ht₃]
  have h₅ := frameCopy_eval (port 0) (port 5) (port 6) (port 7) value present
    (hne (by decide)) (hne (by decide)) (hne (by decide)) (hne (by decide))
    (hne (by decide)) (hne (by decide)) hvp a₄ hw₄ ht₄
  have hf : a₅ = final port value present a := by
    apply congrArg₂ StructuredProgram.State.mk
    · simp only [a₅, a₄, a₃, a₂, a₁, framed, final,
        FramedWordParser.readRegs_overwrite]
    · funext i
      by_cases hi : i = port 7
      · subst i
        simp [a₅, a₄, a₃, a₂, a₁, framed, final, context,
          hinj.eq_iff, List.append_assoc]
      · simp [a₅, a₄, a₃, a₂, a₁, framed, final, hi]
  have h := h₁.seq (h₂.seq (h₃.seq (h₄.seq h₅)))
  change Eval (command port value present) _ a a₅ at h
  rw [hf] at h
  convert h using 1
  simp only [totalFieldBits, a₄, a₃, a₂, a₁, framed]
  simp [hinj.eq_iff]
  omega

theorem final_preserves (port : Fin 8 → Fin s) (value present : Fin r)
    (a : State r s) (i : Fin s) (hi : i ≠ port 7) :
    (final port value present a).stacks i = a.stacks i := by
  simp [final, hi]

/-- The deletion controller receives one frame containing the complete
immutable context, followed by the raw candidate-membership mask. -/
def recoveryInput (port : Fin 5 → Fin s) (value present : Fin r) : Cmd r s :=
  .seq (RecoveryProgramStack.copy (port 1) (port 4) (port 3) value present)
    (frameCopy (port 0) (port 2) (port 3) (port 4) value present)

def recoveryInputState (port : Fin 5 → Fin s) (value present : Fin r)
    (a : State r s) : State r s :=
  ⟨readRegs a.regs value present none,
    Function.update a.stacks (port 4)
      (FramedWordParser.wire (a.stacks (port 0)) ++
        a.stacks (port 1) ++ a.stacks (port 4))⟩

theorem recoveryInput_eval (port : Fin 5 → Fin s) (hinj : Function.Injective port)
    (value present : Fin r) (hvp : value ≠ present) (a : State r s)
    (hw : a.stacks (port 2) = []) (ht : a.stacks (port 3) = []) :
    Eval (recoveryInput port value present)
      (14 * (a.stacks (port 0)).length + 7 * (a.stacks (port 1)).length + 16)
      a (recoveryInputState port value present a) := by
  have hne {i j : Fin 5} (h : i ≠ j) : port i ≠ port j := fun he => h (hinj he)
  let b := RecoveryProgramStack.copyState (port 1) (port 4) value present a
  have hc := RecoveryProgramStack.copy_eval (port 1) (port 4) (port 3) value present
    (hne (by decide)) (hne (by decide)) (hne (by decide)) hvp a ht
  have hbw : b.stacks (port 2) = [] := by
    simp [b, RecoveryProgramStack.copyState, StackRoutines.copyStacks, hinj.eq_iff, hw]
  have hbt : b.stacks (port 3) = [] := by
    simp [b, RecoveryProgramStack.copyState, StackRoutines.copyStacks, hinj.eq_iff, ht]
  have hf := frameCopy_eval (port 0) (port 2) (port 3) (port 4) value present
    (hne (by decide)) (hne (by decide)) (hne (by decide)) (hne (by decide))
    (hne (by decide)) (hne (by decide)) hvp b hbw hbt
  have he : framed (port 0) (port 4) value present b =
      recoveryInputState port value present a := by
    apply congrArg₂ StructuredProgram.State.mk
    · exact FramedWordParser.readRegs_overwrite a.regs value present none none
    · funext i
      by_cases hi : i = port 4
      · subst i
        simp [framed, recoveryInputState, b, RecoveryProgramStack.copyState,
          StackRoutines.copyStacks, hinj.eq_iff, List.append_assoc]
      · simp [framed, recoveryInputState, b, RecoveryProgramStack.copyState,
          StackRoutines.copyStacks, hi]
  rw [he] at hf
  have h := hc.seq hf
  change Eval (recoveryInput port value present) _ a _ at h
  convert h using 1
  simp [b, RecoveryProgramStack.copyState, StackRoutines.copyStacks, hinj.eq_iff]
  omega

end Sudoku.CanonicalContextProgram
