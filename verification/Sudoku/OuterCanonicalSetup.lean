import Sudoku.OuterPreprocessingPorts
import Sudoku.CanonicalFamilyProgram
import OAI.Algorithms.SubexponentialSAT.BitProgramSpace

/-!
# Paid setup of the canonical-family machine

Seven preserving copies initialize the fixed low machine bank from retained
outer preprocessing fields. A final two-instruction push seeds the empty
encoded output record list. The unary threshold word is copied verbatim.
-/

namespace Sudoku.OuterCanonicalSetup

open OAI.Algorithms.SubexponentialSAT BitProgram StructuredCalls
open OuterPreprocessingPorts
open scoped BigOperators

def Ready (a : Data) : Prop := CoreEmpty a ∧ a.stacks Port.temporary = []

abbrev command : Code :=
  .seq (copy 136 43)
    (.seq (copy 136 45)
      (.seq (copy 132 46)
        (.seq (copy 133 47)
          (.seq (copy 138 48)
            (.seq (copy 139 49)
              (.seq (copy 87 59) (RecoveryProgramStack.pushFalse 58 Reg.value)))))))

private def stage1 (a : Data) : Data :=
  RecoveryProgramStack.copyState 136 43 Reg.value Reg.present a
private def stage2 (a : Data) : Data :=
  RecoveryProgramStack.copyState 136 45 Reg.value Reg.present (stage1 a)
private def stage3 (a : Data) : Data :=
  RecoveryProgramStack.copyState 132 46 Reg.value Reg.present (stage2 a)
private def stage4 (a : Data) : Data :=
  RecoveryProgramStack.copyState 133 47 Reg.value Reg.present (stage3 a)
private def stage5 (a : Data) : Data :=
  RecoveryProgramStack.copyState 138 48 Reg.value Reg.present (stage4 a)
private def stage6 (a : Data) : Data :=
  RecoveryProgramStack.copyState 139 49 Reg.value Reg.present (stage5 a)
private def stage7 (a : Data) : Data :=
  RecoveryProgramStack.copyState 87 59 Reg.value Reg.present (stage6 a)

/-- The endpoint is constructed from the actual seven copy operations. -/
def prepared (a : Data) : Data :=
  RecoveryProgramStack.pushFalseState 58 Reg.value (stage7 a)

def fieldBits (a : Data) : ℕ :=
  2 * (a.stacks 136).length + (a.stacks 132).length + (a.stacks 133).length +
    (a.stacks 138).length + (a.stacks 139).length + (a.stacks 87).length

def cost (a : Data) : ℕ := 7 * fieldBits a + 37

/-- All copied bits, source-preservation work, empty tests and the final
output terminator are included in this exact source-instruction count. -/
theorem command_eval (a : Data) (ha : Ready a) :
    Eval command (cost a) a (prepared a) := by
  have h1 := RecoveryProgramStack.copy_eval (136 : Fin 160) 43 135
    (36 : Fin 40) 37 (by decide) (by decide) (by decide) (by decide) a ha.2
  have h2 := RecoveryProgramStack.copy_eval (136 : Fin 160) 45 135
    (36 : Fin 40) 37 (by decide) (by decide) (by decide) (by decide) (stage1 a)
    (by simpa [stage1, RecoveryProgramStack.copyState, StackRoutines.copyStacks] using ha.2)
  have h3 := RecoveryProgramStack.copy_eval (132 : Fin 160) 46 135
    (36 : Fin 40) 37 (by decide) (by decide) (by decide) (by decide) (stage2 a)
    (by simpa [stage2, stage1, RecoveryProgramStack.copyState,
      StackRoutines.copyStacks] using ha.2)
  have h4 := RecoveryProgramStack.copy_eval (133 : Fin 160) 47 135
    (36 : Fin 40) 37 (by decide) (by decide) (by decide) (by decide) (stage3 a)
    (by simpa [stage3, stage2, stage1, RecoveryProgramStack.copyState,
      StackRoutines.copyStacks] using ha.2)
  have h5 := RecoveryProgramStack.copy_eval (138 : Fin 160) 48 135
    (36 : Fin 40) 37 (by decide) (by decide) (by decide) (by decide) (stage4 a)
    (by simpa [stage4, stage3, stage2, stage1, RecoveryProgramStack.copyState,
      StackRoutines.copyStacks] using ha.2)
  have h6 := RecoveryProgramStack.copy_eval (139 : Fin 160) 49 135
    (36 : Fin 40) 37 (by decide) (by decide) (by decide) (by decide) (stage5 a)
    (by simpa [stage5, stage4, stage3, stage2, stage1, RecoveryProgramStack.copyState,
      StackRoutines.copyStacks] using ha.2)
  have h7 := RecoveryProgramStack.copy_eval (87 : Fin 160) 59 135
    (36 : Fin 40) 37 (by decide) (by decide) (by decide) (by decide) (stage6 a)
    (by simpa [stage6, stage5, stage4, stage3, stage2, stage1,
      RecoveryProgramStack.copyState, StackRoutines.copyStacks] using ha.2)
  have h8 := RecoveryProgramStack.pushFalse_eval (58 : Fin 160) (36 : Fin 40) (stage7 a)
  have h := h1.seq (h2.seq (h3.seq (h4.seq (h5.seq (h6.seq (h7.seq h8))))))
  change Eval command _ a (prepared a) at h
  convert h using 1
  simp [cost, fieldBits, stage6, stage5, stage4, stage3, stage2, stage1,
    RecoveryProgramStack.copyState, StackRoutines.copyStacks]
  omega

private theorem empty_core_stack (a : Data) (ha : CoreEmpty a)
    (i : Fin 160) (hi : i.val < 64) : a.stacks i = [] := by
  have he : «stacks» (by decide) (⟨i.val, hi⟩ : Fin 64) = i := Fin.ext rfl
  simpa only [he] using ha.1 (⟨i.val, hi⟩ : Fin 64)

theorem prepared_stacks (a : Data) (ha : CoreEmpty a) (i : Fin 160) :
    (prepared a).stacks i =
      if i = 58 then [false] else if i = 59 then a.stacks 87 else
      if i = 49 then a.stacks 139 else if i = 48 then a.stacks 138 else
      if i = 47 then a.stacks 133 else if i = 46 then a.stacks 132 else
      if i = 45 then a.stacks 136 else if i = 43 then a.stacks 136 else a.stacks i := by
  have h43 := empty_core_stack a ha 43 (by decide)
  have h45 := empty_core_stack a ha 45 (by decide)
  have h46 := empty_core_stack a ha 46 (by decide)
  have h47 := empty_core_stack a ha 47 (by decide)
  have h48 := empty_core_stack a ha 48 (by decide)
  have h49 := empty_core_stack a ha 49 (by decide)
  have h58 := empty_core_stack a ha 58 (by decide)
  have h59 := empty_core_stack a ha 59 (by decide)
  simp [prepared, stage7, stage6, stage5, stage4, stage3, stage2, stage1,
    RecoveryProgramStack.pushFalseState, RecoveryProgramStack.copyState,
    StackRoutines.copyStacks, h43, h45, h46, h47, h48, h49, h58, h59,
    Function.update_apply]

theorem prepared_regs (a : Data) :
    (prepared a).regs = readRegs a.regs Reg.value Reg.present none := by
  funext i
  by_cases hv : i = Reg.value <;> by_cases hp : i = Reg.present <;>
    simp [prepared, stage7, stage6, stage5, stage4, stage3, stage2, stage1,
      RecoveryProgramStack.pushFalseState, RecoveryProgramStack.copyState, readRegs,
      hv, hp, Reg.value, Reg.present]

/-- All retained outer fields, including the preserving-copy temporary,
are unchanged by initialization of the low machine bank. -/
theorem prepared_outside (a : Data) (i : Fin 160) (hi : 64 ≤ i.val) :
    (prepared a).stacks i = a.stacks i := by
  have hne : ∀ j : Fin 160, j.val < 64 → i ≠ j := by
    intro j hj he
    subst i
    omega
  simp [prepared, stage7, stage6, stage5, stage4, stage3, stage2, stage1,
    RecoveryProgramStack.pushFalseState, RecoveryProgramStack.copyState,
    StackRoutines.copyStacks, hne 43 (by decide), hne 45 (by decide),
    hne 46 (by decide), hne 47 (by decide), hne 48 (by decide),
    hne 49 (by decide), hne 58 (by decide), hne 59 (by decide)]

theorem prepared_temporary (a : Data) (ha : Ready a) :
    (prepared a).stacks Port.temporary = [] :=
  (prepared_outside a Port.temporary (by decide)).trans ha.2

theorem prepared_register_frame (a : Data) (i : Fin 40)
    (hv : i ≠ Reg.value) (hp : i ≠ Reg.present) :
    (prepared a).regs i = a.regs i := by
  rw [prepared_regs]
  simp [readRegs, hv, hp]

/-- Projection to the exact finite register and stack bank of the callback. -/
def core (a : Data) : State 32 64 :=
  projectState (registers (by decide)) («stacks» (by decide)) a

/-- The source machine's base state is made directly from retained raw
fields. Its iterator input is filled separately by `inputState`. -/
def base (a : Data) : State 32 64 :=
  ⟨fun _ => false,
    fun i => if i = 45 then a.stacks 136 else if i = 46 then a.stacks 132 else
      if i = 47 then a.stacks 133 else if i = 48 then a.stacks 138 else
      if i = 49 then a.stacks 139 else if i = 58 then [false] else
      if i = 59 then a.stacks 87 else []⟩

theorem base_invariant (masks : List Word) (family : List (Word × Word)) (a : Data)
    (hstates : a.stacks 136 = ProgramEncoding.encodeRecords masks)
    (hfamily : a.stacks 132 = Subexp.SelectorProgram.rawRecords family) :
    CanonicalRecoveryCallback.Invariant (a.stacks 138) masks family
      (a.stacks 133) (a.stacks 139) (base a) := by
  constructor
  · intro i _
    rfl
  · intro i hi
    have hne : ∀ j : Fin 64, 43 ≤ j.val → i ≠ j := by
      intro j hj he
      subst i
      omega
    simp [base, hne 45 (by decide), hne 46 (by decide), hne 47 (by decide),
      hne 48 (by decide), hne 49 (by decide), hne 58 (by decide), hne 59 (by decide)]
  · intro i hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [base]
  · simpa [base] using hstates
  · simpa [base] using hfamily
  · simp [base]
  · simp [base]
  · simp [base]

@[simp] theorem base_output (a : Data) :
    (base a).stacks 58 = ProgramEncoding.encodeRecords [] := rfl

@[simp] theorem base_limit (a : Data) : (base a).stacks 59 = a.stacks 87 := rfl

/-- The physically copied machine bank is exactly its required initial
state, including the empty parser payload and encoded empty output list. -/
theorem core_prepared (a : Data) (ha : CoreEmpty a) (masks : List Word)
    (hstates : a.stacks 136 = ProgramEncoding.encodeRecords masks) :
    core (prepared a) = CanonicalFamilyProgram.inputState (base a) masks := by
  apply congrArg₂ StructuredProgram.State.mk
  · funext i
    have hv : registers (by decide) i ≠ Reg.value := by
      intro he
      have hv := congrArg Fin.val he
      change i.val = 36 at hv
      omega
    have hp : registers (by decide) i ≠ Reg.present := by
      intro he
      have hv := congrArg Fin.val he
      change i.val = 37 at hv
      omega
    have hz := ha.2 i
    change (prepared a).regs (registers (by decide) i) = _
    rw [prepared_register_frame a _ hv hp, hz]
    simp [CanonicalFamilyProgram.inputState, RecordPrograms.state,
      CanonicalRecoveryCallback.iteratorPorts, base]
  · funext i
    change (prepared a).stacks («stacks» (by decide) i) = _
    rw [prepared_stacks a ha]
    have hz := ha.1 i
    change a.stacks (⟨i.val, by omega⟩ : Fin 160) = [] at hz
    fin_cases i <;> dsimp only at hz <;>
      simp [CanonicalFamilyProgram.inputState, RecordPrograms.state,
        CanonicalRecoveryCallback.iteratorPorts, base, «stacks», hstates] <;> exact hz

/-- A coarse fixed-bank space bound, sufficient for the paid workspace
capture and cleanup. Every occupied source port is one of the copied fields. -/
theorem core_stackBits_le (a : Data) (ha : CoreEmpty a) :
    stackBits (core (prepared a)).stacks ≤ 64 * (fieldBits a + 1) := by
  have hw : ∀ i : Fin 64, ((core (prepared a)).stacks i).length ≤ fieldBits a + 1 := by
    intro i
    change ((prepared a).stacks («stacks» (by decide) i)).length ≤ _
    rw [prepared_stacks a ha]
    have hz := congrArg List.length (ha.1 i)
    simp only [List.length_nil] at hz
    unfold fieldBits
    split_ifs
    all_goals try simp only [List.length_cons, List.length_nil]
    all_goals first | exact hz.le.trans (Nat.zero_le _) | omega
  calc
    stackBits (core (prepared a)).stacks ≤ ∑ _i : Fin 64, (fieldBits a + 1) :=
      Finset.sum_le_sum (fun i _ => hw i)
    _ = 64 * (fieldBits a + 1) := by simp

end Sudoku.OuterCanonicalSetup
