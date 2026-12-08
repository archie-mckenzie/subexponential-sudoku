import Sudoku.CanonicalContextProgram
import Sudoku.CanonicalTargetDriver
import Sudoku.CanonicalDPRecoverySource
import Sudoku.MeasuredWordCall

/-!
# The concrete recovery branch of one canonical-target callback

The optimum word returned by the first DP query becomes the immutable
budget of the executing deletion controller. This fixed branch constructs
that context, runs the concrete weighted-DP recovery program, copies its
full returned mask, emits its record, and erases its temporary workspace.
No decision-machine or callback execution is assumed by the execution theorem.
-/

namespace Sudoku.CanonicalRecoverQuery

open OAI.Algorithms.SubexponentialSAT
open BitProgram StructuredCalls

abbrev Word := List Bool
abbrev Records := List Word
abbrev Family := List (Word × Word)
abbrev Data := State 32 64
abbrev Code := Cmd 32 64
abbrev queryProgram := SmallCoverDPQueryProgram.program
abbrev recoveryProgram := RecoveryProgramEntry.program queryProgram

def register : Fin 24 → Fin 32 := Fin.castAdd 8
def stack : Fin 43 → Fin 64 := Fin.castAdd 21

theorem register_injective : Function.Injective register := by
  intro i j h
  exact Fin.ext (congrArg (fun k : Fin 32 => k.val) h)

theorem stack_injective : Function.Injective stack := by
  intro i j h
  exact Fin.ext (congrArg (fun k : Fin 64 => k.val) h)

theorem register_ne_high (i : Fin 24) (j : Fin 32) (hj : 24 ≤ j.val) : register i ≠ j := by
  intro h
  have he := congrArg Fin.val h
  change i.val = j.val at he
  omega

theorem stack_ne_high (i : Fin 43) (j : Fin 64) (hj : 43 ≤ j.val) : stack i ≠ j := by
  intro h
  have he := congrArg Fin.val h
  change i.val = j.val at he
  omega

theorem outside_register (j : Fin 32) (hj : 24 ≤ j.val) : ¬ ∃ i, register i = j := by
  rintro ⟨i, hi⟩
  exact register_ne_high i j hj hi

theorem outside_stack (j : Fin 64) (hj : 43 ≤ j.val) : ¬ ∃ i, stack i = j := by
  rintro ⟨i, hi⟩
  exact stack_ne_high i j hj hi

def contextPorts : Fin 8 → Fin 64 := ![45,50,46,53,48,55,56,51]
def inputPorts : Fin 5 → Fin 64 := ![51,47,55,56,36]

theorem contextPorts_injective : Function.Injective contextPorts := by decide
theorem inputPorts_injective : Function.Injective inputPorts := by decide

def emitPorts : RecordPrograms.Ports 32 64 :=
  ⟨27,28,31,57,58,by decide,by decide,by decide,by decide⟩

abbrev makeContext : Code := CanonicalContextProgram.command contextPorts 27 28
abbrev makeInput : Code := CanonicalContextProgram.recoveryInput inputPorts 27 28
abbrev callRecovery : Code := MeasuredWordCall.command recoveryProgram register stack 27 28 57 56
abbrev popStatus : Code := .base (.atom (.pop 57 30 28))
abbrev emit : Code := CanonicalTargetDriver.emit emitPorts
abbrev cleanup : Code := CallWorkspace.clearMany 27 28 [51,53,50]

def command : Code := .seq makeContext (.seq makeInput (.seq callRecovery
  (.seq popStatus (.seq emit cleanup))))

def popped (a : Data) : Data := (StructuredProgram.Atom.pop 57 30 28).eval a

theorem popStatus_eval (a : Data) : Eval popStatus 1 a (popped a) := .base (.atom _ _)

theorem popped_stacks (a : Data) :
    (popped a).stacks = Function.update a.stacks 57 (a.stacks 57).tail := rfl

theorem popped_register_frame (a : Data) (j : Fin 32) (hj30 : j ≠ 30) (hj28 : j ≠ 28) :
    (popped a).regs j = a.regs j :=
  StackRoutines.readRegs_frame a.regs 30 28 j (a.stacks 57).head? hj30 hj28

theorem emitted_stacks (a : Data) :
    (CanonicalTargetDriver.emitted emitPorts a).stacks =
      Function.update (Function.update a.stacks 57 []) 58
        (Subexp.TupleProgram.prependRecord (a.stacks 57).reverse (a.stacks 58)) := by
  funext i
  by_cases hi57 : i = 57
  · subst i
    exact CanonicalTargetDriver.emitted_consumes emitPorts a
  · by_cases hi58 : i = 58
    · subst i
      exact CanonicalTargetDriver.emitted_payload emitPorts a
    · simp [CanonicalTargetDriver.emitted, emitPorts, Subexp.TupleProgram.pushedState,
        Subexp.TupleProgram.escapedState, hi57, hi58]

theorem emitted_register_frame (a : Data) (j : Fin 32) (hj27 : j ≠ 27) (hj28 : j ≠ 28) :
    (CanonicalTargetDriver.emitted emitPorts a).regs j = a.regs j := by
  simp [CanonicalTargetDriver.emitted, emitPorts, Subexp.TupleProgram.pushedState,
    Subexp.TupleProgram.escapedState, readRegs, hj27, hj28]

/-- The source bank and the four temporary caller ports begin empty. The
target and optimum are supplied on their stable caller ports50 and53. -/
structure Ready (a : Data) : Prop where
  regs : ∀ i : Fin 24, a.regs (register i) = false
  work : ∀ i : Fin 43, a.stacks (stack i) = []
  scratch : ∀ i ∈ ([51,55,56,57] : List (Fin 64)), a.stacks i = []

def finalStacks (a : Data) (mask : Word) : Fin 64 → Word :=
  Function.update (Function.update (Function.update a.stacks 50 []) 53 []) 58
    (Subexp.TupleProgram.prependRecord mask.reverse (a.stacks 58))

@[simp] theorem finalStacks_target (a : Data) (mask : Word) : finalStacks a mask 50 = [] := by
  simp [finalStacks]

@[simp] theorem finalStacks_budget (a : Data) (mask : Word) : finalStacks a mask 53 = [] := by
  simp [finalStacks]

@[simp] theorem finalStacks_output (a : Data) (mask : Word) :
    finalStacks a mask 58 = Subexp.TupleProgram.prependRecord mask.reverse (a.stacks 58) := by
  simp [finalStacks]

theorem finalStacks_frame (a : Data) (mask : Word) (j : Fin 64)
    (hj50 : j ≠ 50) (hj53 : j ≠ 53) (hj58 : j ≠ 58) :
    finalStacks a mask j = a.stacks j := by
  simp [finalStacks, hj50, hj53, hj58]

def fieldLength (sentinel : Word) (masks : Records) (target : Word)
    (family : Family) (bits : Word) : ℕ :=
  (Encoding.encodeList id masks).length + target.length +
    (Subexp.SelectorProgram.rawRecords family).length + bits.length + sentinel.length

def sourceAllowance (sentinel : Word) (masks : Records) (target : Word)
    (family : Family) (bits : Word) (K W : ℕ) : ℕ :=
  RecoveryProgramEntry.sourceBound queryProgram
    (CanonicalDPRecoverySource.context sentinel masks target family bits) family.length
    (SmallCoverDPQueryRuntime.uniformBudget family.length masks.length K W) + 1

def budget (sentinel : Word) (masks : Records) (target : Word)
    (family : Family) (bits : Word) (K W : ℕ) : ℕ :=
  1000 * (sourceAllowance sentinel masks target family bits K W +
    fieldLength sentinel masks target family bits + family.length + 1)

private theorem wire_eq_frame (word : Word) : FramedWordParser.wire word = Encoding.frame word := by
  induction word with
  | nil => rfl
  | cons bit rest ih => simp only [FramedWordParser.wire, Encoding.frame_cons, ih]

/-- The source contract of recovery is discharged by the concrete weighted
DP program. The returned record is exactly the controller's recovered mask;
the source bank is empty before control returns to the target iterator. -/
theorem command_eval (sentinel : Word) (masks : Records) (target : Word)
    (family : Family) (selection bits : Word) (K W : ℕ)
    (hm : ∀ mask ∈ masks, mask.length ≤ K)
    (hcompatible : SmallCoverDPFamilyExecution.Compatible masks target family)
    (hselection : selection.length = family.length) (htarget : target ∈ masks)
    (hs : sentinel.length ≤ W) (hbits : bits.length ≤ W)
    (hw : ∀ pair ∈ family, pair.2.length ≤ W)
    (hlookup : (SmallCoverDPQueryProgram.finalTable sentinel masks target family selection).lookup
      target = some bits)
    (a : Data) (ha : Ready a)
    (h45 : a.stacks 45 = Encoding.encodeList id masks)
    (h46 : a.stacks 46 = Subexp.SelectorProgram.rawRecords family)
    (h47 : a.stacks 47 = selection) (h48 : a.stacks 48 = sentinel)
    (h50 : a.stacks 50 = target) (h53 : a.stacks 53 = bits) :
    ∃ n b, Eval command n a b ∧ n ≤ budget sentinel masks target family bits K W ∧
      b.stacks = finalStacks a
        (RecoveryProgramSemantics.run (CanonicalDPRecoverySource.backend sentinel masks target
          family bits) [] selection) ∧
      (∀ i : Fin 24, b.regs (register i) = false) ∧
      (∀ j ∈ ([24,25,26] : List (Fin 32)), b.regs j = a.regs j) := by
  let ctx := CanonicalDPRecoverySource.context sentinel masks target family bits
  let recovered := RecoveryProgramSemantics.run
    (CanonicalDPRecoverySource.backend sentinel masks target family bits) [] selection
  have h51 := ha.scratch 51 (by simp)
  have h55 := ha.scratch 55 (by simp)
  have h56 := ha.scratch 56 (by simp)
  have h57 := ha.scratch 57 (by simp)
  have hctx : CanonicalContextProgram.context contextPorts a = ctx := by
    simp [CanonicalContextProgram.context, contextPorts, h45, h46, h48, h50, h53,
      wire_eq_frame, ctx, CanonicalDPRecoverySource.context, SmallCoverDPQueryEntry.context,
      List.append_assoc]
  have hL : CanonicalContextProgram.totalFieldBits contextPorts a =
      fieldLength sentinel masks target family bits := by
    simp [CanonicalContextProgram.totalFieldBits, contextPorts, fieldLength,
      h45, h46, h48, h50, h53]
  have hctxLen : ctx.length = 2 * fieldLength sentinel masks target family bits + 5 := by
    simpa only [hctx, hL] using CanonicalContextProgram.context_length contextPorts a
  let a₁ := CanonicalContextProgram.final contextPorts 27 28 a
  let a₂ := CanonicalContextProgram.recoveryInputState inputPorts 27 28 a₁
  have h₁ := CanonicalContextProgram.command_eval contextPorts contextPorts_injective
    27 28 (by decide) a h55 h56
  have ha₁ : a₁.stacks = Function.update a.stacks 51 ctx := by
    change Function.update a.stacks 51
      (CanonicalContextProgram.context contextPorts a ++ a.stacks 51) = _
    rw [hctx, h51, List.append_nil]
  have ha₁55 : a₁.stacks 55 = [] := by simp [ha₁, h55]
  have ha₁56 : a₁.stacks 56 = [] := by simp [ha₁, h56]
  have h₂ := CanonicalContextProgram.recoveryInput_eval inputPorts inputPorts_injective
    27 28 (by decide) a₁ ha₁55 ha₁56
  have hinputPort : stack recoveryProgram.inputStack = (36 : Fin 64) := rfl
  have ha36 : a.stacks 36 = [] := by simpa only [hinputPort] using ha.work recoveryProgram.inputStack
  have ha₂ : a₂.stacks = Function.update (Function.update a.stacks 51 ctx) 36
      (RecoveryProgramEntry.inputWord ctx selection) := by
    simp [a₂, CanonicalContextProgram.recoveryInputState, inputPorts, ha₁, h47, ha36,
      RecoveryProgramEntry.inputWord]
  have ha₂Regs (i : Fin 24) : a₂.regs (register i) = false := by
    have hn27 := register_ne_high i 27 (by decide)
    have hn28 := register_ne_high i 28 (by decide)
    simpa [a₂, a₁, CanonicalContextProgram.recoveryInputState, CanonicalContextProgram.final,
      readRegs, hn27, hn28] using ha.regs i
  have ha₂Bank (i : Fin 43) : a₂.stacks (stack i) =
      if i = recoveryProgram.inputStack then RecoveryProgramEntry.inputWord ctx selection else [] := by
    by_cases hi : i = recoveryProgram.inputStack
    · subst i
      simp [ha₂, hinputPort]
    · have hi36 : stack i ≠ 36 := by
        rw [← hinputPort]
        exact fun h => hi (stack_injective h)
      have hi51 := stack_ne_high i 51 (by decide)
      simp [ha₂, hi36, hi51, hi, ha.work i]
  have ha₂56 : a₂.stacks 56 = [] := by simp [ha₂, h56]
  have ha₂57 : a₂.stacks 57 = [] := by simp [ha₂, h57]
  obtain ⟨t, sourceFinal, hsource, ht, hsourceOut, hrecLen⟩ :=
    CanonicalDPRecoverySource.recovery_source_trace_at_optimum sentinel masks target family
      selection bits K W hm hcompatible hselection htarget hs hbits hw hlookup
  obtain ⟨nc, c, hc, hnc, hcr, hcs, hcout, hcframe, hcregs⟩ :=
    MeasuredWordCall.execute_from_state recoveryProgram register stack 27 28 57 56 a₂
      register_injective stack_injective (outside_stack 57 (by decide))
      (outside_stack 56 (by decide)) (by decide) (by decide) ha₂56 ha₂Regs ha₂Bank hsource
  have hout : c.stacks 57 = true :: recovered := by
    rw [hcout, ha₂57, List.append_nil]
    exact hsourceOut
  have hcstacks : c.stacks = Function.update (Function.update a.stacks 51 ctx) 57
      (true :: recovered) := by
    funext j
    by_cases hj : j.val < 43
    · let i : Fin 43 := ⟨j.val, hj⟩
      have he : stack i = j := Fin.ext rfl
      rw [← he, hcs i]
      simp [stack_ne_high i 51 (by decide), stack_ne_high i 57 (by decide), ha.work i]
    · have high : 43 ≤ j.val := by omega
      by_cases h57j : j = 57
      · subst j
        simpa using hout
      · have h36j : j ≠ 36 := by intro h; subst j; norm_num at high
        rw [hcframe j (outside_stack j high) h57j, ha₂]
        simp [h57j, h36j]
  have hcReg (j : Fin 32) (hj : 24 ≤ j.val) (hj27 : j ≠ 27) (hj28 : j ≠ 28) :
      c.regs j = a.regs j := by
    rw [hcregs j (outside_register j hj) hj27 hj28]
    simp [a₂, a₁, CanonicalContextProgram.recoveryInputState, CanonicalContextProgram.final,
      readRegs, hj27, hj28]
  let d := popped c
  let e := CanonicalTargetDriver.emitted emitPorts d
  let b := CallWorkspace.clearedMany 27 28 [51,53,50] e
  have hd : d.stacks = Function.update c.stacks 57 recovered := by
    simp only [d, popped_stacks, hout, List.tail_cons]
  have hd57 : d.stacks 57 = recovered := by simp [hd]
  have he : e.stacks = Function.update (Function.update a.stacks 51 ctx) 58
      (Subexp.TupleProgram.prependRecord recovered.reverse (a.stacks 58)) := by
    dsimp only [e]
    rw [emitted_stacks, hd, hcstacks]
    funext j
    by_cases hj57 : j = 57
    · subst j
      simp [h57]
    · by_cases hj58 : j = 58
      · subst j
        simp
      · simp [hj57, hj58]
  have hcleanup : CallWorkspace.clearTime 27 28 [51,53,50] e =
      2 * ctx.length + 2 * bits.length + 2 * target.length + 9 := by
    simp [CallWorkspace.clearTime, CallWorkspace.clearedOne, StackRoutines.clearStacks,
      he, h50, h53]
    omega
  have hEmit := CanonicalTargetDriver.emit_eval emitPorts d
  have hCleanup := CallWorkspace.clearMany_eval 27 28 [51,53,50] e
  have hrun := h₁.seq (h₂.seq (hc.seq ((popStatus_eval c).seq (hEmit.seq hCleanup))))
  let n := (14 * CanonicalContextProgram.totalFieldBits contextPorts a + 55) +
    ((14 * (a₁.stacks 51).length + 7 * (a₁.stacks 47).length + 16) +
      (nc + (1 + ((5 * recovered.length + 7) +
        (2 * ctx.length + 2 * bits.length + 2 * target.length + 9)))))
  have hrun' : Eval command n a b := by
    simpa only [command, makeContext, makeInput, callRecovery, emit, cleanup,
      inputPorts, emitPorts, Matrix.cons_val_zero, Matrix.cons_val_one,
      hd57, hcleanup, n] using hrun
  refine ⟨n, b, hrun', ?_, ?_, ?_, ?_⟩
  · have hrecLength : recovered.length = family.length := hrecLen
    have hinputLen : (RecoveryProgramEntry.inputWord ctx selection).length =
        2 * ctx.length + 1 + family.length := by
      simp [RecoveryProgramEntry.inputWord, FramedWordParser.wire_length, hselection]
    have ht' : t ≤ sourceAllowance sentinel masks target family bits K W := ht
    have hn' : nc ≤ 10 * sourceAllowance sentinel masks target family bits K W +
        9 * (2 * ctx.length + 1 + family.length) + 158 := by
      rw [hinputLen] at hnc
      omega
    have hfields : bits.length + target.length ≤ fieldLength sentinel masks target family bits := by
      unfold fieldLength
      omega
    dsimp only [n]
    rw [hL, ha₁, Function.update_self, Function.update_of_ne (by decide : (47 : Fin 64) ≠ 51),
      h47, hselection, hrecLength]
    unfold budget
    omega
  · funext j
    simp only [b, CallWorkspace.clearedMany_stack, he, finalStacks]
    by_cases hj50 : j = 50 <;> by_cases hj53 : j = 53 <;>
      by_cases hj51 : j = 51 <;> by_cases hj58 : j = 58 <;>
      simp [hj50, hj53, hj51, hj58, h51, recovered]
  · intro i
    have hn27 := register_ne_high i 27 (by decide)
    have hn28 := register_ne_high i 28 (by decide)
    have hn30 := register_ne_high i 30 (by decide)
    rw [CallWorkspace.clearedMany_register 27 28 [51,53,50] e (register i) hn27 hn28,
      emitted_register_frame d (register i) hn27 hn28,
      popped_register_frame c (register i) hn30 hn28]
    exact hcr i
  · intro j hj
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl | rfl <;>
      rw [CallWorkspace.clearedMany_register 27 28 [51,53,50] e _ (by decide) (by decide),
        emitted_register_frame d _ (by decide) (by decide),
        popped_register_frame c _ (by decide) (by decide)] <;>
      exact hcReg _ (by decide) (by decide) (by decide)

end Sudoku.CanonicalRecoverQuery
