import Sudoku.SmallCoverDPQueryRuntime
import Sudoku.CanonicalContextProgram
import Sudoku.MeasuredPairCall

/-!
# The first canonical optimum query as a finite caller program

The five immutable fields are physically framed and copied to the concrete
weighted-DP input. Both returned words are copied out before every private
stack and register is reset. The decision word is then consumed into the
caller's finite-branch register. No abstract backend execution is assumed.
-/

namespace Sudoku.CanonicalFirstQuery

open OAI.Algorithms.SubexponentialSAT
open BitProgram StructuredCalls

abbrev Data := State 32 64
abbrev Code := Cmd 32 64

def register : Fin 20 → Fin 32 := Fin.castAdd 12
def stack : Fin 35 → Fin 64 := Fin.castAdd 29

theorem register_injective : Function.Injective register := by
  intro i j h
  exact Fin.ext (congrArg (fun k : Fin 32 => k.val) h)

theorem stack_injective : Function.Injective stack := by
  intro i j h
  exact Fin.ext (congrArg (fun k : Fin 64 => k.val) h)

theorem outside_stack (j : Fin 64) (hj : 35 ≤ j.val) : ¬ ∃ i, stack i = j := by
  rintro ⟨i, hi⟩
  have he := congrArg Fin.val hi
  change i.val = j.val at he
  have := i.isLt
  omega

theorem outside_register (j : Fin 32) (hj : 20 ≤ j.val) : ¬ ∃ i, register i = j := by
  rintro ⟨i, hi⟩
  have he := congrArg Fin.val hi
  change i.val = j.val at he
  have := i.isLt
  omega

def contextPorts : Fin 8 → Fin 64 := ![45,50,46,49,48,55,56,51]
def queryPorts : Fin 6 → Fin 64 := ![51,60,47,0,56,61]

theorem contextPorts_injective : Function.Injective contextPorts := by decide
theorem queryPorts_injective : Function.Injective queryPorts := by decide

abbrev construct : Code := CanonicalContextProgram.command contextPorts 27 28
abbrev prepare : Code := RecoveryProgramStack.initialQuery queryPorts 27 28
abbrev call : Code := MeasuredPairCall.command SmallCoverDPQueryProgram.program
  register stack 0 1 53 54 56 27 28
abbrev clearContext : Code := CallWorkspace.clearOne 51 27 28
abbrev takeDecision : Code := .base (.atom (.pop 54 29 28))
abbrev command : Code := .seq construct (.seq prepare (.seq call (.seq clearContext takeDecision)))

structure Ready (a : Data) : Prop where
  work : ∀ i : Fin 64, i.val < 43 → a.stacks i = []
  regs : ∀ i : Fin 32, i.val < 24 → a.regs i = false
  empty : ∀ i ∈ ([51,53,54,55,56] : List (Fin 64)), a.stacks i = []

structure Fields (sentinel : List Bool) (masks : List (List Bool))
    (target : List Bool) (family : List (List Bool × List Bool))
    (selection budget : List Bool) (a : Data) : Prop where
  states : a.stacks 45 = Encoding.encodeList id masks
  family : a.stacks 46 = Subexp.SelectorProgram.rawRecords family
  selection : a.stacks 47 = selection
  sentinel : a.stacks 48 = sentinel
  budget : a.stacks 49 = budget
  target : a.stacks 50 = target

def fieldLength (sentinel : List Bool) (masks : List (List Bool))
    (target : List Bool) (family : List (List Bool × List Bool)) (budget : List Bool) : ℕ :=
  SmallCoverDPQueryEntry.fieldLength (Encoding.encodeList id masks) target
    (Subexp.SelectorProgram.rawRecords family) budget sentinel

def allowance (sentinel : List Bool) (masks : List (List Bool))
    (target : List Bool) (family : List (List Bool × List Bool))
    (selection budget : List Bool) (K W : ℕ) : ℕ :=
  1000 * (SmallCoverDPQueryRuntime.uniformBudget family.length masks.length K W +
    fieldLength sentinel masks target family budget + selection.length + 1)

def popped (a : Data) : Data := (StructuredProgram.Atom.pop (54 : Fin 64) 29 28).eval a

theorem takeDecision_eval (a : Data) : Eval takeDecision 1 a (popped a) :=
  .base (.atom _ _)

theorem popped_stacks (a : Data) :
    (popped a).stacks = Function.update a.stacks 54 (a.stacks 54).tail := rfl

theorem popped_regs (a : Data) :
    (popped a).regs = readRegs a.regs 29 28 (a.stacks 54).head? := rfl

theorem wire_eq_frame (word : List Bool) : FramedWordParser.wire word = Encoding.frame word := by
  induction word with
  | nil => rfl
  | cons b word ih => simp only [FramedWordParser.wire, Encoding.frame_cons, ih]

theorem context_eq (sentinel : List Bool) (masks : List (List Bool))
    (target : List Bool) (family : List (List Bool × List Bool))
    (selection budget : List Bool) (a : Data)
    (h : Fields sentinel masks target family selection budget a) :
    CanonicalContextProgram.context contextPorts a =
      SmallCoverDPQueryEntry.context (Encoding.encodeList id masks) target
        (Subexp.SelectorProgram.rawRecords family) budget sentinel := by
  simp [CanonicalContextProgram.context, contextPorts, h.states, h.family,
    h.target, h.budget, h.sentinel, wire_eq_frame,
    SmallCoverDPQueryEntry.context, List.append_assoc]

theorem fieldLength_eq (sentinel : List Bool) (masks : List (List Bool))
    (target : List Bool) (family : List (List Bool × List Bool))
    (selection budget : List Bool) (a : Data)
    (h : Fields sentinel masks target family selection budget a) :
    CanonicalContextProgram.totalFieldBits contextPorts a =
      fieldLength sentinel masks target family budget := by
  simp [CanonicalContextProgram.totalFieldBits, contextPorts, h.states, h.family,
    h.target, h.budget, h.sentinel, fieldLength, SmallCoverDPQueryEntry.fieldLength]

/-- The first query uses the concrete fixed DP, including context construction,
input copying, answer capture and complete workspace reset. -/
theorem command_eval (sentinel : List Bool) (masks : List (List Bool))
    (target : List Bool) (family : List (List Bool × List Bool))
    (selection budget : List Bool) (K W : ℕ) (a : Data)
    (hready : Ready a) (hfields : Fields sentinel masks target family selection budget a)
    (hm : ∀ mask ∈ masks, mask.length ≤ K)
    (hcompatible : SmallCoverDPFamilyExecution.Compatible masks target family)
    (hselection : selection.length = family.length) (hTarget : target ∈ masks)
    (hs : sentinel.length ≤ W) (hbudget : budget.length ≤ W)
    (hw : ∀ pair ∈ family, pair.2.length ≤ W) :
    ∃ bits,
      (SmallCoverDPQueryProgram.finalTable sentinel masks target family selection).lookup target =
        some bits ∧ bits.length ≤ W + family.length ∧
      ∃ n b, Eval command n a b ∧
        n ≤ allowance sentinel masks target family selection budget K W ∧
        b.stacks = Function.update a.stacks 53 bits ∧
        b.regs 29 = SmallCoverDPQueryReadout.answer bits budget ∧
        (∀ i : Fin 32, i.val < 24 → b.regs i = false) ∧
        (∀ i : Fin 32, 24 ≤ i.val → i ≠ 27 → i ≠ 28 → i ≠ 29 → b.regs i = a.regs i) := by
  let ctx := SmallCoverDPQueryEntry.context (Encoding.encodeList id masks) target
    (Subexp.SelectorProgram.rawRecords family) budget sentinel
  let L := fieldLength sentinel masks target family budget
  let a₁ := CanonicalContextProgram.final contextPorts 27 28 a
  let a₂ := RecoveryProgramStack.initialQueryState queryPorts 27 28 a₁
  have h51 : a.stacks 51 = [] := hready.empty 51 (by simp)
  have h53 : a.stacks 53 = [] := hready.empty 53 (by simp)
  have h54 : a.stacks 54 = [] := hready.empty 54 (by simp)
  have h55 : a.stacks 55 = [] := hready.empty 55 (by simp)
  have h56 : a.stacks 56 = [] := hready.empty 56 (by simp)
  have h0 : a.stacks 0 = [] := hready.work 0 (by decide)
  have hctx : CanonicalContextProgram.context contextPorts a = ctx :=
    context_eq sentinel masks target family selection budget a hfields
  have hL : CanonicalContextProgram.totalFieldBits contextPorts a = L :=
    fieldLength_eq sentinel masks target family selection budget a hfields
  have hctxLen : ctx.length = 2 * L + 5 := by
    rw [← hctx, CanonicalContextProgram.context_length, hL]
  have ha₁s : a₁.stacks = Function.update a.stacks 51 ctx := by
    change Function.update a.stacks 51
      (CanonicalContextProgram.context contextPorts a ++ a.stacks 51) = _
    rw [hctx, h51, List.append_nil]
  have ha₂s : a₂.stacks = Function.update (Function.update a.stacks 51 ctx) 0
      (ctx ++ selection) := by
    simp [a₂, RecoveryProgramStack.initialQueryState, queryPorts, ha₁s, hfields.selection]
  have hc := CanonicalContextProgram.command_eval contextPorts contextPorts_injective
    (27 : Fin 32) 28 (by decide) a h55 h56
  rw [hL] at hc
  have hp := RecoveryProgramStack.initialQuery_eval queryPorts queryPorts_injective
    (27 : Fin 32) 28 (by decide) a₁
    (by simpa [ha₁s, queryPorts] using h0)
    (by simpa [ha₁s, queryPorts] using h56)
  have hp' : Eval prepare (7 * ctx.length + 7 * selection.length + 10) a₁ a₂ := by
    simpa [a₂, prepare, queryPorts, ha₁s, hfields.selection] using hp
  obtain ⟨bits, hbits, e, he, he0, he1⟩ := SmallCoverDPQueryRuntime.program_runs_uniform
    sentinel masks target family selection budget K W hm hcompatible hselection hTarget
    hs hbudget hw
  obtain ⟨t, ht, htrace⟩ := he
  have hblen : bits.length ≤ W + family.length :=
    SmallCoverDPRowExecution.lookup_width _ K (W + family.length)
      (SmallCoverDPQueryRuntime.final_width sentinel masks target family selection K W hm hs hw)
      target bits hbits
  have hinput : SmallCoverDPQueryProgram.input sentinel masks target family selection budget =
      ctx ++ selection := rfl
  have hregs : ∀ i, a₂.regs (register i) = false := by
    intro i
    have hlow : (register i).val < 24 := by change i.val < 24; omega
    have hv : register i ≠ (27 : Fin 32) := by
      intro heq; have hval := congrArg Fin.val heq; change i.val = 27 at hval; omega
    have hpr : register i ≠ (28 : Fin 32) := by
      intro heq; have hval := congrArg Fin.val heq; change i.val = 28 at hval; omega
    simpa [a₂, a₁, RecoveryProgramStack.initialQueryState, CanonicalContextProgram.final,
      readRegs, hv, hpr] using hready.regs (register i) hlow
  have hstacks : ∀ i, a₂.stacks (stack i) =
      if i = SmallCoverDPQueryProgram.program.inputStack then
        SmallCoverDPQueryProgram.input sentinel masks target family selection budget else [] := by
    intro i
    have hlow : (stack i).val < 43 := by change i.val < 43; omega
    have hne : stack i ≠ (51 : Fin 64) := by
      intro heq; have hval := congrArg Fin.val heq; change i.val = 51 at hval; omega
    have hiz : stack i = (0 : Fin 64) ↔ i = 0 := by
      constructor
      · intro heq; apply Fin.ext; exact congrArg (fun k : Fin 64 => k.val) heq
      · intro heq; subst i; rfl
    change a₂.stacks (stack i) = if i = 0 then _ else []
    simp [ha₂s, Function.update_apply, hiz, hne, hinput, hready.work (stack i) hlow]
  obtain ⟨np, b, hcall, hnp, hbwork, hbregs, hb53, hb54, hbframe, hbrframe⟩ :=
    MeasuredPairCall.execute_from_state SmallCoverDPQueryProgram.program register stack
      0 1 53 54 56 27 28 a₂ register_injective stack_injective
      (outside_stack 53 (by decide)) (outside_stack 54 (by decide))
      (outside_stack 56 (by decide)) (by decide) (by decide) (by decide) (by decide)
      (by simpa [ha₂s] using h56) hregs hstacks htrace
  have hb53' : b.stacks 53 = bits := by simpa [he0, ha₂s, h53] using hb53
  have hb54' : b.stacks 54 = [SmallCoverDPQueryReadout.answer bits budget] := by
    simpa [he1, ha₂s, h54] using hb54
  have hbs : b.stacks = Function.update (Function.update (Function.update a.stacks 51 ctx)
      53 bits) 54 [SmallCoverDPQueryReadout.answer bits budget] := by
    funext i
    by_cases hif : i = 53
    · subst i; simpa using hb53'
    by_cases his : i = 54
    · subst i; simpa using hb54'
    by_cases hilow : i.val < 35
    · let j : Fin 35 := ⟨i.val, hilow⟩
      have hej : stack j = i := Fin.ext rfl
      have hi51 : i ≠ 51 := by
        intro hi
        have hv := congrArg (fun k : Fin 64 => k.val) hi
        norm_num at hv
        omega
      have hw0 := hready.work i (by omega)
      simpa [hej, hif, his, hi51, hw0] using hbwork j
    · have hio := outside_stack i (by omega)
      have hi0 : i ≠ 0 := by intro hi; subst i; norm_num at hilow
      simpa [ha₂s, hif, his, hi0] using hbframe i hio hif his
  have hbrlow : ∀ i : Fin 32, i.val < 24 → b.regs i = false := by
    intro i hi
    by_cases hlo : i.val < 20
    · let j : Fin 20 := ⟨i.val, hlo⟩
      have hej : register j = i := Fin.ext rfl
      simpa [hej] using hbregs j
    · have hv : i ≠ 27 := by intro heq; subst i; norm_num at hi
      have hp : i ≠ 28 := by intro heq; subst i; norm_num at hi
      rw [hbrframe i (outside_register i (by omega)) hv hp]
      simpa [a₂, a₁, RecoveryProgramStack.initialQueryState, CanonicalContextProgram.final,
        readRegs, hv, hp] using hready.regs i hi
  have hbrhigh : ∀ i : Fin 32, 24 ≤ i.val → i ≠ 27 → i ≠ 28 → b.regs i = a.regs i := by
    intro i hi hv hp
    rw [hbrframe i (outside_register i (by omega)) hv hp]
    simp [a₂, a₁, RecoveryProgramStack.initialQueryState, CanonicalContextProgram.final,
      readRegs, hv, hp]
  let c := CallWorkspace.clearedOne (51 : Fin 64) (27 : Fin 32) 28 b
  have hb51 : b.stacks 51 = ctx := by simp [hbs]
  have hclear : Eval clearContext (2 * ctx.length + 3) b c := by
    simpa [clearContext, hb51] using CallWorkspace.clearOne_eval (51 : Fin 64) (27 : Fin 32) 28 b
  have hcs : c.stacks = Function.update (Function.update a.stacks 53 bits) 54
      [SmallCoverDPQueryReadout.answer bits budget] := by
    funext i
    by_cases hi : i = 51
    · subst i; simp [c, CallWorkspace.clearedOne, StackRoutines.clearStacks, h51]
    · simp [c, CallWorkspace.clearedOne, StackRoutines.clearStacks, hbs,
        Function.update_apply, hi]
  have hc54 : c.stacks 54 = [SmallCoverDPQueryReadout.answer bits budget] := by simp [hcs]
  have hds : (popped c).stacks = Function.update a.stacks 53 bits := by
    rw [popped_stacks, hc54]
    funext i
    by_cases hi : i = 54
    · subst i; simp [h54]
    · simp [hcs, hi]
  have htime : 14 * L + 55 + (7 * ctx.length + 7 * selection.length + 10 +
      (np + (2 * ctx.length + 3 + 1))) ≤
        allowance sentinel masks target family selection budget K W := by
    rw [hinput, List.length_append] at hnp
    unfold allowance
    change _ ≤ 1000 * (SmallCoverDPQueryRuntime.uniformBudget family.length masks.length K W +
      L + selection.length + 1)
    omega
  refine ⟨bits, hbits, hblen, _, popped c,
    hc.seq (hp'.seq (hcall.seq (hclear.seq (takeDecision_eval c)))), htime, hds, ?_, ?_, ?_⟩
  · simp [popped_regs, hc54, readRegs]
  · intro i hi
    have hv : i ≠ 27 := by intro heq; subst i; norm_num at hi
    have hp : i ≠ 28 := by intro heq; subst i; norm_num at hi
    have hf : i ≠ 29 := by intro heq; subst i; norm_num at hi
    simpa [popped_regs, c, CallWorkspace.clearedOne, readRegs, hv, hp, hf] using hbrlow i hi
  · intro i hi hv hp hf
    simpa [popped_regs, c, CallWorkspace.clearedOne, readRegs, hv, hp, hf] using
      hbrhigh i hi hv hp

end Sudoku.CanonicalFirstQuery
