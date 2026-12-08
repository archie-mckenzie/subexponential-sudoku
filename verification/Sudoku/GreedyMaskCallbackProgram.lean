import Sudoku.GreedyMaskFiltersProgram
import Sudoku.GreedyEmitIfSelectedCall
import OAI.Algorithms.SubexponentialSAT.ListRegisterProgram
import OAI.Algorithms.SubexponentialSAT.SubexpNormalizeProgram

/-!
# A measured record callback for greedy candidate filtering

The fixed callback preserves its two master masks, tests a copied row, and
either emits or discards the original framed record. Every copy, predicate
instruction, branch, and encoding instruction belongs to the measured trace.
-/

namespace Sudoku.GreedyMaskCallbackProgram

open OAI.Algorithms.SubexponentialSAT
open BitProgram StructuredCalls

private theorem state_ext {r s : ℕ} {a b : State r s}
    (hr : ∀ i, a.regs i = b.regs i) (hs : ∀ i, a.stacks i = b.stacks i) : a = b := by
  cases a
  cases b
  exact congrArg₂ StructuredProgram.State.mk (funext hr) (funext hs)

abbrev compatible := GreedyMaskFiltersProgram.compatible

def scratchState (regs : Fin 8 → Bool) (a r payload source output : List Bool)
    (ca cx cr result : List Bool) : State 8 10 :=
  ⟨regs, ![ca, cx, cr, result, a, r, payload, source, output, []]⟩

abbrev state (regs : Fin 8 → Bool) (a r payload source output : List Bool) : State 8 10 :=
  scratchState regs a r payload source output [] [] [] []

abbrev copy (src dst : Fin 10) : Cmd 8 10 :=
  .call (StackRoutines.copyProgram src dst 9 0 3)

abbrev copies : Cmd 8 10 := .seq (copy 4 0) (.seq (copy 6 1) (copy 5 2))

theorem copy_eval (src dst : Fin 10) (hsrc : src ≠ dst)
    (hst : src ≠ 9) (htd : (9 : Fin 10) ≠ dst) (u : State 8 10)
    (htmp : u.stacks 9 = []) :
    Eval (copy src dst) (7 * (u.stacks src).length + 5) u
      ⟨readRegs u.regs 0 3 none, StackRoutines.copyStacks src dst u.stacks⟩ :=
  .call _ (ListRegisterProgram.copy_run src dst 9 0 3 hsrc hst htd
    (by decide) u.regs u.stacks htmp)

theorem copies_eval (regs : Fin 8 → Bool) (a r payload source output : List Bool) :
    Eval copies (7 * a.length + 7 * payload.length + 7 * r.length + 15)
      (state regs a r payload source output)
      (scratchState (readRegs regs 0 3 none) a r payload source output a payload r []) := by
  have h0 := copy_eval 4 0 (by decide) (by decide) (by decide)
    (state regs a r payload source output) rfl
  change Eval (copy 4 0) (7 * a.length + 5)
    (state regs a r payload source output)
    ⟨readRegs regs 0 3 none,
      StackRoutines.copyStacks (4 : Fin 10) 0
        (state regs a r payload source output).stacks⟩ at h0
  have e0 : (⟨readRegs regs 0 3 none,
      StackRoutines.copyStacks (4 : Fin 10) 0 (state regs a r payload source output).stacks⟩ :
      State 8 10) =
      scratchState (readRegs regs 0 3 none) a r payload source output a [] [] [] := by
    apply congrArg₂ StructuredProgram.State.mk rfl
    funext i
    fin_cases i <;> simp [scratchState, StackRoutines.copyStacks]
  rw [e0] at h0
  have h1 := copy_eval 6 1 (by decide) (by decide) (by decide)
    (scratchState (readRegs regs 0 3 none) a r payload source output a [] [] []) rfl
  change Eval (copy 6 1) (7 * payload.length + 5)
    (scratchState (readRegs regs 0 3 none) a r payload source output a [] [] [])
    ⟨readRegs (readRegs regs 0 3 none) 0 3 none,
      StackRoutines.copyStacks (6 : Fin 10) 1
        (scratchState (readRegs regs 0 3 none) a r payload source output a [] [] []).stacks⟩ at h1
  have e1 : (⟨readRegs (readRegs regs 0 3 none) 0 3 none,
      StackRoutines.copyStacks (6 : Fin 10) 1
        (scratchState (readRegs regs 0 3 none) a r payload source output a [] [] []).stacks⟩ :
      State 8 10) =
      scratchState (readRegs regs 0 3 none) a r payload source output a payload [] [] := by
    apply congrArg₂ StructuredProgram.State.mk (StackRoutines.readRegs_reset _ _ _ none)
    funext i
    fin_cases i <;> simp [scratchState, StackRoutines.copyStacks]
  rw [e1] at h1
  have h2 := copy_eval 5 2 (by decide) (by decide) (by decide)
    (scratchState (readRegs regs 0 3 none) a r payload source output a payload [] []) rfl
  change Eval (copy 5 2) (7 * r.length + 5)
    (scratchState (readRegs regs 0 3 none) a r payload source output a payload [] [])
    ⟨readRegs (readRegs regs 0 3 none) 0 3 none,
      StackRoutines.copyStacks (5 : Fin 10) 2
        (scratchState (readRegs regs 0 3 none) a r payload source output a payload [] []).stacks⟩ at h2
  have e2 : (⟨readRegs (readRegs regs 0 3 none) 0 3 none,
      StackRoutines.copyStacks (5 : Fin 10) 2
        (scratchState (readRegs regs 0 3 none) a r payload source output a payload [] []).stacks⟩ :
      State 8 10) =
      scratchState (readRegs regs 0 3 none) a r payload source output a payload r [] := by
    apply congrArg₂ StructuredProgram.State.mk (StackRoutines.readRegs_reset _ _ _ none)
    funext i
    fin_cases i <;> simp [scratchState, StackRoutines.copyStacks]
  rw [e2] at h2
  have h := h0.seq (h1.seq h2)
  have hcost : (7 * a.length + 5) + ((7 * payload.length + 5) + (7 * r.length + 5)) =
      7 * a.length + 7 * payload.length + 7 * r.length + 15 := by omega
  rw [hcost] at h
  exact h

def predicateStacks : Fin 4 → Fin 10 := ![0, 1, 2, 3]

theorem predicateStacks_injective : Function.Injective predicateStacks := by decide

abbrev predicateCall : Cmd 8 10 :=
  .call (ProgramLinking.liftProgram GreedyMaskFiltersProgram.program id predicateStacks)

theorem embed_predicate (regs : Fin 8 → Bool) (a r payload source output : List Bool)
    (ca cx cr result : List Bool) (small : State 8 4) :
    embedState id predicateStacks
      (scratchState regs a r payload source output ca cx cr result) small =
    scratchState small.regs a r payload source output
      (small.stacks 0) (small.stacks 1) (small.stacks 2) (small.stacks 3) := by
  let frame := scratchState regs a r payload source output ca cx cr result
  apply state_ext
  · intro i
    exact embedState_register id predicateStacks frame small Function.injective_id i
  · intro i
    fin_cases i
    · exact embedState_stack id predicateStacks frame small predicateStacks_injective 0
    · exact embedState_stack id predicateStacks frame small predicateStacks_injective 1
    · exact embedState_stack id predicateStacks frame small predicateStacks_injective 2
    · exact embedState_stack id predicateStacks frame small predicateStacks_injective 3
    all_goals
      apply embedState_stack_frame id predicateStacks frame small
      decide

theorem predicate_eval (regs : Fin 8 → Bool) (a r payload source output : List Bool)
    (hp : payload.length = a.length) (hr : r.length = a.length) :
    ∃ nextRegs : Fin 8 → Bool,
      Eval predicateCall (10 * a.length + 5)
        (scratchState regs a r payload source output a payload r [])
        (scratchState nextRegs a r payload source output [] [] []
          [compatible a payload r]) := by
  obtain ⟨e, he, hepc, he0, he1, he2, he3⟩ :=
    GreedyMaskFiltersProgram.predicate_trace a payload r [] regs hp hr
  let initial : State 8 4 := ⟨regs, ![a, payload, r, []]⟩
  let final : State 8 4 := ⟨e.regs, e.stacks⟩
  have he' : Trace GreedyMaskFiltersProgram.program (10 * a.length + 5)
      (initial.withPC (some GreedyMaskFiltersProgram.program.entry)) (final.withPC none) := by
    have hf : (final.withPC none : Cfg 8 4 13) = e := by
      cases e with
      | mk pc regs stk =>
        cases hepc
        rfl
    rw [hf]
    exact he
  have hl := eval_call_lifted GreedyMaskFiltersProgram.program id predicateStacks
    (scratchState regs a r payload source output a payload r [])
    Function.injective_id predicateStacks_injective he'
  rw [embed_predicate, embed_predicate] at hl
  refine ⟨e.regs, ?_⟩
  simpa [initial, final, predicateCall, he0, he1, he2, he3] using hl

def emitRegisters : Fin 3 → Fin 8 := ![0, 3, 7]
def emitStacks : Fin 4 → Fin 10 := ![7, 9, 8, 6]

theorem emitRegisters_injective : Function.Injective emitRegisters := by decide
theorem emitStacks_injective : Function.Injective emitStacks := by decide

abbrev emitCall : Cmd 8 10 := .call (ProgramLinking.liftProgram
  SubexpNormalizeProgram.emitIfSelectedProgram emitRegisters emitStacks)

def resetRegs (regs : Fin 8 → Bool) : Fin 8 → Bool :=
  Function.update (Function.update (Function.update regs 0 false) 3 true) 7 false

theorem emit_eval (regs : Fin 8 → Bool) (a r bits source output : List Bool) :
    Eval emitCall (SubexpNormalizeProgram.emitIfSelectedSteps (regs 7) bits + 1)
      (state regs a r bits.reverse source output)
      (state (resetRegs regs) a r [] source
        (if regs 7 then true :: (Encoding.frame bits ++ output) else output)) := by
  have h := GreedyEmitIfSelectedCall.eval emitRegisters emitStacks
    emitRegisters_injective emitStacks_injective
    (state regs a r bits.reverse source output) bits rfl
  have hr : GreedyEmitIfSelectedCall.result emitRegisters emitStacks
      (state regs a r bits.reverse source output) bits =
      state (resetRegs regs) a r [] source
        (if regs 7 then true :: (Encoding.frame bits ++ output) else output) := by
    apply state_ext
    · intro i
      fin_cases i <;> simp [GreedyEmitIfSelectedCall.result, emitRegisters, emitStacks,
        resetRegs, state, scratchState]
    · intro i
      fin_cases i <;> simp [GreedyEmitIfSelectedCall.result, emitRegisters, emitStacks,
        state, scratchState] <;> rfl
  rw [hr] at h
  exact h

abbrev popResult : Cmd 8 10 := .base (.atom (.pop 3 7 6))
abbrev callback : Cmd 8 10 :=
  .seq copies (.seq predicateCall (.seq popResult emitCall))

theorem pop_eval (regs : Fin 8 → Bool) (a r payload source output : List Bool) (b : Bool) :
    Eval popResult 1
      (scratchState regs a r payload source output [] [] [] [b])
      (state (readRegs regs 7 6 (some b)) a r payload source output) := by
  have h := StructuredProgram.Eval.atom (StructuredProgram.Atom.pop (3 : Fin 10) (7 : Fin 8) 6)
    (scratchState regs a r payload source output [] [] [] [b])
  apply Eval.base
  convert h using 1
  apply congrArg₂ StructuredProgram.State.mk rfl
  funext i
  fin_cases i <;> simp [StructuredProgram.Atom.eval, StructuredProgram.Atom.instr,
    StructuredProgram.State.withPC, StructuredProgram.State.ofCfg, execInstr, scratchState]

/-- The complete callback, including preservation copies and output framing,
has a linear source-instruction bound in mask width. -/
theorem callback_eval (regs : Fin 8 → Bool) (a r bits source output : List Bool)
    (hb : bits.length = a.length) (hr : r.length = a.length) :
    ∃ (n : ℕ) (nextRegs : Fin 8 → Bool),
      n ≤ 36 * a.length + 33 ∧ nextRegs 0 = false ∧ nextRegs 3 = true ∧
      nextRegs 7 = false ∧
      Eval callback n (state regs a r bits.reverse source output)
        (state nextRegs a r [] source
          (if compatible a bits.reverse r then true :: (Encoding.frame bits ++ output)
           else output)) := by
  have hc := copies_eval regs a r bits.reverse source output
  obtain ⟨middle, hp⟩ := predicate_eval (readRegs regs 0 3 none)
    a r bits.reverse source output (by simpa using hb) hr
  have hpop := pop_eval middle a r bits.reverse source output (compatible a bits.reverse r)
  let popped := readRegs middle 7 6 (some (compatible a bits.reverse r))
  have hemit := emit_eval popped a r bits source output
  have h := hc.seq (hp.seq (hpop.seq hemit))
  refine ⟨(7 * a.length + 7 * bits.reverse.length + 7 * r.length + 15) +
      (10 * a.length + 5 + (1 +
        (SubexpNormalizeProgram.emitIfSelectedSteps (popped 7) bits + 1))),
    resetRegs popped, ?_, by simp [resetRegs], by simp [resetRegs],
    by simp [resetRegs], ?_⟩
  · have hbound := SubexpNormalizeProgram.emitIfSelected_steps_le (popped 7) bits
    simp only [hb] at hbound
    simp only [List.length_reverse, hb, hr]
    omega
  · simpa [callback, popped, readRegs] using h

end Sudoku.GreedyMaskCallbackProgram
