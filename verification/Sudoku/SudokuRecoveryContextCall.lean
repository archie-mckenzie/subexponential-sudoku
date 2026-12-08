import Sudoku.SudokuContextProgram

/-!
The final native context serializer embedded in the recovery frontend's
forty-three-stack store. Its four public input wires are preserved. The
context and enclosing recovery wire are its only stack changes.
-/

namespace Sudoku.SudokuRecoveryInputProgram

open OAI.Algorithms.SubexponentialSAT
open BitProgram StructuredCalls

abbrev Data := State 8 43
abbrev Code := Cmd 8 43

def reg3 : Fin 3 → Fin 8 := Fin.castLE (by decide)

def contextPorts : Fin 9 → Fin 43 := ![37, 39, 40, 38, 41, 1, 2, 3, 42]

def contextCall : Code := .call
  (ProgramLinking.liftProgram SudokuContextProgram.program reg3 contextPorts)

private theorem reg3_injective : Function.Injective reg3 := by
  intro i j h
  exact Fin.ext (congrArg (fun i : Fin 8 => i.val) h)

private theorem contextPorts_injective : Function.Injective contextPorts := by decide

private theorem extend_restrict {α β γ : Type*} (f : α → β)
    (hf : Function.Injective f) (g : β → γ) : Function.extend f (g ∘ f) g = g := by
  classical
  funext b
  by_cases hb : ∃ a, f a = b
  · obtain ⟨a, rfl⟩ := hb
    exact hf.extend_apply _ _ _
  · exact Function.extend_apply' _ _ _ hb

private theorem embed_restrict (d : Data) :
    embedState reg3 contextPorts d ⟨d.regs ∘ reg3, d.stacks ∘ contextPorts⟩ = d := by
  unfold embedState
  rw [extend_restrict _ reg3_injective, extend_restrict _ contextPorts_injective]

private theorem context_embed_input (universeWord masks pairs compatible : List Bool) (d : Data)
    (h37 : d.stacks 37 = universeWord) (h39 : d.stacks 39 = masks)
    (h40 : d.stacks 40 = pairs) (h38 : d.stacks 38 = compatible)
    (h41 : d.stacks 41 = []) (h1 : d.stacks 1 = [])
    (h2 : d.stacks 2 = []) (h3 : d.stacks 3 = []) (h42 : d.stacks 42 = []) :
    embedState reg3 contextPorts d
      (SudokuContextProgram.data (d.regs ∘ reg3) universeWord masks pairs compatible [] []) = d := by
  have hstate :
      SudokuContextProgram.data (d.regs ∘ reg3) universeWord masks pairs compatible [] [] =
      (⟨d.regs ∘ reg3, d.stacks ∘ contextPorts⟩ : State 3 9) := by
    apply congrArg₂ StructuredProgram.State.mk
    · rfl
    · funext i
      fin_cases i <;> simp [contextPorts, h37, h39, h40, h38, h41, h1, h2, h3, h42]
  rw [hstate, embed_restrict]

private theorem context_embed_output (r : Fin 3 → Bool)
    (universeWord masks pairs compatible : List Bool) (d : Data)
    (h37 : d.stacks 37 = universeWord) (h39 : d.stacks 39 = masks)
    (h40 : d.stacks 40 = pairs) (h38 : d.stacks 38 = compatible)
    (h1 : d.stacks 1 = []) (h2 : d.stacks 2 = []) (h3 : d.stacks 3 = []) :
    (embedState reg3 contextPorts d
      (SudokuContextProgram.data r universeWord masks pairs compatible
        (SudokuContextProgram.context universeWord masks pairs)
        (SudokuContextProgram.recoveryInput universeWord masks pairs compatible))).stacks =
      Function.update (Function.update d.stacks 41
        (SudokuContextProgram.context universeWord masks pairs)) 42
        (SudokuContextProgram.recoveryInput universeWord masks pairs compatible) := by
  funext j
  by_cases hj : ∃ i, contextPorts i = j
  · obtain ⟨i, rfl⟩ := hj
    rw [embedState_stack reg3 contextPorts d
      (SudokuContextProgram.data r universeWord masks pairs compatible
        (SudokuContextProgram.context universeWord masks pairs)
        (SudokuContextProgram.recoveryInput universeWord masks pairs compatible))
      contextPorts_injective i]
    fin_cases i <;> simp [SudokuContextProgram.data, contextPorts,
      h37, h39, h40, h38, h1, h2, h3]
  · rw [embedState_stack_frame reg3 contextPorts d
      (SudokuContextProgram.data r universeWord masks pairs compatible
        (SudokuContextProgram.context universeWord masks pairs)
        (SudokuContextProgram.recoveryInput universeWord masks pairs compatible)) j hj]
    have h41 : j ≠ 41 := by
      intro h
      exact hj ⟨4, h.symm⟩
    have h42 : j ≠ 42 := by
      intro h
      exact hj ⟨8, h.symm⟩
    simp [h41, h42]

/-- The actual fixed serialization call, with every copied and framed bit
charged and its compiled return instruction included. -/
theorem context_eval (universeWord masks pairs compatible : List Bool) (d : Data)
    (h37 : d.stacks 37 = universeWord) (h39 : d.stacks 39 = masks)
    (h40 : d.stacks 40 = pairs) (h38 : d.stacks 38 = compatible)
    (h41 : d.stacks 41 = []) (h1 : d.stacks 1 = [])
    (h2 : d.stacks 2 = []) (h3 : d.stacks 3 = []) (h42 : d.stacks 42 = []) :
    ∃ e, Eval contextCall (SudokuContextProgram.cost universeWord masks pairs compatible + 1) d e ∧
      e.stacks = Function.update (Function.update d.stacks 41
        (SudokuContextProgram.context universeWord masks pairs)) 42
        (SudokuContextProgram.recoveryInput universeWord masks pairs compatible) := by
  obtain ⟨e, he, hs⟩ := SudokuContextProgram.command_eval
    (d.regs ∘ reg3) universeWord masks pairs compatible
  have hcall := eval_call_lifted SudokuContextProgram.program reg3 contextPorts d
    reg3_injective contextPorts_injective (compiled_halt_trace he 0 8)
  rw [context_embed_input universeWord masks pairs compatible d
    h37 h39 h40 h38 h41 h1 h2 h3 h42] at hcall
  refine ⟨embedState reg3 contextPorts d e, hcall, ?_⟩
  rw [hs]
  exact context_embed_output e.regs universeWord masks pairs compatible d h37 h39 h40 h38 h1 h2 h3

end Sudoku.SudokuRecoveryInputProgram
