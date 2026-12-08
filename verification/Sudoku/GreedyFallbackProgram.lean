import OAI.Algorithms.SubexponentialSAT.SubexpNormalizeProgram
import OAI.Algorithms.SubexponentialSAT.SubexpScanPrimitives

/-!
# The measured singleton-available fallback

The fallback copies the supplied available mask, preserves that master mask,
and writes exactly one framed reversed-mask record. It does not substitute the
full ambient universe for the available set of a recovery query.
-/

namespace Sudoku.GreedyFallbackProgram

open OAI.Algorithms.SubexponentialSAT
open BitProgram StructuredCalls SubexpScanPrimitives

abbrev Data := State 3 6
abbrev Code := Cmd 3 6

def data (regs : Fin 3 → Bool) (ground payload output source temporary work : List Bool) : Data :=
  ⟨regs, ![ground, payload, output, source, temporary, work]⟩

abbrev initializeCommand : Code :=
  .seq (.base (.atom (.set 0 false))) (.base (.atom (.push 2 0)))

abbrev copy : Code := .call (StackRoutines.copyProgram 0 1 4 0 1)

def emitStacks : Fin 4 → Fin 6 := ![3, 5, 2, 1]

theorem emitStacks_injective : Function.Injective emitStacks := by decide

abbrev emit : Code := .call (ProgramLinking.liftProgram
  SubexpNormalizeProgram.emitRecordProgram id emitStacks)

abbrev command : Code := .seq initializeCommand (.seq copy emit)
def program := compiled command 0 2

theorem initialize_eval (regs : Fin 3 → Bool) (ground source work : List Bool) :
    Eval initializeCommand 2 (data regs ground [] [] source [] work)
      (data (Function.update regs 0 false) ground [] [false] source [] work) := by
  let a := data regs ground [] [] source [] work
  have hs := Eval.base (StructuredProgram.Eval.atom (StructuredProgram.Atom.set 0 false) a)
  have hp := Eval.base (StructuredProgram.Eval.atom (StructuredProgram.Atom.push 2 0)
    ((StructuredProgram.Atom.set 0 false).eval a))
  have h := hs.seq hp
  convert h using 1
  apply state_ext
  · rfl
  · funext i
    fin_cases i <;> simp [a, data, StructuredProgram.Atom.eval, StructuredProgram.Atom.instr,
      StructuredProgram.State.ofCfg, StructuredProgram.State.withPC, execInstr]

theorem copy_eval (regs : Fin 3 → Bool) (ground output source work : List Bool) :
    Eval copy (7 * ground.length + 5) (data regs ground [] output source [] work)
      (data (readRegs regs 0 1 none) ground ground output source [] work) := by
  have h := SubexpScanPrimitives.copy_eval (data regs ground [] output source [] work)
    0 1 4 0 1 (by decide) (by decide) (by decide) (by decide) rfl
  have hout : afterCopy (data regs ground [] output source [] work) 0 1 0 1 =
      data (readRegs regs 0 1 none) ground ground output source [] work := by
    apply state_ext
    · rfl
    · funext i
      fin_cases i <;> simp [afterCopy, data, StackRoutines.copyStacks]
  rw [hout] at h
  exact h

theorem embed_emit (frame : Data) (small : State 3 4) :
    embedState id emitStacks frame small =
      data small.regs (frame.stacks 0) (small.stacks 3) (small.stacks 2)
        (small.stacks 0) (frame.stacks 4) (small.stacks 1) := by
  apply state_ext
  · funext i
    exact embedState_register id emitStacks frame small Function.injective_id i
  · funext i
    fin_cases i
    · exact embedState_stack_frame id emitStacks frame small 0 (by decide)
    · exact embedState_stack id emitStacks frame small emitStacks_injective 3
    · exact embedState_stack id emitStacks frame small emitStacks_injective 2
    · exact embedState_stack id emitStacks frame small emitStacks_injective 0
    · exact embedState_stack_frame id emitStacks frame small 4 (by decide)
    · exact embedState_stack id emitStacks frame small emitStacks_injective 1

theorem emit_eval (regs : Fin 3 → Bool) (ground output source work : List Bool) :
    Eval emit (5 * ground.length + 7) (data regs ground ground output source [] work)
      (data ![true, false, regs 2] ground []
        (true :: (Encoding.frame ground.reverse ++ output)) source [] work) := by
  have ht := SubexpNormalizeProgram.emitRecord_trace ground.reverse source work output
    (regs 0) (regs 1) (regs 2)
  have he := eval_call_lifted SubexpNormalizeProgram.emitRecordProgram id emitStacks
    (data regs ground ground output source [] work) Function.injective_id emitStacks_injective ht
  rw [embed_emit, embed_emit] at he
  have hr : SubexpPostfixControl.triple (regs 0) (regs 1) (regs 2) = regs := by
    funext i
    fin_cases i <;> rfl
  have ho : SubexpPostfixControl.triple true false (regs 2) =
      (![true, false, regs 2] : Fin 3 → Bool) := by
    funext i
    fin_cases i <;> rfl
  simpa [SubexpNormalizeProgram.filterState, SubexpPostfixControl.quadruple,
    data, List.length_reverse, List.reverse_reverse, hr, ho] using he

/-- The full fallback has exact linear source cost, including the output
terminator, preserving copy, frame serialization, and final halt. -/
theorem fallback_trace (regs : Fin 3 → Bool) (ground source work : List Bool) :
    ∃ rf : Fin 3 → Bool,
      Trace program (12 * ground.length + 15)
        ((data regs ground [] [] source [] work).withPC (some program.entry))
        ((data rf ground [] (Encoding.encodeList id [ground.reverse]) source [] work).withPC none) := by
  have hinit := initialize_eval regs ground source work
  have hcopy := copy_eval (Function.update regs 0 false) ground [false] source work
  have hemit := emit_eval (readRegs (Function.update regs 0 false) 0 1 none)
    ground [false] source work
  have h := compiled_halt_trace (hinit.seq (hcopy.seq hemit)) 0 2
  have hcost : 2 + ((7 * ground.length + 5) + (5 * ground.length + 7)) + 1 =
      12 * ground.length + 15 := by omega
  rw [hcost] at h
  refine ⟨![true, false, readRegs (Function.update regs 0 false) 0 1 none 2], ?_⟩
  simpa [program, command, Encoding.encodeList] using h

theorem fallback_primitive (regs : Fin 3 → Bool) (ground source work : List Bool) :
    ∃ rf : Fin 3 → Bool,
      Computation.RunsIn (primitive program).step
        (primitiveOverhead program * (12 * ground.length + 15))
        (primitiveCfg program ((data regs ground [] [] source [] work).withPC (some program.entry)))
        (primitiveCfg program
          ((data rf ground [] (Encoding.encodeList id [ground.reverse]) source [] work).withPC none)) := by
  obtain ⟨rf, ht⟩ := fallback_trace regs ground source work
  exact ⟨rf, primitive_trace program ht⟩

end Sudoku.GreedyFallbackProgram
