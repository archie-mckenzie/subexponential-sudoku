import OAI.Algorithms.SubexponentialSAT.SubexpNormalizeProgram
import OAI.Algorithms.SubexponentialSAT.ListRegisterProgram

/-!
# Physical binary records for cover-DP tables

These two fixed programs write and read one escaped record. The binary payload
stays in its original bit order, and both programs restore their scratch stack.
All costs count actual Boolean-register/stack instructions.
-/

namespace Sudoku.DPRecordEmitProgram

open OAI.Algorithms.SubexponentialSAT
open BitProgram StructuredCalls

abbrev Data := State 3 4
abbrev data := SubexpNormalizeProgram.filterState
abbrev Code := Cmd 3 4

abbrev record (bits : List Bool) : List Bool := true :: Encoding.frame bits

/-- Stack1 is the raw payload, stack2 the accumulated record stream, stack3
scratch. Stack0 and register2 are framed. -/
abbrev reversePayload : Code := .call (StackRoutines.transferProgram 1 3 0 1)

theorem reversePayload_eval (bits source output : List Bool) (v p flag : Bool) :
    Eval reversePayload (3 * bits.length + 3)
      (data v p flag source bits output [])
      (data false false flag source [] output bits.reverse) := by
  apply Eval.call
  simpa [ListRegisterProgram.Run, data, SubexpNormalizeProgram.filterState,
    StructuredProgram.State.withPC, StackRoutines.transferStacks, readRegs] using
    ListRegisterProgram.transfer_run (1 : Fin 4) 3 (0 : Fin 3) 1
      (by decide) (by decide)
      (SubexpPostfixControl.triple v p flag)
      (SubexpPostfixControl.quadruple source bits output [])

abbrev emitCommand : Code :=
  .seq reversePayload (.call SubexpNormalizeProgram.emitRecordProgram)

/-- Consuming one raw word writes exactly one framed record, with no numeric
conversion or unit-cost list operation in the executed code. -/
theorem emit_eval (bits source output : List Bool) (v p flag : Bool) :
    Eval emitCommand (8 * bits.length + 10)
      (data v p flag source bits output [])
      (data true false flag source [] (record bits ++ output) []) := by
  have h := (reversePayload_eval bits source output v p flag).seq
    (Eval.call SubexpNormalizeProgram.emitRecordProgram
      (SubexpNormalizeProgram.emitRecord_trace bits source [] output false false flag))
  have hc : 3 * bits.length + 3 + (5 * bits.length + 7) = 8 * bits.length + 10 := by omega
  simpa only [hc, emitCommand, record, List.cons_append] using h

def emitProgram := StructuredCalls.compiled emitCommand (1 : Fin 4) 2

theorem emit_trace (bits source output : List Bool) (v p flag : Bool) :
    Trace emitProgram (8 * bits.length + 11)
      ((data v p flag source bits output []).withPC (some emitProgram.entry))
      ((data true false flag source [] (record bits ++ output) []).withPC none) := by
  simpa [emitProgram, Nat.add_assoc] using
    StructuredCalls.compiled_halt_trace (emit_eval bits source output v p flag) (1 : Fin 4) 2

abbrev readerPorts : RecordPrograms.Ports 3 4 where
  tag := 0
  present := 1
  found := 2
  source := 0
  payload := 3
  tag_ne_present := by decide
  found_ne_tag := by decide
  found_ne_present := by decide
  source_ne_payload := by decide

theorem reader_state (v p flag v' p' flag' : Bool)
    (source payload output scratch source' scratch' : List Bool) :
    RecordPrograms.state readerPorts (data v p flag source payload output scratch)
      v' p' flag' source' scratch' = data v' p' flag' source' payload output scratch' := by
  simp [RecordPrograms.state, data, SubexpNormalizeProgram.filterState]

abbrev readFrame : Code := RecordPrograms.reader readerPorts

theorem readFrame_eval (bits rest payload output : List Bool) (v p flag : Bool) :
    Eval readFrame (6 * bits.length + 4)
      (data v p flag (Encoding.frame bits ++ rest) payload output [])
      (data false true flag rest payload output bits.reverse) := by
  simpa only [reader_state, List.append_nil] using
    RecordPrograms.reader_eval readerPorts (data v p flag [] payload output [])
      bits rest [] v p flag

abbrev restorePayload : Code := .call (StackRoutines.transferProgram 3 1 0 1)

theorem restorePayload_eval (bits source output : List Bool) (v p flag : Bool) :
    Eval restorePayload (3 * bits.length + 3)
      (data v p flag source [] output bits.reverse)
      (data false false flag source bits output []) := by
  apply Eval.call
  simpa [ListRegisterProgram.Run, data, SubexpNormalizeProgram.filterState,
    StructuredProgram.State.withPC, StackRoutines.transferStacks, readRegs] using
    ListRegisterProgram.transfer_run (3 : Fin 4) 1 (0 : Fin 3) 1
      (by decide) (by decide)
      (SubexpPostfixControl.triple v p flag)
      (SubexpPostfixControl.quadruple source [] output bits.reverse)

abbrev parseCommand : Code :=
  .seq (.base (.atom (.pop 0 0 1))) (.seq readFrame restorePayload)

/-- Parsing a well-formed tagged record preserves the complete unread suffix.
The value is returned in forward binary order on stack1. -/
theorem parse_eval (bits rest output : List Bool) (v p flag : Bool) :
    Eval parseCommand (9 * bits.length + 8)
      (data v p flag (record bits ++ rest) [] output [])
      (data false false flag rest bits output []) := by
  have hpop : Eval (.base (.atom (.pop 0 0 1))) 1
      (data v p flag (record bits ++ rest) [] output [])
      (data true true flag (Encoding.frame bits ++ rest) [] output []) := by
    apply Eval.base
    simpa [record, data, SubexpNormalizeProgram.filterState,
      StructuredProgram.Atom.eval, StructuredProgram.Atom.instr,
      StructuredProgram.State.ofCfg, execInstr, readRegs] using
      StructuredProgram.Eval.atom (.pop (0 : Fin 4) (0 : Fin 3) 1)
        (data v p flag (record bits ++ rest) [] output [])
  have h := hpop.seq ((readFrame_eval bits rest [] output true true flag).seq
    (restorePayload_eval bits rest output false true flag))
  have hc : 1 + (6 * bits.length + 4 + (3 * bits.length + 3)) = 9 * bits.length + 8 := by omega
  simpa only [hc, parseCommand] using h

def parseProgram := StructuredCalls.compiled parseCommand (0 : Fin 4) 1

theorem parse_trace (bits rest output : List Bool) (v p flag : Bool) :
    Trace parseProgram (9 * bits.length + 9)
      ((data v p flag (record bits ++ rest) [] output []).withPC (some parseProgram.entry))
      ((data false false flag rest bits output []).withPC none) := by
  simpa [parseProgram, Nat.add_assoc] using
    StructuredCalls.compiled_halt_trace (parse_eval bits rest output v p flag) (0 : Fin 4) 1

/-- The keyed table representation concatenates frames, without list-item tags. -/
abbrev emitFrameCommand : Code := .seq emitCommand (.base (.atom (.pop 2 0 1)))

theorem emitFrame_eval (bits source output : List Bool) (v p flag : Bool) :
    Eval emitFrameCommand (8 * bits.length + 11)
      (data v p flag source bits output [])
      (data true true flag source [] (Encoding.frame bits ++ output) []) := by
  have hpop : Eval (.base (.atom (.pop 2 0 1))) 1
      (data true false flag source [] (record bits ++ output) [])
      (data true true flag source [] (Encoding.frame bits ++ output) []) := by
    apply Eval.base
    simpa [record, data, SubexpNormalizeProgram.filterState,
      StructuredProgram.Atom.eval, StructuredProgram.Atom.instr,
      StructuredProgram.State.ofCfg, execInstr, readRegs] using
      StructuredProgram.Eval.atom (.pop (2 : Fin 4) (0 : Fin 3) 1)
        (data true false flag source [] (record bits ++ output) [])
  simpa only [Nat.add_assoc] using (emit_eval bits source output v p flag).seq hpop

def emitFrameProgram := StructuredCalls.compiled emitFrameCommand (1 : Fin 4) 2

theorem emitFrame_trace (bits source output : List Bool) (v p flag : Bool) :
    Trace emitFrameProgram (8 * bits.length + 12)
      ((data v p flag source bits output []).withPC (some emitFrameProgram.entry))
      ((data true true flag source [] (Encoding.frame bits ++ output) []).withPC none) := by
  simpa [emitFrameProgram, Nat.add_assoc] using
    StructuredCalls.compiled_halt_trace (emitFrame_eval bits source output v p flag) (1 : Fin 4) 2

abbrev parseFrameCommand : Code := .seq readFrame restorePayload

theorem parseFrame_eval (bits rest output : List Bool) (v p flag : Bool) :
    Eval parseFrameCommand (9 * bits.length + 7)
      (data v p flag (Encoding.frame bits ++ rest) [] output [])
      (data false false flag rest bits output []) := by
  have h := (readFrame_eval bits rest [] output v p flag).seq
    (restorePayload_eval bits rest output false true flag)
  have hc : 6 * bits.length + 4 + (3 * bits.length + 3) = 9 * bits.length + 7 := by omega
  simpa only [hc] using h

def parseFrameProgram := StructuredCalls.compiled parseFrameCommand (0 : Fin 4) 1

theorem parseFrame_trace (bits rest output : List Bool) (v p flag : Bool) :
    Trace parseFrameProgram (9 * bits.length + 8)
      ((data v p flag (Encoding.frame bits ++ rest) [] output []).withPC
        (some parseFrameProgram.entry))
      ((data false false flag rest bits output []).withPC none) := by
  simpa [parseFrameProgram, Nat.add_assoc] using
    StructuredCalls.compiled_halt_trace (parseFrame_eval bits rest output v p flag) (0 : Fin 4) 1

theorem emit_primitive (bits source output : List Bool) (v p flag : Bool) :
    Computation.RunsIn (primitive emitProgram).step
      (primitiveOverhead emitProgram * (8 * bits.length + 11))
      (primitiveCfg emitProgram
        ((data v p flag source bits output []).withPC (some emitProgram.entry)))
      (primitiveCfg emitProgram
        ((data true false flag source [] (record bits ++ output) []).withPC none)) :=
  primitive_trace emitProgram (emit_trace bits source output v p flag)

theorem parse_primitive (bits rest output : List Bool) (v p flag : Bool) :
    Computation.RunsIn (primitive parseProgram).step
      (primitiveOverhead parseProgram * (9 * bits.length + 9))
      (primitiveCfg parseProgram
        ((data v p flag (record bits ++ rest) [] output []).withPC (some parseProgram.entry)))
      (primitiveCfg parseProgram
        ((data false false flag rest bits output []).withPC none)) :=
  primitive_trace parseProgram (parse_trace bits rest output v p flag)

theorem emitFrame_primitive (bits source output : List Bool) (v p flag : Bool) :
    Computation.RunsIn (primitive emitFrameProgram).step
      (primitiveOverhead emitFrameProgram * (8 * bits.length + 12))
      (primitiveCfg emitFrameProgram
        ((data v p flag source bits output []).withPC (some emitFrameProgram.entry)))
      (primitiveCfg emitFrameProgram
        ((data true true flag source [] (Encoding.frame bits ++ output) []).withPC none)) :=
  primitive_trace emitFrameProgram (emitFrame_trace bits source output v p flag)

theorem parseFrame_primitive (bits rest output : List Bool) (v p flag : Bool) :
    Computation.RunsIn (primitive parseFrameProgram).step
      (primitiveOverhead parseFrameProgram * (9 * bits.length + 8))
      (primitiveCfg parseFrameProgram
        ((data v p flag (Encoding.frame bits ++ rest) [] output []).withPC
          (some parseFrameProgram.entry)))
      (primitiveCfg parseFrameProgram
        ((data false false flag rest bits output []).withPC none)) :=
  primitive_trace parseFrameProgram (parseFrame_trace bits rest output v p flag)

private theorem extend_restrict {α β γ : Type*} (f : α → β)
    (hf : Function.Injective f) (g : β → γ) : Function.extend f (g ∘ f) g = g := by
  classical
  funext b
  by_cases hb : ∃ a, f a = b
  · obtain ⟨a, rfl⟩ := hb
    exact hf.extend_apply _ _ _
  · exact Function.extend_apply' _ _ _ hb

private theorem embed_restrict {R S : ℕ} (reg : Fin 3 → Fin R) (stk : Fin 4 → Fin S)
    (hr : Function.Injective reg) (hs : Function.Injective stk) (d : State R S) :
    embedState reg stk d ⟨d.regs ∘ reg, d.stacks ∘ stk⟩ = d := by
  unfold embedState
  rw [extend_restrict _ hr, extend_restrict _ hs]

/-- A writer call in any larger fixed machine. Only the payload and output
stacks change; the whole unassigned caller store is preserved. -/
theorem emit_lifted_eval {R S : ℕ} (reg : Fin 3 → Fin R) (stk : Fin 4 → Fin S)
    (hr : Function.Injective reg) (hs : Function.Injective stk) (d : State R S)
    (hscratch : d.stacks (stk 3) = []) :
    ∃ e : State R S,
      Eval (.call (ProgramLinking.liftProgram emitProgram reg stk))
        (8 * (d.stacks (stk 1)).length + 11) d e ∧
      e.stacks = Function.update (Function.update d.stacks (stk 1) [])
        (stk 2) (record (d.stacks (stk 1)) ++ d.stacks (stk 2)) ∧
      (∀ i, (¬ ∃ j, reg j = i) → e.regs i = d.regs i) := by
  let a := data (d.regs (reg 0)) (d.regs (reg 1)) (d.regs (reg 2))
    (d.stacks (stk 0)) (d.stacks (stk 1)) (d.stacks (stk 2)) []
  let b := data true false (d.regs (reg 2)) (d.stacks (stk 0)) []
    (record (d.stacks (stk 1)) ++ d.stacks (stk 2)) []
  have ha : a = ⟨d.regs ∘ reg, d.stacks ∘ stk⟩ := by
    apply congrArg₂ StructuredProgram.State.mk
    · funext i; fin_cases i <;> rfl
    · funext i; fin_cases i <;> simp [hscratch]
  have htr := emit_trace (d.stacks (stk 1)) (d.stacks (stk 0)) (d.stacks (stk 2))
    (d.regs (reg 0)) (d.regs (reg 1)) (d.regs (reg 2))
  have he := eval_call_lifted emitProgram reg stk d hr hs (a := a) (b := b) htr
  rw [ha, embed_restrict reg stk hr hs d] at he
  refine ⟨embedState reg stk d b, he, ?_, ?_⟩
  · funext i
    by_cases hi : ∃ j, stk j = i
    · obtain ⟨j, rfl⟩ := hi
      rw [embedState_stack _ _ _ _ hs]
      fin_cases j <;> simp [b, SubexpNormalizeProgram.filterState, hs.eq_iff, hscratch]
    · rw [embedState_stack_frame _ _ _ _ i hi]
      have h1 : i ≠ stk 1 := by intro h; apply hi; exact ⟨1, h.symm⟩
      have h2 : i ≠ stk 2 := by intro h; apply hi; exact ⟨2, h.symm⟩
      simp [h1, h2]
  · exact fun i hi => embedState_register_frame _ _ _ _ i hi

/-- A parser call in an arbitrary surrounding fixed machine. It consumes the
tagged frame and returns the payload without reversing its binary digits. -/
theorem parse_lifted_eval {R S : ℕ} (reg : Fin 3 → Fin R) (stk : Fin 4 → Fin S)
    (hr : Function.Injective reg) (hs : Function.Injective stk) (d : State R S)
    (bits rest : List Bool) (hsource : d.stacks (stk 0) = record bits ++ rest)
    (hpayload : d.stacks (stk 1) = []) (hscratch : d.stacks (stk 3) = []) :
    ∃ e : State R S,
      Eval (.call (ProgramLinking.liftProgram parseProgram reg stk))
        (9 * bits.length + 9) d e ∧
      e.stacks = Function.update (Function.update d.stacks (stk 0) rest) (stk 1) bits ∧
      (∀ i, (¬ ∃ j, reg j = i) → e.regs i = d.regs i) := by
  let a := data (d.regs (reg 0)) (d.regs (reg 1)) (d.regs (reg 2))
    (record bits ++ rest) [] (d.stacks (stk 2)) []
  let b := data false false (d.regs (reg 2)) rest bits (d.stacks (stk 2)) []
  have ha : a = ⟨d.regs ∘ reg, d.stacks ∘ stk⟩ := by
    apply congrArg₂ StructuredProgram.State.mk
    · funext i; fin_cases i <;> rfl
    · funext i; fin_cases i <;>
        simp [hsource, hpayload, hscratch]
  have htr := parse_trace bits rest (d.stacks (stk 2))
    (d.regs (reg 0)) (d.regs (reg 1)) (d.regs (reg 2))
  have he := eval_call_lifted parseProgram reg stk d hr hs (a := a) (b := b) htr
  rw [ha, embed_restrict reg stk hr hs d] at he
  refine ⟨embedState reg stk d b, he, ?_, ?_⟩
  · funext i
    by_cases hi : ∃ j, stk j = i
    · obtain ⟨j, rfl⟩ := hi
      rw [embedState_stack _ _ _ _ hs]
      fin_cases j <;> simp [b, SubexpNormalizeProgram.filterState, hs.eq_iff, hscratch]
    · rw [embedState_stack_frame _ _ _ _ i hi]
      have h0 : i ≠ stk 0 := by intro h; apply hi; exact ⟨0, h.symm⟩
      have h1 : i ≠ stk 1 := by intro h; apply hi; exact ⟨1, h.symm⟩
      simp [h0, h1]
  · exact fun i hi => embedState_register_frame _ _ _ _ i hi

/-- A writer call in any larger fixed machine. Only the payload and output
stacks change; the whole unassigned caller store is preserved. -/
theorem emitFrame_lifted_eval {R S : ℕ} (reg : Fin 3 → Fin R) (stk : Fin 4 → Fin S)
    (hr : Function.Injective reg) (hs : Function.Injective stk) (d : State R S)
    (hscratch : d.stacks (stk 3) = []) :
    ∃ e : State R S,
      Eval (.call (ProgramLinking.liftProgram emitFrameProgram reg stk))
        (8 * (d.stacks (stk 1)).length + 12) d e ∧
      e.stacks = Function.update (Function.update d.stacks (stk 1) [])
        (stk 2) (Encoding.frame (d.stacks (stk 1)) ++ d.stacks (stk 2)) ∧
      (∀ i, (¬ ∃ j, reg j = i) → e.regs i = d.regs i) := by
  let a := data (d.regs (reg 0)) (d.regs (reg 1)) (d.regs (reg 2))
    (d.stacks (stk 0)) (d.stacks (stk 1)) (d.stacks (stk 2)) []
  let b := data true true (d.regs (reg 2)) (d.stacks (stk 0)) []
    (Encoding.frame (d.stacks (stk 1)) ++ d.stacks (stk 2)) []
  have ha : a = ⟨d.regs ∘ reg, d.stacks ∘ stk⟩ := by
    apply congrArg₂ StructuredProgram.State.mk
    · funext i; fin_cases i <;> rfl
    · funext i; fin_cases i <;> simp [hscratch]
  have htr := emitFrame_trace (d.stacks (stk 1)) (d.stacks (stk 0)) (d.stacks (stk 2))
    (d.regs (reg 0)) (d.regs (reg 1)) (d.regs (reg 2))
  have he := eval_call_lifted emitFrameProgram reg stk d hr hs (a := a) (b := b) htr
  rw [ha, embed_restrict reg stk hr hs d] at he
  refine ⟨embedState reg stk d b, he, ?_, ?_⟩
  · funext i
    by_cases hi : ∃ j, stk j = i
    · obtain ⟨j, rfl⟩ := hi
      rw [embedState_stack _ _ _ _ hs]
      fin_cases j <;> simp [b, SubexpNormalizeProgram.filterState, hs.eq_iff, hscratch]
    · rw [embedState_stack_frame _ _ _ _ i hi]
      have h1 : i ≠ stk 1 := by intro h; apply hi; exact ⟨1, h.symm⟩
      have h2 : i ≠ stk 2 := by intro h; apply hi; exact ⟨2, h.symm⟩
      simp [h1, h2]
  · exact fun i hi => embedState_register_frame _ _ _ _ i hi


/-- A parser call in an arbitrary surrounding fixed machine. It consumes the
tagged frame and returns the payload without reversing its binary digits. -/
theorem parseFrame_lifted_eval {R S : ℕ} (reg : Fin 3 → Fin R) (stk : Fin 4 → Fin S)
    (hr : Function.Injective reg) (hs : Function.Injective stk) (d : State R S)
    (bits rest : List Bool) (hsource : d.stacks (stk 0) = Encoding.frame bits ++ rest)
    (hpayload : d.stacks (stk 1) = []) (hscratch : d.stacks (stk 3) = []) :
    ∃ e : State R S,
      Eval (.call (ProgramLinking.liftProgram parseFrameProgram reg stk))
        (9 * bits.length + 8) d e ∧
      e.stacks = Function.update (Function.update d.stacks (stk 0) rest) (stk 1) bits ∧
      (∀ i, (¬ ∃ j, reg j = i) → e.regs i = d.regs i) := by
  let a := data (d.regs (reg 0)) (d.regs (reg 1)) (d.regs (reg 2))
    (Encoding.frame bits ++ rest) [] (d.stacks (stk 2)) []
  let b := data false false (d.regs (reg 2)) rest bits (d.stacks (stk 2)) []
  have ha : a = ⟨d.regs ∘ reg, d.stacks ∘ stk⟩ := by
    apply congrArg₂ StructuredProgram.State.mk
    · funext i; fin_cases i <;> rfl
    · funext i; fin_cases i <;>
        simp [hsource, hpayload, hscratch]
  have htr := parseFrame_trace bits rest (d.stacks (stk 2))
    (d.regs (reg 0)) (d.regs (reg 1)) (d.regs (reg 2))
  have he := eval_call_lifted parseFrameProgram reg stk d hr hs (a := a) (b := b) htr
  rw [ha, embed_restrict reg stk hr hs d] at he
  refine ⟨embedState reg stk d b, he, ?_, ?_⟩
  · funext i
    by_cases hi : ∃ j, stk j = i
    · obtain ⟨j, rfl⟩ := hi
      rw [embedState_stack _ _ _ _ hs]
      fin_cases j <;> simp [b, SubexpNormalizeProgram.filterState, hs.eq_iff, hscratch]
    · rw [embedState_stack_frame _ _ _ _ i hi]
      have h0 : i ≠ stk 0 := by intro h; apply hi; exact ⟨0, h.symm⟩
      have h1 : i ≠ stk 1 := by intro h; apply hi; exact ⟨1, h.symm⟩
      simp [h0, h1]
  · exact fun i hi => embedState_register_frame _ _ _ _ i hi

end Sudoku.DPRecordEmitProgram
