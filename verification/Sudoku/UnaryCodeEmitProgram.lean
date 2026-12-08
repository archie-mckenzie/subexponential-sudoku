import OAI.Algorithms.SubexponentialSAT.ListRegisterProgram

/-!
# Native unary literal emission

The counter is a stack of `n` true bits. The fixed program emits the unary
field for `2*n + offset`, in reverse output order, and restores the counter.
Every counter bit is physically popped, copied twice to output, and saved on
scratch; a real transfer restores the source. No source syntax depends on `n`.
-/

namespace Sudoku.UnaryCodeEmitProgram

open OAI.Algorithms.SubexponentialSAT
open BitProgram StructuredCalls

structure Ports (r s : ℕ) where
  source : Fin s
  output : Fin s
  scratch : Fin s
  value : Fin r
  present : Fin r
  source_ne_output : source ≠ output
  source_ne_scratch : source ≠ scratch
  output_ne_scratch : output ≠ scratch
  value_ne_present : value ≠ present

variable {r s : ℕ}

/-- The complete caller frame is retained outside the five named ports. -/
def data (p : Ports r s) (frame : State r s) (v present : Bool)
    (source output scratch : List Bool) : State r s :=
  ⟨Function.update (Function.update frame.regs p.value v) p.present present,
   Function.update (Function.update (Function.update frame.stacks p.source source)
     p.output output) p.scratch scratch⟩

private theorem data_regs (p : Ports r s) (frame : State r s) (v present : Bool)
    (source output scratch : List Bool) :
    (data p frame v present source output scratch).regs p.value = v := by
  simp [data, p.value_ne_present]

private theorem data_present (p : Ports r s) (frame : State r s) (v present : Bool)
    (source output scratch : List Bool) :
    (data p frame v present source output scratch).regs p.present = present := by
  simp [data]

abbrev pop (p : Ports r s) : Cmd r s :=
  .base (.atom (.pop p.source p.value p.present))

abbrev pushOutput (p : Ports r s) : Cmd r s := .base (.atom (.push p.output p.value))
abbrev pushScratch (p : Ports r s) : Cmd r s := .base (.atom (.push p.scratch p.value))
abbrev setValue (p : Ports r s) (b : Bool) : Cmd r s := .base (.atom (.set p.value b))

private theorem pop_eval (p : Ports r s) (frame : State r s)
    (b v present : Bool) (source output scratch : List Bool) :
    Eval (pop p) 1 (data p frame v present (b :: source) output scratch)
      (data p frame b true source output scratch) := by
  have h : (StructuredProgram.Atom.pop p.source p.value p.present).eval
      (data p frame v present (b :: source) output scratch) =
      data p frame b true source output scratch := by
    apply congrArg₂ StructuredProgram.State.mk
    · funext i
      by_cases hp : i = p.present
      · subst i; simp [data, StructuredProgram.Atom.instr, execInstr, readRegs,
          p.source_ne_output, p.source_ne_scratch]
      · by_cases hv : i = p.value
        · subst i; simp [data, StructuredProgram.Atom.instr, execInstr, readRegs,
            hp, p.source_ne_output, p.source_ne_scratch]
        · simp [data, StructuredProgram.Atom.instr, execInstr, readRegs, hp, hv]
    · funext i
      by_cases hs : i = p.source
      · subst i; simp [data, StructuredProgram.Atom.instr, execInstr,
          p.source_ne_output, p.source_ne_scratch]
      · by_cases ho : i = p.output
        · subst i; simp [data, StructuredProgram.Atom.instr, execInstr, hs,
            p.output_ne_scratch]
        · by_cases ht : i = p.scratch
          · subst i; simp [data, StructuredProgram.Atom.instr, execInstr, hs]
          · simp [data, StructuredProgram.Atom.instr, execInstr, hs, ho, ht]
  rw [← h]
  exact .base (.atom _ _)

private theorem pop_nil_eval (p : Ports r s) (frame : State r s)
    (v present : Bool) (output scratch : List Bool) :
    Eval (pop p) 1 (data p frame v present [] output scratch)
      (data p frame false false [] output scratch) := by
  have h : (StructuredProgram.Atom.pop p.source p.value p.present).eval
      (data p frame v present [] output scratch) =
      data p frame false false [] output scratch := by
    apply congrArg₂ StructuredProgram.State.mk
    · funext i
      by_cases hp : i = p.present
      · subst i; simp [data, StructuredProgram.Atom.instr, execInstr, readRegs,
          p.source_ne_output, p.source_ne_scratch]
      · by_cases hv : i = p.value
        · subst i; simp [data, StructuredProgram.Atom.instr, execInstr, readRegs,
            hp, p.source_ne_output, p.source_ne_scratch]
        · simp [data, StructuredProgram.Atom.instr, execInstr, readRegs, hp, hv]
    · funext i
      by_cases hs : i = p.source
      · subst i; simp [data, StructuredProgram.Atom.instr, execInstr,
          p.source_ne_output, p.source_ne_scratch]
      · by_cases ho : i = p.output
        · subst i; simp [data, StructuredProgram.Atom.instr, execInstr, hs,
            p.output_ne_scratch]
        · by_cases ht : i = p.scratch
          · subst i; simp [data, StructuredProgram.Atom.instr, execInstr, hs]
          · simp [data, StructuredProgram.Atom.instr, execInstr, hs, ho, ht]
  rw [← h]
  exact .base (.atom _ _)

private theorem pushOutput_eval (p : Ports r s) (frame : State r s)
    (v present : Bool) (source output scratch : List Bool) :
    Eval (pushOutput p) 1 (data p frame v present source output scratch)
      (data p frame v present source (v :: output) scratch) := by
  have h : (StructuredProgram.Atom.push p.output p.value).eval
      (data p frame v present source output scratch) =
      data p frame v present source (v :: output) scratch := by
    apply congrArg₂ StructuredProgram.State.mk
    · rfl
    · funext i
      by_cases ht : i = p.scratch
      · subst i; simp [data, StructuredProgram.Atom.instr, execInstr,
          Ne.symm p.output_ne_scratch]
      · by_cases ho : i = p.output
        · subst i; simp [data, StructuredProgram.Atom.instr, execInstr,
            ht, p.value_ne_present]
        · simp [data, StructuredProgram.Atom.instr, execInstr, ht, ho]
  rw [← h]
  exact .base (.atom _ _)

private theorem pushScratch_eval (p : Ports r s) (frame : State r s)
    (v present : Bool) (source output scratch : List Bool) :
    Eval (pushScratch p) 1 (data p frame v present source output scratch)
      (data p frame v present source output (v :: scratch)) := by
  have h : (StructuredProgram.Atom.push p.scratch p.value).eval
      (data p frame v present source output scratch) =
      data p frame v present source output (v :: scratch) := by
    apply congrArg₂ StructuredProgram.State.mk
    · rfl
    · funext i
      by_cases ht : i = p.scratch
      · subst i; simp [data, StructuredProgram.Atom.instr, execInstr,
          p.value_ne_present]
      · simp [data, StructuredProgram.Atom.instr, execInstr, ht]
  rw [← h]
  exact .base (.atom _ _)

private theorem setValue_eval (p : Ports r s) (frame : State r s)
    (b v present : Bool) (source output scratch : List Bool) :
    Eval (setValue p b) 1 (data p frame v present source output scratch)
      (data p frame b present source output scratch) := by
  have h : (StructuredProgram.Atom.set p.value b).eval
      (data p frame v present source output scratch) =
      data p frame b present source output scratch := by
    apply congrArg₂ StructuredProgram.State.mk
    · funext i
      by_cases hp : i = p.present
      · subst i; simp [data, StructuredProgram.Atom.instr, execInstr,
          Ne.symm p.value_ne_present]
      · by_cases hv : i = p.value
        · subst i; simp [data, StructuredProgram.Atom.instr, execInstr, hp]
        · simp [data, StructuredProgram.Atom.instr, execInstr, hp, hv]
    · rfl
  rw [← h]
  exact .base (.atom _ _)

def body (p : Ports r s) : Cmd r s :=
  .seq (pushOutput p) (.seq (pushOutput p) (.seq (pushScratch p) (pop p)))

def loop (p : Ports r s) : Cmd r s := .while p.present (body p)

private def afterPop (p : Ports r s) (frame : State r s) :
    ℕ → List Bool → List Bool → State r s
  | 0, output, scratch => data p frame false false [] output scratch
  | n + 1, output, scratch =>
      data p frame true true (List.replicate n true) output scratch

private theorem pop_counter (p : Ports r s) (frame : State r s)
    (n : ℕ) (v present : Bool) (output scratch : List Bool) :
    Eval (pop p) 1 (data p frame v present (List.replicate n true) output scratch)
      (afterPop p frame n output scratch) := by
  cases n with
  | zero => exact pop_nil_eval p frame v present output scratch
  | succ n => exact pop_eval p frame true v present (List.replicate n true) output scratch

private theorem loop_eval (p : Ports r s) (frame : State r s)
    (n : ℕ) (output scratch : List Bool) :
    Eval (loop p) (5 * n + 1) (afterPop p frame n output scratch)
      (data p frame false false []
        (List.replicate (2 * n) true ++ output)
        (List.replicate n true ++ scratch)) := by
  induction n generalizing output scratch with
  | zero =>
    simpa [loop, afterPop, data] using
      (Eval.while_false (test := p.present) (body := body p)
        (a := data p frame false false [] output scratch)
        (data_present p frame false false [] output scratch))
  | succ n ih =>
    have hb := (pushOutput_eval p frame true true (List.replicate n true) output scratch).seq
      ((pushOutput_eval p frame true true (List.replicate n true) (true :: output) scratch).seq
      ((pushScratch_eval p frame true true (List.replicate n true)
        (true :: true :: output) scratch).seq
      (pop_counter p frame n true true (true :: true :: output) (true :: scratch))))
    have hl := ih (true :: true :: output) (true :: scratch)
    have h := Eval.while_true (test := p.present) (body := body p)
      (a := afterPop p frame (n + 1) output scratch)
      (data_present p frame true true (List.replicate n true) output scratch)
      hb hl
    have hc : (1 + (1 + (1 + 1))) + (5 * n + 1) + 1 = 5 * (n + 1) + 1 := by omega
    have hout : List.replicate (2 * n) true ++ true :: true :: output =
        List.replicate (2 * (n + 1)) true ++ output := by
      rw [show 2 * (n + 1) = 2 * n + 2 by omega, List.replicate_add]
      simp [List.append_assoc]
    have hscratch : List.replicate n true ++ true :: scratch =
        List.replicate (n + 1) true ++ scratch := by
      rw [List.replicate_add]
      simp [List.append_assoc]
    simpa only [loop, body, hc, hout, hscratch] using h

/-- The offset is part of the fixed source syntax. Only offsets zero through
three are needed for a counter transition's four literals. -/
def suffix (p : Ports r s) : ℕ → Cmd r s
  | 0 => pushOutput p
  | k + 1 => .seq (setValue p true)
      (.seq (pushOutput p) (.seq (setValue p false) (suffix p k)))

private theorem suffix_eval (p : Ports r s) (frame : State r s)
    (offset : ℕ) (output scratch : List Bool) :
    Eval (suffix p offset) (3 * offset + 1)
      (data p frame false false [] output scratch)
      (data p frame false false []
        (false :: (List.replicate offset true ++ output)) scratch) := by
  induction offset generalizing output with
  | zero => exact pushOutput_eval p frame false false [] output scratch
  | succ k ih =>
    have h := (setValue_eval p frame true false false [] output scratch).seq
      ((pushOutput_eval p frame true false [] output scratch).seq
      ((setValue_eval p frame false true false [] (true :: output) scratch).seq
        (ih (true :: output))))
    have heq : List.replicate k true ++ true :: output =
        List.replicate (k + 1) true ++ output := by
      rw [List.replicate_add]
      simp [List.append_assoc]
    simpa only [suffix, heq, show 1 + (1 + (1 + (3 * k + 1))) =
      3 * (k + 1) + 1 by omega] using h

/-- The syntax is fixed once the five ports and the literal offset are fixed. -/
def command (p : Ports r s) (offset : ℕ) : Cmd r s :=
  .seq (pop p) (.seq (loop p) (.seq (suffix p offset)
    (.call (StackRoutines.transferProgram p.scratch p.source p.value p.present))))

/-- Exact native execution, preserving the counter and the caller frame. -/
theorem command_eval (p : Ports r s) (frame : State r s)
    (n : ℕ) (offset : ℕ) (v present : Bool) (output : List Bool) :
    Eval (command p offset) (8 * n + 6 + 3 * offset)
      (data p frame v present (List.replicate n true) output [])
      (data p frame false false (List.replicate n true)
        ((Encoding.encodeNat (2 * n + offset)).reverse ++ output) []) := by
  let out := false :: (List.replicate offset true ++
    (List.replicate (2 * n) true ++ output))
  have ht : Eval
      (.call (StackRoutines.transferProgram p.scratch p.source p.value p.present))
      (3 * n + 3)
      (data p frame false false [] out (List.replicate n true))
      (data p frame false false (List.replicate n true) out []) := by
    apply Eval.call
    have h := ListRegisterProgram.transfer_run p.scratch p.source p.value p.present
      p.source_ne_scratch.symm p.value_ne_present
      (data p frame false false [] out (List.replicate n true)).regs
      (data p frame false false [] out (List.replicate n true)).stacks
    have hs : StackRoutines.transferStacks p.scratch p.source
        (data p frame false false [] out (List.replicate n true)).stacks =
        (data p frame false false (List.replicate n true) out []).stacks := by
      funext i
      by_cases hsource : i = p.source
      · subst i
        simp [data, StackRoutines.transferStacks, p.source_ne_scratch,
          p.source_ne_output]
      · by_cases htmp : i = p.scratch
        · subst i
          simp [data, StackRoutines.transferStacks, hsource]
        · by_cases hout : i = p.output
          · subst i
            simp [data, StackRoutines.transferStacks, hsource, htmp]
          · simp [data, StackRoutines.transferStacks, hsource, htmp, hout]
    have hr : readRegs (data p frame false false [] out (List.replicate n true)).regs
        p.value p.present none =
        (data p frame false false (List.replicate n true) out []).regs := by
      funext i
      by_cases hp : i = p.present
      · subst i; simp [data, readRegs]
      · by_cases hv : i = p.value
        · subst i; simp [data, readRegs, hp]
        · simp [data, readRegs, hp, hv]
    rw [hs, hr] at h
    simpa [ListRegisterProgram.Run, StructuredProgram.State.withPC, data] using h
  have hpop := pop_counter p frame n v present output []
  have hlo := loop_eval p frame n output []
  simp only [List.append_nil] at hlo
  have hsu := suffix_eval p frame offset
    (List.replicate (2 * n) true ++ output) (List.replicate n true)
  have h := hpop.seq (hlo.seq (hsu.seq ht))
  have hnat : (Encoding.encodeNat (2 * n + offset)).reverse ++ output = out := by
    simp only [out, Encoding.encodeNat, List.reverse_append, List.reverse_replicate,
      List.reverse_cons, List.reverse_nil, List.nil_append, List.singleton_append]
    rw [show 2 * n + offset = offset + 2 * n by omega]
    rw [List.replicate_add]
    simp only [List.cons_append, List.append_assoc]
  have hc : 1 + (5 * n + 1 + (3 * offset + 1 + (3 * n + 3))) =
      8 * n + 6 + 3 * offset := by omega
  simpa only [command, List.append_nil, hc, ← hnat] using h

/-- The ambient store interface changes only the output and two read registers. -/
def result (p : Ports r s) (d : State r s) (n offset : ℕ) : State r s :=
  ⟨readRegs d.regs p.value p.present none,
   Function.update d.stacks p.output
     ((Encoding.encodeNat (2 * n + offset)).reverse ++ d.stacks p.output)⟩

theorem eval (p : Ports r s) (d : State r s) (n offset : ℕ)
    (hsource : d.stacks p.source = List.replicate n true)
    (hscratch : d.stacks p.scratch = []) :
    Eval (command p offset) (8 * n + 6 + 3 * offset) d (result p d n offset) := by
  have hin : data p d (d.regs p.value) (d.regs p.present)
      (List.replicate n true) (d.stacks p.output) [] = d := by
    rw [← hsource, ← hscratch]
    apply congrArg₂ StructuredProgram.State.mk
    · funext i
      by_cases hp : i = p.present
      · subst i; simp [data]
      · by_cases hv : i = p.value
        · subst i; simp [data, hp]
        · simp [data, hp, hv]
    · funext i
      by_cases ht : i = p.scratch
      · subst i; simp [data]
      · by_cases ho : i = p.output
        · subst i; simp [data, ht]
        · by_cases hs : i = p.source
          · subst i; simp [data, ht, ho]
          · simp [data, ht, ho, hs]
  have hout : data p d false false (List.replicate n true)
      ((Encoding.encodeNat (2 * n + offset)).reverse ++ d.stacks p.output) [] =
      result p d n offset := by
    apply congrArg₂ StructuredProgram.State.mk
    · funext i
      simp [data, result, readRegs]
    · funext i
      by_cases ht : i = p.scratch
      · subst i
        simp [data, result, Ne.symm p.output_ne_scratch, hscratch]
      · by_cases ho : i = p.output
        · subst i; simp [data, result, ht]
        · by_cases hs : i = p.source
          · subst i; simp [data, result, ht, ho, hsource]
          · simp [data, result, ht, ho, hs]
  simpa only [hin, hout] using
    command_eval p d n offset (d.regs p.value) (d.regs p.present) (d.stacks p.output)

def program (p : Ports r s) (offset : ℕ) :=
  StructuredCalls.compiled (command p offset) p.source p.output

theorem trace (p : Ports r s) (frame : State r s)
    (n : ℕ) (offset : ℕ) (v present : Bool) (output : List Bool) :
    Trace (program p offset) (8 * n + 7 + 3 * offset)
      ((data p frame v present (List.replicate n true) output []).withPC
        (some (program p offset).entry))
      ((data p frame false false (List.replicate n true)
        ((Encoding.encodeNat (2 * n + offset)).reverse ++ output) []).withPC none) := by
  simpa only [program, show 8 * n + 6 + 3 * offset + 1 =
      8 * n + 7 + 3 * offset by omega] using
    StructuredCalls.compiled_halt_trace
      (command_eval p frame n offset v present output) p.source p.output

theorem primitive (p : Ports r s) (frame : State r s)
    (n : ℕ) (offset : ℕ) (v present : Bool) (output : List Bool) :
    Computation.RunsIn (BitProgram.primitive (program p offset)).step
      (primitiveOverhead (program p offset) * (8 * n + 7 + 3 * offset))
      (primitiveCfg (program p offset)
        ((data p frame v present (List.replicate n true) output []).withPC
          (some (program p offset).entry)))
      (primitiveCfg (program p offset)
        ((data p frame false false (List.replicate n true)
          ((Encoding.encodeNat (2 * n + offset)).reverse ++ output) []).withPC none)) :=
  primitive_trace _ (trace p frame n offset v present output)

end Sudoku.UnaryCodeEmitProgram
