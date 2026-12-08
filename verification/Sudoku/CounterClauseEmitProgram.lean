import Sudoku.UnaryCodeEmitProgram
import Sudoku.SerializationWire

/-!
# Fixed schedules for native counter clauses

A schedule contains only compile-time counter ports and literal offsets.
Runtime counter values are read from unary stacks by the proved native emitter.
The Sudoku producer instantiates the two unit clauses and four transition
clauses with constant schedules; no runtime input is used to build syntax.
-/

namespace Sudoku.CounterClauseEmitProgram

open OAI.Algorithms.SubexponentialSAT
open BitProgram StructuredCalls

structure Ports (r s : ℕ) where
  output : Fin s
  scratch : Fin s
  value : Fin r
  present : Fin r
  output_ne_scratch : output ≠ scratch
  value_ne_present : value ≠ present

variable {r s : ℕ}

abbrev Counter (p : Ports r s) :=
  {i : Fin s // i ≠ p.output ∧ i ≠ p.scratch}

abbrev Field (p : Ports r s) := Counter p × ℕ

def unaryPorts (p : Ports r s) (src : Counter p) : UnaryCodeEmitProgram.Ports r s where
  source := src.val
  output := p.output
  scratch := p.scratch
  value := p.value
  present := p.present
  source_ne_output := src.property.1
  source_ne_scratch := src.property.2
  output_ne_scratch := p.output_ne_scratch
  value_ne_present := p.value_ne_present

/-- The only mutable boundary data are the two work registers and output.
The frame contains every counter and the empty scratch stack. -/
def data (p : Ports r s) (frame : State r s) (v present : Bool)
    (output : List Bool) : State r s :=
  ⟨Function.update (Function.update frame.regs p.value v) p.present present,
   Function.update frame.stacks p.output output⟩

theorem data_counter (p : Ports r s) (frame : State r s) (v present : Bool)
    (output : List Bool) (src : Counter p) :
    (data p frame v present output).stacks src.val = frame.stacks src.val := by
  simp [data, src.property.1]

theorem data_scratch (p : Ports r s) (frame : State r s) (v present : Bool)
    (output : List Bool) :
    (data p frame v present output).stacks p.scratch = frame.stacks p.scratch := by
  simp [data, p.output_ne_scratch.symm]

private theorem unary_data (p : Ports r s) (frame : State r s) (src : Counter p)
    (n : ℕ) (hn : frame.stacks src.val = List.replicate n true)
    (ht : frame.stacks p.scratch = []) (v present : Bool) (output : List Bool) :
    UnaryCodeEmitProgram.data (unaryPorts p src) frame v present
      (List.replicate n true) output [] = data p frame v present output := by
  apply congrArg₂ StructuredProgram.State.mk
  · rfl
  · funext i
    by_cases ho : i = p.output
    · subst i
      simp [UnaryCodeEmitProgram.data, unaryPorts, data, p.output_ne_scratch]
    · by_cases ht' : i = p.scratch
      · subst i
        simp [UnaryCodeEmitProgram.data, unaryPorts, data, ho, ht]
      · by_cases hs : i = src.val
        · subst i
          simp [UnaryCodeEmitProgram.data, unaryPorts, data, ho, ht', hn]
        · simp [UnaryCodeEmitProgram.data, unaryPorts, data, ho, ht', hs]

def setValue (p : Ports r s) (b : Bool) : Cmd r s :=
  .base (.atom (.set p.value b))

def setPresent (p : Ports r s) (b : Bool) : Cmd r s :=
  .base (.atom (.set p.present b))

def pushValue (p : Ports r s) : Cmd r s := .base (.atom (.push p.output p.value))

theorem setValue_eval (p : Ports r s) (frame : State r s) (b v present : Bool)
    (output : List Bool) :
    Eval (setValue p b) 1 (data p frame v present output)
      (data p frame b present output) := by
  have h : (StructuredProgram.Atom.set p.value b).eval (data p frame v present output) =
      data p frame b present output := by
    apply congrArg₂ StructuredProgram.State.mk
    · funext i
      by_cases hp : i = p.present
      · subst i
        simp [data, StructuredProgram.Atom.eval, StructuredProgram.State.ofCfg,
          StructuredProgram.Atom.instr, execInstr, p.value_ne_present.symm]
      · by_cases hv : i = p.value
        · subst i
          simp [data, StructuredProgram.Atom.eval, StructuredProgram.State.ofCfg,
            StructuredProgram.Atom.instr, execInstr, hp]
        · simp [data, StructuredProgram.Atom.eval, StructuredProgram.State.ofCfg,
            StructuredProgram.Atom.instr, execInstr, hp, hv]
    · rfl
  rw [← h]
  exact .base (.atom _ _)

theorem setPresent_eval (p : Ports r s) (frame : State r s) (b v present : Bool)
    (output : List Bool) :
    Eval (setPresent p b) 1 (data p frame v present output)
      (data p frame v b output) := by
  have h : (StructuredProgram.Atom.set p.present b).eval (data p frame v present output) =
      data p frame v b output := by
    apply congrArg₂ StructuredProgram.State.mk
    · funext i
      by_cases hp : i = p.present
      · subst i
        simp [data, StructuredProgram.Atom.eval, StructuredProgram.State.ofCfg,
          StructuredProgram.Atom.instr, execInstr]
      · simp [data, StructuredProgram.Atom.eval, StructuredProgram.State.ofCfg,
          StructuredProgram.Atom.instr, execInstr, hp]
    · rfl
  rw [← h]
  exact .base (.atom _ _)

theorem pushValue_eval (p : Ports r s) (frame : State r s) (v present : Bool)
    (output : List Bool) :
    Eval (pushValue p) 1 (data p frame v present output)
      (data p frame v present (v :: output)) := by
  have h : (StructuredProgram.Atom.push p.output p.value).eval
      (data p frame v present output) = data p frame v present (v :: output) := by
    apply congrArg₂ StructuredProgram.State.mk
    · rfl
    · funext i
      by_cases ho : i = p.output
      · subst i
        simp [data, StructuredProgram.Atom.eval, StructuredProgram.State.ofCfg,
          StructuredProgram.Atom.instr, execInstr, p.value_ne_present]
      · simp [data, StructuredProgram.Atom.eval, StructuredProgram.State.ofCfg,
          StructuredProgram.Atom.instr, execInstr, ho]
  rw [← h]
  exact .base (.atom _ _)

/-- A physical constant-bit write followed by a complete work-register reset. -/
def pushBit (p : Ports r s) (b : Bool) : Cmd r s :=
  .seq (setValue p b) (.seq (pushValue p)
    (.seq (setValue p false) (setPresent p false)))

theorem pushBit_eval (p : Ports r s) (frame : State r s) (b v present : Bool)
    (output : List Bool) :
    Eval (pushBit p b) 4 (data p frame v present output)
      (data p frame false false (b :: output)) := by
  exact (setValue_eval p frame b v present output).seq
    ((pushValue_eval p frame b present output).seq
      ((setValue_eval p frame false b present (b :: output)).seq
        (setPresent_eval p frame false false present (b :: output))))

def reset (p : Ports r s) : Cmd r s :=
  .seq (setValue p false) (setPresent p false)

theorem reset_eval (p : Ports r s) (frame : State r s) (v present : Bool)
    (output : List Bool) :
    Eval (reset p) 2 (data p frame v present output)
      (data p frame false false output) :=
  (setValue_eval p frame false v present output).seq
    (setPresent_eval p frame false false present output)

def fieldCode (values : Fin s → ℕ) {p : Ports r s} (f : Field p) : ℕ :=
  2 * values f.1.val + f.2

def fieldCost (values : Fin s → ℕ) {p : Ports r s} (f : Field p) : ℕ :=
  8 * values f.1.val + 6 + 3 * f.2

def emitField (p : Ports r s) (f : Field p) : Cmd r s :=
  UnaryCodeEmitProgram.command (unaryPorts p f.1) f.2

theorem emitField_eval (p : Ports r s) (frame : State r s) (values : Fin s → ℕ)
    (f : Field p) (hf : frame.stacks f.1.val = List.replicate (values f.1.val) true)
    (ht : frame.stacks p.scratch = []) (v present : Bool) (output : List Bool) :
    Eval (emitField p f) (fieldCost values f) (data p frame v present output)
      (data p frame false false
        ((Encoding.encodeNat (fieldCode values f)).reverse ++ output)) := by
  simpa only [emitField, fieldCost, fieldCode, unary_data p frame f.1 _ hf ht] using
    UnaryCodeEmitProgram.command_eval (unaryPorts p f.1) frame
      (values f.1.val) f.2 v present output

/-- Compile-time field schedules; input numeric values never occur here. -/
def emitFields (p : Ports r s) : List (Field p) → Cmd r s
  | [] => pushBit p false
  | f :: fs => .seq (pushBit p true) (.seq (emitField p f) (emitFields p fs))

def fieldsCost (values : Fin s → ℕ) {p : Ports r s} : List (Field p) → ℕ
  | [] => 4
  | f :: fs => 4 + fieldCost values f + fieldsCost values fs

theorem emitFields_eval (p : Ports r s) (frame : State r s) (values : Fin s → ℕ)
    (fields : List (Field p))
    (hf : ∀ f ∈ fields, frame.stacks f.1.val = List.replicate (values f.1.val) true)
    (ht : frame.stacks p.scratch = []) (v present : Bool) (output : List Bool) :
    Eval (emitFields p fields) (fieldsCost values fields)
      (data p frame v present output)
      (data p frame false false
        ((SerializationWire.rawList Encoding.encodeNat
          (fields.map (fieldCode values))).reverse ++ output)) := by
  induction fields generalizing v present output with
  | nil => simpa [emitFields, fieldsCost, SerializationWire.rawList] using
      pushBit_eval p frame false v present output
  | cons f fs ih =>
    have hpush := pushBit_eval p frame true v present output
    have hemit := emitField_eval p frame values f (hf f List.mem_cons_self) ht
      false false (true :: output)
    have hrest := ih (fun g hg => hf g (List.mem_cons_of_mem _ hg))
      false false ((Encoding.encodeNat (fieldCode values f)).reverse ++ true :: output)
    have h := hpush.seq (hemit.seq hrest)
    simpa only [emitFields, fieldsCost, SerializationWire.rawList, List.map_cons,
      List.reverse_cons, List.reverse_append, List.append_assoc, List.singleton_append,
      Nat.add_assoc] using h

def clauseCodes (values : Fin s → ℕ) {p : Ports r s} (fields : List (Field p)) :
    List ℕ := fields.map (fieldCode values)

def clauseRecord (codes : List ℕ) : List Bool :=
  true :: SerializationWire.rawList Encoding.encodeNat codes

def emitClause (p : Ports r s) (fields : List (Field p)) : Cmd r s :=
  .seq (pushBit p true) (emitFields p fields)

def clauseCost (values : Fin s → ℕ) {p : Ports r s} (fields : List (Field p)) : ℕ :=
  4 + fieldsCost values fields

theorem emitClause_eval (p : Ports r s) (frame : State r s) (values : Fin s → ℕ)
    (fields : List (Field p))
    (hf : ∀ f ∈ fields, frame.stacks f.1.val = List.replicate (values f.1.val) true)
    (ht : frame.stacks p.scratch = []) (v present : Bool) (output : List Bool) :
    Eval (emitClause p fields) (clauseCost values fields)
      (data p frame v present output)
      (data p frame false false
        ((clauseRecord (clauseCodes values fields)).reverse ++ output)) := by
  have h := (pushBit_eval p frame true v present output).seq
    (emitFields_eval p frame values fields hf ht false false (true :: output))
  simpa only [emitClause, clauseCost, clauseRecord, clauseCodes,
    List.reverse_cons, List.append_assoc, List.singleton_append] using h

/-- A finite static clause schedule. Recursion compiles that schedule, not
the runtime list of incidence rows. -/
def emitClauses (p : Ports r s) : List (List (Field p)) → Cmd r s
  | [] => reset p
  | fields :: rest => .seq (emitClause p fields) (emitClauses p rest)

def clausesCost (values : Fin s → ℕ) {p : Ports r s} : List (List (Field p)) → ℕ
  | [] => 2
  | fields :: rest => clauseCost values fields + clausesCost values rest

def fragment (codes : List (List ℕ)) : List Bool := codes.flatMap clauseRecord

theorem rawList_eq_fragment (codes : List (List ℕ)) :
    SerializationWire.rawList (SerializationWire.rawList Encoding.encodeNat) codes =
      fragment codes ++ [false] := by
  induction codes with
  | nil => rfl
  | cons c cs ih => simp [SerializationWire.rawList, fragment, clauseRecord, ih,
      List.append_assoc]

theorem emitClauses_eval (p : Ports r s) (frame : State r s) (values : Fin s → ℕ)
    (clauses : List (List (Field p)))
    (hf : ∀ fields ∈ clauses, ∀ f ∈ fields,
      frame.stacks f.1.val = List.replicate (values f.1.val) true)
    (ht : frame.stacks p.scratch = []) (v present : Bool) (output : List Bool) :
    Eval (emitClauses p clauses) (clausesCost values clauses)
      (data p frame v present output)
      (data p frame false false
        ((fragment (clauses.map (clauseCodes values))).reverse ++ output)) := by
  induction clauses generalizing v present output with
  | nil => simpa [emitClauses, clausesCost, fragment] using
      reset_eval p frame v present output
  | cons fields rest ih =>
    have hfirst := emitClause_eval p frame values fields
      (hf fields List.mem_cons_self) ht v present output
    have hrest := ih (fun fs hfs => hf fs (List.mem_cons_of_mem _ hfs))
      false false ((clauseRecord (clauseCodes values fields)).reverse ++ output)
    have h := hfirst.seq hrest
    simpa only [emitClauses, clausesCost, fragment, List.map_cons,
      List.flatMap_cons, List.reverse_append, List.append_assoc] using h

theorem fieldsCost_eq (p : Ports r s) (values : Fin s → ℕ) (fields : List (Field p)) :
    fieldsCost values fields = 4 +
      (fields.map (fun f => 8 * values f.1.val + 10 + 3 * f.2)).sum := by
  induction fields with
  | nil => rfl
  | cons f fs ih => simp only [fieldsCost, fieldCost, List.map_cons, List.sum_cons, ih]; omega

theorem clausesCost_eq (p : Ports r s) (values : Fin s → ℕ)
    (clauses : List (List (Field p))) :
    clausesCost values clauses = 2 + (clauses.map (clauseCost values)).sum := by
  induction clauses with
  | nil => rfl
  | cons f fs ih => simp only [clausesCost, List.map_cons, List.sum_cons, ih]; omega

def program (p : Ports r s) (clauses : List (List (Field p))) :=
  StructuredCalls.compiled (emitClauses p clauses) p.output p.output

/-- The compiler factor is fixed with the static schedule and port assignment. -/
theorem emitClauses_primitive (p : Ports r s) (frame : State r s)
    (values : Fin s → ℕ) (clauses : List (List (Field p)))
    (hf : ∀ fields ∈ clauses, ∀ f ∈ fields,
      frame.stacks f.1.val = List.replicate (values f.1.val) true)
    (ht : frame.stacks p.scratch = []) (v present : Bool) (output : List Bool) :
    let prog := program p clauses
    Computation.RunsIn (BitProgram.primitive prog).step
      (BitProgram.primitiveOverhead prog * (clausesCost values clauses + 1))
      (BitProgram.primitiveCfg prog
        ((data p frame v present output).withPC (some prog.entry)))
      (BitProgram.primitiveCfg prog
        ((data p frame false false
          ((fragment (clauses.map (clauseCodes values))).reverse ++ output)).withPC none)) :=
  StructuredCalls.primitive_execution
    (emitClauses_eval p frame values clauses hf ht v present output) p.output p.output

end Sudoku.CounterClauseEmitProgram
