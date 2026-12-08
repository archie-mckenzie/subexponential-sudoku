import Sudoku.SerializationWire
import OAI.Algorithms.SubexponentialSAT.StructuredCalls

/-!
# A measured reversed clause-record emitter

This fixed loop consumes stack 26 and prepends the reverse of its outer
list tag and escape frame to stack 1. Every branch and single-bit stack
instruction is counted. All other stacks retain their original contents.
-/

namespace Sudoku.CanonicalRecordEmitter

open OAI.Algorithms.SubexponentialSAT
open BitProgram StructuredCalls SerializationWire

abbrev Data := State 15 40
abbrev Code := Cmd 15 40

def data (base : Data) (value present : Bool) (input output : List Bool) : Data :=
  ⟨Function.update (Function.update (Function.update base.regs 2 true) 0 value) 1 present,
    Function.update (Function.update base.stacks 26 input) 1 output⟩

def after (base : Data) (input output : List Bool) : Data :=
  data base (input.head?.getD false) input.head?.isSome input.tail output

abbrev atom (a : StructuredProgram.Atom 15 40) : Code := .base (.atom a)
abbrev pop : Code := atom (.pop 26 0 1)
abbrev pushTrue : Code := atom (.push 1 2)
abbrev pushValue : Code := atom (.push 1 0)
abbrev round : Code := .seq pushTrue (.seq pushValue pop)
abbrev loop : Code := .while 1 round
abbrev setup : Code := .seq (atom (.set 2 true)) (.seq pushTrue pop)
abbrev finish : Code := .seq (atom (.set 0 false)) pushValue
def command : Code := .seq setup (.seq loop finish)

theorem pop_eval (base : Data) (v p : Bool) (input output : List Bool) :
    Eval pop 1 (data base v p input output) (after base input output) := by
  have h : (StructuredProgram.Atom.pop (r := 15) (s := 40) 26 0 1).eval
      (data base v p input output) = after base input output := by
    apply congrArg₂ StructuredProgram.State.mk
    · funext i
      by_cases h0 : i = 0 <;> by_cases h1 : i = 1 <;> by_cases h2 : i = 2 <;>
        simp [StructuredProgram.Atom.eval, StructuredProgram.Atom.instr,
          StructuredProgram.State.ofCfg, StructuredProgram.State.withPC, execInstr,
          data, after, readRegs, h0, h1, h2]
    · funext i
      by_cases hs : i = 26 <;> by_cases ho : i = 1 <;>
        simp [StructuredProgram.Atom.eval, StructuredProgram.Atom.instr,
          StructuredProgram.State.ofCfg, StructuredProgram.State.withPC, execInstr,
          data, after, hs, ho]
  rw [← h]
  exact .base (.atom _ _)

theorem pushTrue_eval (base : Data) (v p : Bool) (input output : List Bool) :
    Eval pushTrue 1 (data base v p input output) (data base v p input (true :: output)) := by
  have h : (StructuredProgram.Atom.push (r := 15) (s := 40) 1 2).eval
      (data base v p input output) = data base v p input (true :: output) := by
    apply congrArg₂ StructuredProgram.State.mk
    · rfl
    · funext i
      by_cases ho : i = 1 <;>
        simp [StructuredProgram.Atom.eval, StructuredProgram.Atom.instr,
          StructuredProgram.State.ofCfg, StructuredProgram.State.withPC, execInstr, data, ho]
  rw [← h]
  exact .base (.atom _ _)

theorem pushValue_eval (base : Data) (v p : Bool) (input output : List Bool) :
    Eval pushValue 1 (data base v p input output) (data base v p input (v :: output)) := by
  have h : (StructuredProgram.Atom.push (r := 15) (s := 40) 1 0).eval
      (data base v p input output) = data base v p input (v :: output) := by
    apply congrArg₂ StructuredProgram.State.mk
    · rfl
    · funext i
      by_cases ho : i = 1 <;>
        simp [StructuredProgram.Atom.eval, StructuredProgram.Atom.instr,
          StructuredProgram.State.ofCfg, StructuredProgram.State.withPC, execInstr, data, ho]
  rw [← h]
  exact .base (.atom _ _)

theorem round_eval (base : Data) (v : Bool) (input output : List Bool) :
    Eval round 3 (data base v true input output)
      (after base input (v :: true :: output)) :=
  (pushTrue_eval base v true input output).seq
    ((pushValue_eval base v true input (true :: output)).seq
      (pop_eval base v true input (v :: true :: output)))

theorem loop_eval (base : Data) (input output : List Bool) :
    Eval loop (4 * input.length + 1) (after base input output)
      (data base false false [] ((escape input).reverse ++ output)) := by
  induction input generalizing output with
  | nil =>
    simpa [loop, after, escape] using
      (Eval.while_false (test := (1 : Fin 15)) (body := round)
        (a := data base false false [] output) (by simp [data]))
  | cons b bs ih =>
    have h := Eval.while_true (test := (1 : Fin 15)) (body := round)
      (a := after base (b :: bs) output) (by simp [after, data])
      (round_eval base b bs output) (ih (b :: true :: output))
    have hc : 3 + (4 * bs.length + 1) + 1 = 4 * (b :: bs).length + 1 := by
      simp only [List.length_cons]
      omega
    rw [hc] at h
    simpa only [loop, escape_cons, List.reverse_cons, List.append_assoc,
      List.singleton_append, List.cons_append, List.nil_append] using h

theorem setup_eval (d : Data) :
    Eval setup 3 d (after d (d.stacks 26) (true :: d.stacks 1)) := by
  have h := (Eval.base (StructuredProgram.Eval.atom (.set (2 : Fin 15) true) d)).seq
    ((Eval.base (StructuredProgram.Eval.atom (.push (1 : Fin 40) (2 : Fin 15)) _)).seq
      (Eval.base (StructuredProgram.Eval.atom (.pop (26 : Fin 40) (0 : Fin 15) 1) _)))
  convert h using 1
  apply congrArg₂ StructuredProgram.State.mk
  · funext i
    by_cases h0 : i = 0 <;> by_cases h1 : i = 1 <;> by_cases h2 : i = 2 <;>
      simp [StructuredProgram.Atom.eval, StructuredProgram.Atom.instr,
        StructuredProgram.State.ofCfg, StructuredProgram.State.withPC, execInstr,
        data, after, readRegs, h0, h1, h2]
  · funext i
    by_cases hs : i = 26 <;> by_cases ho : i = 1 <;>
      simp [StructuredProgram.Atom.eval, StructuredProgram.Atom.instr,
        StructuredProgram.State.ofCfg, StructuredProgram.State.withPC, execInstr,
        data, after, hs, ho]

theorem finish_eval (base : Data) (output : List Bool) :
    Eval finish 2 (data base false false [] output)
      (data base false false [] (false :: output)) := by
  have hs : (StructuredProgram.Atom.set (r := 15) (s := 40) 0 false).eval
      (data base false false [] output) = data base false false [] output := by
    apply congrArg₂ StructuredProgram.State.mk
    · funext i
      by_cases h0 : i = 0 <;> by_cases h1 : i = 1 <;> by_cases h2 : i = 2 <;>
        simp [StructuredProgram.Atom.eval, StructuredProgram.Atom.instr,
          StructuredProgram.State.ofCfg, StructuredProgram.State.withPC, execInstr,
          data, h0, h1, h2]
    · rfl
  have he := Eval.base (StructuredProgram.Eval.atom
    (StructuredProgram.Atom.set (r := 15) (s := 40) 0 false) (data base false false [] output))
  rw [hs] at he
  exact he.seq (pushValue_eval base false false [] output)

def result (d : Data) : Data :=
  data d false false [] (((true :: Encoding.frame (d.stacks 26)).reverse) ++ d.stacks 1)

/-- Exact charged execution, with no implementation or running-time premise. -/
theorem command_eval (d : Data) :
    Eval command (4 * (d.stacks 26).length + 6) d (result d) := by
  have h := (setup_eval d).seq
    ((loop_eval d (d.stacks 26) (true :: d.stacks 1)).seq
      (finish_eval d ((escape (d.stacks 26)).reverse ++ true :: d.stacks 1)))
  have hc : 3 + ((4 * (d.stacks 26).length + 1) + 2) =
      4 * (d.stacks 26).length + 6 := by omega
  rw [hc] at h
  simpa only [command, result, frame_eq, List.reverse_cons, List.reverse_append,
    List.reverse_singleton, List.singleton_append, List.append_assoc,
    List.cons_append, List.reverse_nil, List.nil_append] using h

theorem result_stacks (d : Data) :
    (result d).stacks = Function.update (Function.update d.stacks 26 []) 1
      (((true :: Encoding.frame (d.stacks 26)).reverse) ++ d.stacks 1) := rfl

theorem result_source (d : Data) : (result d).stacks 26 = [] := by simp [result, data]

theorem result_output (d : Data) : (result d).stacks 1 =
    ((true :: Encoding.frame (d.stacks 26)).reverse) ++ d.stacks 1 := by simp [result, data]

theorem result_frame (d : Data) (i : Fin 40) (hs : i ≠ 26) (ho : i ≠ 1) :
    (result d).stacks i = d.stacks i := by simp [result, data, hs, ho]

end Sudoku.CanonicalRecordEmitter
