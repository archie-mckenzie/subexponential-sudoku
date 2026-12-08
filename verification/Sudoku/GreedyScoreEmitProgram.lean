import OAI.Algorithms.SubexponentialSAT.StructuredCalls
import OAI.Algorithms.SubexponentialSAT.Encoding
import OAI.Algorithms.SubexponentialSAT.SubexpScanPrimitives

/-!
A fixed bit program emits one framed unary score record. Its input word may
contain arbitrary bits: only the number of bits matters. Each input bit is
consumed and emitted as an escaped false bit, as required by the minimum
selector's unary payload format. The record is prepended in reverse order
so repeated calls can stream records into one accumulator.
-/

namespace Sudoku.GreedyScoreEmitProgram

open OAI.Algorithms.SubexponentialSAT
open BitProgram StructuredCalls

abbrev Data := State 3 2
abbrev Code := Cmd 3 2

def data (v p c : Bool) (input output : List Bool) : Data :=
  ⟨![v, p, c], ![input, output]⟩

abbrev atom (a : StructuredProgram.Atom 3 2) : Code := .base (.atom a)
abbrev pop : Code := atom (.pop 0 0 1)
abbrev emitBit : Code := .seq (atom (.set 0 false))
  (.seq (atom (.push 1 2)) (atom (.push 1 0)))
abbrev body : Code := .seq emitBit pop
abbrev loop : Code := .while 1 body
abbrev command : Code := .seq (atom (.set 2 true))
  (.seq (atom (.push 1 2)) (.seq pop (.seq loop (atom (.push 1 0)))))

/-- The unframed escaped prefix for a unary score. -/
def escapedZeros : ℕ → List Bool
  | 0 => []
  | n + 1 => true :: false :: escapedZeros n

def record (n : ℕ) : List Bool := true :: Encoding.frame (List.replicate n false)

private theorem state_ext {a b : Data} (hr : a.regs = b.regs)
    (hs : a.stacks = b.stacks) : a = b := by
  cases a
  cases b
  cases hr
  cases hs
  rfl

private theorem pop_eval (v p c : Bool) (input output : List Bool) :
    Eval pop 1 (data v p c input output)
      (data (input.head?.getD false) input.head?.isSome c input.tail output) := by
  have h := Eval.base (StructuredProgram.Eval.atom
    (StructuredProgram.Atom.pop (r := 3) (s := 2) 0 0 1) (data v p c input output))
  convert h using 1
  apply state_ext
  · funext i
    fin_cases i <;> simp [data, StructuredProgram.Atom.eval, StructuredProgram.Atom.instr,
      StructuredProgram.State.ofCfg, execInstr, readRegs]
  · funext i
    fin_cases i <;> simp [data, StructuredProgram.Atom.eval, StructuredProgram.Atom.instr,
      StructuredProgram.State.ofCfg, execInstr]

private theorem setValue_eval (v p c b : Bool) (input output : List Bool) :
    Eval (atom (.set 0 b)) 1 (data v p c input output) (data b p c input output) := by
  have h := Eval.base (StructuredProgram.Eval.atom
    (StructuredProgram.Atom.set (r := 3) (s := 2) 0 b) (data v p c input output))
  convert h using 1
  apply state_ext
  · funext i
    fin_cases i <;> simp [data, StructuredProgram.Atom.eval, StructuredProgram.Atom.instr,
      StructuredProgram.State.ofCfg, execInstr]
  · rfl

private theorem setConstant_eval (v p c : Bool) (input output : List Bool) :
    Eval (atom (.set 2 true)) 1 (data v p c input output)
      (data v p true input output) := by
  have h := Eval.base (StructuredProgram.Eval.atom
    (StructuredProgram.Atom.set (r := 3) (s := 2) 2 true) (data v p c input output))
  convert h using 1
  apply state_ext
  · funext i
    fin_cases i <;> simp [data, StructuredProgram.Atom.eval, StructuredProgram.Atom.instr,
      StructuredProgram.State.ofCfg, execInstr]
  · rfl

private theorem pushConstant_eval (v p c : Bool) (input output : List Bool) :
    Eval (atom (.push 1 2)) 1 (data v p c input output)
      (data v p c input (c :: output)) := by
  have h := Eval.base (StructuredProgram.Eval.atom
    (StructuredProgram.Atom.push (r := 3) (s := 2) 1 2) (data v p c input output))
  convert h using 1
  apply state_ext
  · rfl
  · funext i
    fin_cases i <;> simp [data, StructuredProgram.Atom.eval, StructuredProgram.Atom.instr,
      StructuredProgram.State.ofCfg, execInstr]

private theorem pushValue_eval (v p c : Bool) (input output : List Bool) :
    Eval (atom (.push 1 0)) 1 (data v p c input output)
      (data v p c input (v :: output)) := by
  have h := Eval.base (StructuredProgram.Eval.atom
    (StructuredProgram.Atom.push (r := 3) (s := 2) 1 0) (data v p c input output))
  convert h using 1
  apply state_ext
  · rfl
  · funext i
    fin_cases i <;> simp [data, StructuredProgram.Atom.eval, StructuredProgram.Atom.instr,
      StructuredProgram.State.ofCfg, execInstr]

private theorem emitBit_eval (v p : Bool) (input output : List Bool) :
    Eval emitBit 3 (data v p true input output)
      (data false p true input (false :: true :: output)) := by
  exact (setValue_eval v p true false input output).seq
    ((pushConstant_eval false p true input output).seq
      (pushValue_eval false p true input (true :: output)))

private theorem loop_eval (input output : List Bool) :
    Eval loop (5 * input.length + 1)
      (data (input.head?.getD false) input.head?.isSome true input.tail output)
      (data false false true [] ((escapedZeros input.length).reverse ++ output)) := by
  induction input generalizing output with
  | nil => exact Eval.while_false rfl
  | cons b input ih =>
    have hb := (emitBit_eval b true input output).seq
      (pop_eval false true true input (false :: true :: output))
    have hl := Eval.while_true rfl hb (ih (false :: true :: output))
    convert hl using 1 <;>
      (try simp [escapedZeros, List.reverse_cons, List.append_assoc]) <;> omega

theorem frame_replicate (n : ℕ) :
    Encoding.frame (List.replicate n false) = escapedZeros n ++ [false] := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, escapedZeros, ih]

/-- Every source instruction, including guards and frame delimiters, is counted. -/
theorem command_eval (v p c : Bool) (input output : List Bool) :
    Eval command (5 * input.length + 5) (data v p c input output)
      (data false false true [] ((record input.length).reverse ++ output)) := by
  have h₁ := setConstant_eval v p c input output
  have h₂ := pushConstant_eval v p true input output
  have h₃ := pop_eval v p true input (true :: output)
  have h₄ := loop_eval input (true :: output)
  have h₅ := pushValue_eval false false true []
    ((escapedZeros input.length).reverse ++ true :: output)
  have h := h₁.seq (h₂.seq (h₃.seq (h₄.seq h₅)))
  convert h using 1 <;>
    (try simp [record, frame_replicate, List.reverse_cons, List.reverse_append,
      List.append_assoc]) <;> omega

abbrev program := StructuredCalls.compiled command 0 1

/-- The finite control table has no size parameter. -/
theorem program_trace (v p c : Bool) (input output : List Bool) :
    Trace program (5 * input.length + 6)
      ((data v p c input output).withPC (some program.entry))
      ((data false false true [] ((record input.length).reverse ++ output)).withPC none) := by
  simpa [Nat.add_assoc] using StructuredCalls.compiled_halt_trace
    (command_eval v p c input output) 0 1

/-- Fixed port relocation preserves every unassigned caller stack/register. -/
theorem lifted_call {R S : ℕ} (register : Fin 3 → Fin R) (stack : Fin 2 → Fin S)
    (frame : State R S) (hr : Function.Injective register) (hs : Function.Injective stack)
    (v p c : Bool) (input output : List Bool) :
    Eval (.call (ProgramLinking.liftProgram program register stack))
      (5 * input.length + 6)
      (embedState register stack frame (data v p c input output))
      (embedState register stack frame
        (data false false true [] ((record input.length).reverse ++ output))) :=
  eval_call_lifted program register stack frame hr hs (program_trace v p c input output)

/-- An ordinary caller-state endpoint for the score writer. The port maps
remain abstract until this call theorem has been checked. -/
def callResult {R S : ℕ} (reg : Fin 3 → Fin R) (stk : Fin 2 → Fin S)
    (d : State R S) : State R S :=
  ⟨Function.update (readRegs d.regs (reg 0) (reg 1) none) (reg 2) true,
    Function.update (Function.update d.stacks (stk 0) []) (stk 1)
      ((record (d.stacks (stk 0)).length).reverse ++ d.stacks (stk 1))⟩

/-- The concrete instruction execution has an exact ordinary update
endpoint. Specializing this theorem never unfolds `Function.extend`. -/
theorem call_eval {R S : ℕ} (reg : Fin 3 → Fin R) (stk : Fin 2 → Fin S)
    (hr : Function.Injective reg) (hs : Function.Injective stk) (d : State R S) :
    Eval (.call (ProgramLinking.liftProgram program reg stk))
      (5 * (d.stacks (stk 0)).length + 6) d (callResult reg stk d) := by
  let a := data (d.regs (reg 0)) (d.regs (reg 1)) (d.regs (reg 2))
    (d.stacks (stk 0)) (d.stacks (stk 1))
  let b := data false false true []
    ((record (d.stacks (stk 0)).length).reverse ++ d.stacks (stk 1))
  have ha : embedState reg stk d a = d := by
    apply SubexpScanPrimitives.embedState_eq reg stk hr hs
    · intro i; fin_cases i <;> rfl
    · intro i; fin_cases i <;> rfl
    · intro i hi; rfl
    · intro i hi; rfl
  have hb : embedState reg stk d b = callResult reg stk d := by
    apply SubexpScanPrimitives.embedState_eq reg stk hr hs
    · intro i
      fin_cases i <;> simp [callResult, b, data, readRegs, hr.eq_iff]
    · intro i
      fin_cases i <;> simp [callResult, b, data, hs.eq_iff]
    · intro i hi
      have h0 : i ≠ reg 0 := fun h => hi ⟨0, h.symm⟩
      have h1 : i ≠ reg 1 := fun h => hi ⟨1, h.symm⟩
      have h2 : i ≠ reg 2 := fun h => hi ⟨2, h.symm⟩
      simp [callResult, readRegs, h0, h1, h2]
    · intro i hi
      have h0 : i ≠ stk 0 := fun h => hi ⟨0, h.symm⟩
      have h1 : i ≠ stk 1 := fun h => hi ⟨1, h.symm⟩
      simp [callResult, h0, h1]
  have h := lifted_call reg stk d hr hs (d.regs (reg 0)) (d.regs (reg 1))
    (d.regs (reg 2)) (d.stacks (stk 0)) (d.stacks (stk 1))
  rw [ha, hb] at h
  exact h

end Sudoku.GreedyScoreEmitProgram
