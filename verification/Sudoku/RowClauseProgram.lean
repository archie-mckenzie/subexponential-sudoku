import Sudoku.UnaryCodeEmitProgram
import Sudoku.CounterClauseEmitProgram
import Sudoku.RowBufferProgram
import Sudoku.SerializationWire
import OAI.Algorithms.SubexponentialSAT.ListRegisterProgram

/-!
# Native generation of the sequential-counter CNF

The input is a unary original-variable count followed by unescaped incidence
rows. Counters and indices are words on Boolean stacks. The source program is
fixed: all syntax below depends only on its fixed ports and clause templates.
-/

namespace Sudoku.RowClauseProgram

open OAI.Algorithms.SubexponentialSAT
open BitProgram StructuredCalls SerializationWire

abbrev Code := Cmd 2 8
abbrev Data := State 2 8

/-- Registers used by the reader and all called stack routines. -/
def regs (v p : Bool) : Fin 2 → Bool := ![v, p]

/-- A reader-local view retaining all unnamed stacks. -/
def readData (target : Fin 8) (frame : Fin 8 → List Bool)
    (v p : Bool) (input counter : List Bool) : Data :=
  ⟨regs v p, Function.update (Function.update frame 0 input) target counter⟩

abbrev pop : Code := .base (.atom (.pop 0 0 1))
abbrev pushCounter (target : Fin 8) : Code := .base (.atom (.push target 0))

private theorem pop_readData (target : Fin 8) (ht : target ≠ 0)
    (frame : Fin 8 → List Bool) (v p b : Bool) (input counter : List Bool) :
    Eval pop 1 (readData target frame v p (b :: input) counter)
      (readData target frame b true input counter) := by
  have he : (StructuredProgram.Atom.pop (r := 2) (s := 8) 0 0 1).eval
      (readData target frame v p (b :: input) counter) =
        readData target frame b true input counter := by
    apply congrArg₂ StructuredProgram.State.mk
    · funext i
      fin_cases i <;> simp [StructuredProgram.Atom.eval, StructuredProgram.Atom.instr,
        StructuredProgram.State.ofCfg, readData, regs, execInstr, readRegs, ht, Ne.symm ht]
    · funext i
      by_cases hi : i = target
      · subst i
        simp [StructuredProgram.Atom.eval, StructuredProgram.Atom.instr,
          StructuredProgram.State.ofCfg, readData, execInstr, ht, Ne.symm ht]
      · by_cases hz : i = 0
        · subst i
          simp [StructuredProgram.Atom.eval, StructuredProgram.Atom.instr,
            StructuredProgram.State.ofCfg, readData, execInstr, ht, Ne.symm ht]
        · simp [StructuredProgram.Atom.eval, StructuredProgram.Atom.instr,
            StructuredProgram.State.ofCfg, readData, execInstr, ht, hi, hz]
  rw [← he]
  exact .base (.atom _ _)

private theorem push_readData (target : Fin 8) (frame : Fin 8 → List Bool)
    (p : Bool) (input counter : List Bool) :
    Eval (pushCounter target) 1 (readData target frame true p input counter)
      (readData target frame true p input (true :: counter)) := by
  have he : (StructuredProgram.Atom.push (r := 2) (s := 8) target 0).eval
      (readData target frame true p input counter) =
        readData target frame true p input (true :: counter) := by
    apply congrArg₂ StructuredProgram.State.mk
    · rfl
    · funext i
      by_cases hi : i = target
      · subst i
        simp [StructuredProgram.Atom.eval, StructuredProgram.Atom.instr,
          StructuredProgram.State.ofCfg, readData, regs, execInstr]
      · simp [StructuredProgram.Atom.eval, StructuredProgram.Atom.instr,
          StructuredProgram.State.ofCfg, readData, regs, execInstr, hi]
  rw [← he]
  exact .base (.atom _ _)

def readLoop (target : Fin 8) : Code := .while 0 (.seq (pushCounter target) pop)
def readNat (target : Fin 8) : Code := .seq pop (readLoop target)

private def afterFirst (target : Fin 8) (frame : Fin 8 → List Bool)
    (rest counter : List Bool) : ℕ → Data
  | 0 => readData target frame false true rest counter
  | n + 1 => readData target frame true true (Encoding.encodeNat n ++ rest) counter

private theorem pop_nat (target : Fin 8) (ht : target ≠ 0)
    (frame : Fin 8 → List Bool) (v p : Bool) (n : ℕ) (rest counter : List Bool) :
    Eval pop 1 (readData target frame v p (Encoding.encodeNat n ++ rest) counter)
      (afterFirst target frame rest counter n) := by
  cases n with
  | zero => simpa [Encoding.encodeNat, afterFirst] using
      pop_readData target ht frame v p false rest counter
  | succ n => simpa [Encoding.encodeNat, afterFirst, List.replicate_succ] using
      pop_readData target ht frame v p true (Encoding.encodeNat n ++ rest) counter

private theorem readLoop_eval (target : Fin 8) (ht : target ≠ 0)
    (frame : Fin 8 → List Bool) (n : ℕ) (rest counter : List Bool) :
    Eval (readLoop target) (3 * n + 1)
      (afterFirst target frame rest counter n)
      (readData target frame false true rest (List.replicate n true ++ counter)) := by
  induction n generalizing counter with
  | zero => simpa [readLoop, afterFirst, readData, regs] using
      (Eval.while_false (test := (0 : Fin 2))
        (body := .seq (pushCounter target) pop)
        (a := readData target frame false true rest counter) rfl)
  | succ n ih =>
    have hb := (push_readData target frame true (Encoding.encodeNat n ++ rest) counter).seq
      (pop_nat target ht frame true true n rest (true :: counter))
    have he := Eval.while_true (test := (0 : Fin 2))
      (body := .seq (pushCounter target) pop)
      (a := afterFirst target frame rest counter (n + 1)) rfl hb (ih (true :: counter))
    have hc : 1 + 1 + (3 * n + 1) + 1 = 3 * (n + 1) + 1 := by omega
    rw [hc] at he
    simpa [readLoop, List.replicate_succ', List.append_assoc] using he

/-- Unary parsing charges every pop, loop guard, and counter push. -/
theorem readNat_eval (target : Fin 8) (ht : target ≠ 0)
    (frame : Fin 8 → List Bool) (v p : Bool) (n : ℕ) (rest counter : List Bool) :
    Eval (readNat target) (3 * n + 2)
      (readData target frame v p (Encoding.encodeNat n ++ rest) counter)
      (readData target frame false true rest (List.replicate n true ++ counter)) := by
  have he := (pop_nat target ht frame v p n rest counter).seq
    (readLoop_eval target ht frame n rest counter)
  have hc : 1 + (3 * n + 1) = 3 * n + 2 := by omega
  simpa only [readNat, hc] using he

/-- Main invariant. Stack1 is reserved for the final forward output. -/
def data (v p : Bool) (input reversed : List Bool) (a base x : ℕ) : Data :=
  ⟨regs v p,
    ![input, [], reversed, List.replicate a true, List.replicate base true,
      [], List.replicate x true, []]⟩

def setPush (dst : Fin 8) (b : Bool) : Code :=
  .seq (.base (.atom (.set 0 b))) (.base (.atom (.push dst 0)))

abbrev copyBase : Code := .call (StackRoutines.copyProgram 3 4 7 0 1)
abbrev clearBase : Code := .call (StackRoutines.clearProgram 4 0 1)
abbrev clearInputIndex : Code := .call (StackRoutines.clearProgram 6 0 1)

abbrev emitPorts : CounterClauseEmitProgram.Ports 2 8 where
  output := 2
  scratch := 7
  value := 0
  present := 1
  output_ne_scratch := by decide
  value_ne_present := by decide

abbrev counterA : CounterClauseEmitProgram.Counter emitPorts := ⟨3, by decide⟩
abbrev counterP : CounterClauseEmitProgram.Counter emitPorts := ⟨4, by decide⟩
abbrev counterX : CounterClauseEmitProgram.Counter emitPorts := ⟨6, by decide⟩

/-- These finite schedules are compile-time constants. -/
def unitSchedule : List (List (CounterClauseEmitProgram.Field emitPorts)) :=
  [[(counterP, 0)], [(counterA, 1)]]

def transitionSchedule : List (List (CounterClauseEmitProgram.Field emitPorts)) :=
  [[(counterP, 0), (counterP, 3)],
   [(counterX, 0), (counterP, 3)],
   [(counterX, 1), (counterP, 1), (counterP, 2)],
   [(counterX, 0), (counterP, 0)]]

abbrev emitUnits : Code := CounterClauseEmitProgram.emitClauses emitPorts unitSchedule
abbrev emitTransition : Code :=
  CounterClauseEmitProgram.emitClauses emitPorts transitionSchedule

abbrev bufferPorts : RowBufferProgram.Ports 2 8 where
  value := 0
  present := 1
  source := 0
  buffer := 5
  counter := 3
  value_ne_present := by decide
  source_ne_buffer := by decide
  source_ne_counter := by decide
  buffer_ne_counter := by decide

abbrev bufferRow : Code := RowBufferProgram.command bufferPorts

def transitionItem : Code :=
  .seq (readNat 6) (.seq emitTransition (.seq clearInputIndex (.seq (setPush 4 true) pop)))

def transitionLoop : Code := .while 0 transitionItem
def scanTransitions : Code := .seq pop transitionLoop

def row : Code :=
  .seq copyBase (.seq bufferRow (.seq emitUnits
    (.seq scanTransitions (.seq clearBase (setPush 3 true)))))

def rowItem : Code := .seq row pop
def rowLoop : Code := .while 0 rowItem
def scanRows : Code := .seq pop rowLoop

/-- Reverse the physically generated payload, then consume the final counter
to prepend the ambient-variable header. This avoids a whole-input prepass. -/
def finish : Code :=
  .seq (setPush 2 false)
    (.seq (.call (StackRoutines.transferProgram 2 1 0 1))
      (.seq (setPush 1 false) (.call (StackRoutines.transferProgram 3 1 0 1))))

/-- One fixed source program for every incidence matrix. -/
def command : Code := .seq (readNat 3) (.seq scanRows finish)

def transitionCodes (x p : ℕ) : List (List ℕ) :=
  [[2 * p, 2 * p + 3], [2 * x, 2 * p + 3],
    [2 * x + 1, 2 * p + 1, 2 * p + 2], [2 * x, 2 * p]]

def emitTransitions : ℕ → List ℕ → List (List ℕ)
  | _, [] => []
  | base, x :: xs => transitionCodes x base ++ emitTransitions (base + 1) xs

def emitRow (base : ℕ) (xs : List ℕ) : List (List ℕ) :=
  [[2 * base], [2 * (base + xs.length) + 1]] ++ emitTransitions base xs

def emitRows : ℕ → List (List ℕ) → List (List ℕ)
  | _, [] => []
  | base, xs :: rest => emitRow base xs ++ emitRows (base + xs.length + 1) rest

def finalBase : ℕ → List (List ℕ) → ℕ
  | base, [] => base
  | base, xs :: rest => finalBase (base + xs.length + 1) rest

def transitionLoopCost : ℕ → List ℕ → ℕ
  | _, [] => 1
  | base, x :: xs => 48 * base + 29 * x + 163 + transitionLoopCost (base + 1) xs

def rowCost (base : ℕ) (xs : List ℕ) : ℕ :=
  25 * base + 6 * xs.sum + 23 * xs.length + 61 + transitionLoopCost base xs

def rowLoopCost : ℕ → List (List ℕ) → ℕ
  | _, [] => 1
  | base, xs :: rest => rowCost base xs + 2 + rowLoopCost (base + xs.length + 1) rest

abbrev fragment := CounterClauseEmitProgram.fragment

private theorem pop_data (b v p : Bool) (input output : List Bool) (a base x : ℕ) :
    Eval pop 1 (data v p (b :: input) output a base x)
      (data b true input output a base x) := by
  have he : (StructuredProgram.Atom.pop (r := 2) (s := 8) 0 0 1).eval
      (data v p (b :: input) output a base x) = data b true input output a base x := by
    apply congrArg₂ StructuredProgram.State.mk
    · funext i; fin_cases i <;> simp [StructuredProgram.Atom.eval,
        StructuredProgram.Atom.instr, StructuredProgram.State.ofCfg, data, regs,
        execInstr, readRegs]
    · funext i; fin_cases i <;> simp [StructuredProgram.Atom.eval,
        StructuredProgram.Atom.instr, StructuredProgram.State.ofCfg, data, execInstr]
  rw [← he]
  exact .base (.atom _ _)

private theorem readData_global (frameInput input output : List Bool)
    (a base x : ℕ) (v p : Bool) :
    readData 3 (data false false frameInput output 0 base x).stacks v p input
      (List.replicate a true) = data v p input output a base x := by
  apply congrArg₂ StructuredProgram.State.mk
  · rfl
  · funext i; fin_cases i <;> simp [readData, data]

private theorem readData_index (frameInput input output : List Bool)
    (a base x : ℕ) (v p : Bool) :
    readData 6 (data false false frameInput output a base 0).stacks v p input
      (List.replicate x true) = data v p input output a base x := by
  apply congrArg₂ StructuredProgram.State.mk
  · rfl
  · funext i; fin_cases i <;> simp [readData, data]

theorem readGlobal_eval (n a base x : ℕ) (v p : Bool) (rest output : List Bool) :
    Eval (readNat 3) (3 * n + 2)
      (data v p (Encoding.encodeNat n ++ rest) output a base x)
      (data false true rest output (n + a) base x) := by
  have he := readNat_eval 3 (by decide)
    (data false false [] output 0 base x).stacks v p n rest (List.replicate a true)
  simpa only [← List.replicate_add, readData_global] using he

theorem readIndex_eval (n a base : ℕ) (v p : Bool) (rest output : List Bool) :
    Eval (readNat 6) (3 * n + 2)
      (data v p (Encoding.encodeNat n ++ rest) output a base 0)
      (data false true rest output a base n) := by
  have he := readNat_eval 6 (by decide)
    (data false false [] output a base 0).stacks v p n rest []
  have hzero := readData_index [] (Encoding.encodeNat n ++ rest) output a base 0 v p
  simp only [List.replicate_zero] at hzero
  simpa only [hzero, List.append_nil, readData_index] using he

private theorem setPush_eval (dst : Fin 8) (b : Bool) (d : Data) :
    Eval (setPush dst b) 2 d
      ⟨Function.update d.regs 0 b, Function.update d.stacks dst (b :: d.stacks dst)⟩ := by
  have he := (Eval.base (StructuredProgram.Eval.atom (.set 0 b) d)).seq
    (Eval.base (StructuredProgram.Eval.atom (.push dst 0)
      ((StructuredProgram.Atom.set 0 b).eval d)))
  simpa [setPush, StructuredProgram.Atom.eval, StructuredProgram.Atom.instr,
    StructuredProgram.State.ofCfg, execInstr] using he

theorem incrementP_eval (v p : Bool) (input output : List Bool) (a base x : ℕ) :
    Eval (setPush 4 true) 2 (data v p input output a base x)
      (data true p input output a (base + 1) x) := by
  convert setPush_eval 4 true (data v p input output a base x) using 1
  apply congrArg₂ StructuredProgram.State.mk
  · funext i; fin_cases i <;> simp [data, regs]
  · funext i; fin_cases i <;> simp [data, List.replicate_succ]

theorem incrementA_eval (v p : Bool) (input output : List Bool) (a base x : ℕ) :
    Eval (setPush 3 true) 2 (data v p input output a base x)
      (data true p input output (a + 1) base x) := by
  convert setPush_eval 3 true (data v p input output a base x) using 1
  apply congrArg₂ StructuredProgram.State.mk
  · funext i; fin_cases i <;> simp [data, regs]
  · funext i; fin_cases i <;> simp [data, List.replicate_succ]

theorem copyBase_eval (v p : Bool) (input output : List Bool) (a x : ℕ) :
    Eval copyBase (7 * a + 5) (data v p input output a 0 x)
      (data false false input output a a x) := by
  have hr : readRegs (data v p input output a 0 x).regs 0 1 none =
      (data false false input output a a x).regs := by
    funext i; fin_cases i <;> simp [data, regs, readRegs]
  have hs : StackRoutines.copyStacks 3 4 (data v p input output a 0 x).stacks =
      (data false false input output a a x).stacks := by
    funext i; fin_cases i <;> simp [data, StackRoutines.copyStacks]
  have hl : ((data v p input output a 0 x).stacks 3).length = a := by simp [data]
  apply Eval.call
  simpa only [ListRegisterProgram.Run, hr, hs, hl, StructuredProgram.State.withPC] using
    (ListRegisterProgram.copy_run 3 4 7 0 1 (by decide) (by decide) (by decide)
      (by decide) (data v p input output a 0 x).regs
      (data v p input output a 0 x).stacks rfl)

theorem clearBase_eval (v p : Bool) (input output : List Bool) (a base x : ℕ) :
    Eval clearBase (2 * base + 3) (data v p input output a base x)
      (data false false input output a 0 x) := by
  have hr : readRegs (data v p input output a base x).regs 0 1 none =
      (data false false input output a 0 x).regs := by
    funext i; fin_cases i <;> simp [data, regs, readRegs]
  have hs : StackRoutines.clearStacks 4 (data v p input output a base x).stacks =
      (data false false input output a 0 x).stacks := by
    funext i; fin_cases i <;> simp [data, StackRoutines.clearStacks]
  have hl : ((data v p input output a base x).stacks 4).length = base := by simp [data]
  apply Eval.call
  simpa only [ListRegisterProgram.Run, hr, hs, hl, StructuredProgram.State.withPC] using
    (ListRegisterProgram.clear_run 4 0 1 (data v p input output a base x).regs
      (data v p input output a base x).stacks)

theorem clearIndex_eval (v p : Bool) (input output : List Bool) (a base x : ℕ) :
    Eval clearInputIndex (2 * x + 3) (data v p input output a base x)
      (data false false input output a base 0) := by
  have hr : readRegs (data v p input output a base x).regs 0 1 none =
      (data false false input output a base 0).regs := by
    funext i; fin_cases i <;> simp [data, regs, readRegs]
  have hs : StackRoutines.clearStacks 6 (data v p input output a base x).stacks =
      (data false false input output a base 0).stacks := by
    funext i; fin_cases i <;> simp [data, StackRoutines.clearStacks]
  have hl : ((data v p input output a base x).stacks 6).length = x := by simp [data]
  apply Eval.call
  simpa only [ListRegisterProgram.Run, hr, hs, hl, StructuredProgram.State.withPC] using
    (ListRegisterProgram.clear_run 6 0 1 (data v p input output a base x).regs
      (data v p input output a base x).stacks)

private theorem emitData_eq (v₀ p₀ v p : Bool) (input oldOutput output : List Bool)
    (a base x : ℕ) :
    CounterClauseEmitProgram.data emitPorts (data v₀ p₀ input oldOutput a base x)
      v p output = data v p input output a base x := by
  apply congrArg₂ StructuredProgram.State.mk
  · funext i; fin_cases i <;> simp [CounterClauseEmitProgram.data, emitPorts, data, regs]
  · funext i; fin_cases i <;> simp [CounterClauseEmitProgram.data, emitPorts, data]

def counterValues (a base x : ℕ) : Fin 8 → ℕ := ![0, 0, 0, a, base, 0, x, 0]

theorem emitUnits_eval (v p : Bool) (input output : List Bool) (a base x : ℕ) :
    Eval emitUnits (8 * base + 8 * a + 41) (data v p input output a base x)
      (data false false input
        ((fragment [[2 * base], [2 * a + 1]]).reverse ++ output) a base x) := by
  have hf : ∀ fields ∈ unitSchedule, ∀ f ∈ fields,
      (data false false input [] a base x).stacks f.1.val =
        List.replicate (counterValues a base x f.1.val) true := by
    intro fields hfields f hf
    simp only [unitSchedule, List.mem_cons, List.not_mem_nil, or_false] at hfields
    rcases hfields with rfl | rfl
    all_goals
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      subst f
      rfl
  have hc : CounterClauseEmitProgram.clausesCost (counterValues a base x)
      unitSchedule = 8 * base + 8 * a + 41 := by
    simp [CounterClauseEmitProgram.clausesCost, CounterClauseEmitProgram.clauseCost,
      CounterClauseEmitProgram.fieldsCost, CounterClauseEmitProgram.fieldCost,
      unitSchedule, counterValues, counterA, counterP]
    omega
  have hs : unitSchedule.map (CounterClauseEmitProgram.clauseCodes
      (counterValues a base x)) = [[2 * base], [2 * a + 1]] := by
    simp [CounterClauseEmitProgram.clauseCodes, CounterClauseEmitProgram.fieldCode,
      unitSchedule, counterValues, counterA, counterP]
  have he := CounterClauseEmitProgram.emitClauses_eval emitPorts
    (data false false input [] a base x) (counterValues a base x) unitSchedule
    hf rfl v p output
  simpa only [emitUnits, hc, hs, emitData_eq] using he

theorem emitTransition_eval (v p : Bool) (input output : List Bool) (a base x : ℕ) :
    Eval emitTransition (48 * base + 24 * x + 154) (data v p input output a base x)
      (data false false input
        ((fragment (transitionCodes x base)).reverse ++ output) a base x) := by
  have hf : ∀ fields ∈ transitionSchedule, ∀ f ∈ fields,
      (data false false input [] a base x).stacks f.1.val =
        List.replicate (counterValues a base x f.1.val) true := by
    intro fields hfields f hf
    simp only [transitionSchedule, List.mem_cons, List.not_mem_nil, or_false] at hfields
    rcases hfields with rfl | rfl | rfl | rfl
    all_goals
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | h
      · rfl
      · first
        | (subst f; rfl)
        | (rcases h with rfl | rfl <;> rfl)
  have hc : CounterClauseEmitProgram.clausesCost (counterValues a base x)
      transitionSchedule = 48 * base + 24 * x + 154 := by
    simp [CounterClauseEmitProgram.clausesCost, CounterClauseEmitProgram.clauseCost,
      CounterClauseEmitProgram.fieldsCost, CounterClauseEmitProgram.fieldCost,
      transitionSchedule, counterValues, counterX, counterP]
    omega
  have hs : transitionSchedule.map (CounterClauseEmitProgram.clauseCodes
      (counterValues a base x)) = transitionCodes x base := by
    simp [CounterClauseEmitProgram.clauseCodes, CounterClauseEmitProgram.fieldCode,
      transitionSchedule, transitionCodes, counterValues, counterX, counterP]
  have he := CounterClauseEmitProgram.emitClauses_eval emitPorts
    (data false false input [] a base x) (counterValues a base x) transitionSchedule
    hf rfl v p output
  simpa only [emitTransition, hc, hs, emitData_eq] using he

private theorem bufferData_eq (v₀ p₀ v p : Bool) (frameInput input output : List Bool)
    (a base x : ℕ) :
    RowBufferProgram.state bufferPorts (data v₀ p₀ frameInput output 0 base x)
      v p input [] (List.replicate a true) = data v p input output a base x := by
  apply congrArg₂ StructuredProgram.State.mk
  · funext i; fin_cases i <;> simp [RowBufferProgram.state, bufferPorts, data, regs]
  · funext i; fin_cases i <;> simp [RowBufferProgram.state, bufferPorts, data]

theorem bufferRow_eval (xs : List ℕ) (v p : Bool) (rest output : List Bool)
    (a base x : ℕ) :
    Eval bufferRow (6 * xs.sum + 13 * xs.length + 9)
      (data v p (rawList Encoding.encodeNat xs ++ rest) output a base x)
      (data false false (rawList Encoding.encodeNat xs ++ rest) output
        (a + xs.length) base x) := by
  simpa only [bufferRow, RowBufferProgram.instructionCost, bufferData_eq] using
    RowBufferProgram.command_eval_unary bufferPorts
      (data false false [] output 0 base x) xs a v p rest

private def afterInputTag (xs : List ℕ) (rest output : List Bool) (a base : ℕ) : Data :=
  match xs with
  | [] => data false true rest output a base 0
  | x :: xs => data true true
      (Encoding.encodeNat x ++ rawList Encoding.encodeNat xs ++ rest) output a base 0

private theorem pop_inputList (xs : List ℕ) (v p : Bool)
    (rest output : List Bool) (a base : ℕ) :
    Eval pop 1 (data v p (rawList Encoding.encodeNat xs ++ rest) output a base 0)
      (afterInputTag xs rest output a base) := by
  cases xs with
  | nil => simpa [rawList, afterInputTag] using pop_data false v p rest output a base 0
  | cons x xs =>
      simpa [rawList, afterInputTag, List.append_assoc] using
        (pop_data true v p (Encoding.encodeNat x ++ rawList Encoding.encodeNat xs ++ rest)
          output a base 0)

theorem transitionLoop_eval (xs : List ℕ) (a base : ℕ) (rest output : List Bool) :
    Eval transitionLoop (transitionLoopCost base xs) (afterInputTag xs rest output a base)
      (data false true rest ((fragment (emitTransitions base xs)).reverse ++ output)
        a (base + xs.length) 0) := by
  induction xs generalizing base output with
  | nil => simpa [transitionLoop, transitionLoopCost, afterInputTag, data, regs,
      emitTransitions, fragment, CounterClauseEmitProgram.fragment] using
      (Eval.while_false (test := (0 : Fin 2)) (body := transitionItem)
        (a := data false true rest output a base 0) rfl)
  | cons x xs ih =>
    let nextOutput := (fragment (transitionCodes x base)).reverse ++ output
    have hread := readIndex_eval x a base true true
      (rawList Encoding.encodeNat xs ++ rest) output
    have hemit := emitTransition_eval false true
      (rawList Encoding.encodeNat xs ++ rest) output a base x
    have hclear := clearIndex_eval false false
      (rawList Encoding.encodeNat xs ++ rest) nextOutput a base x
    have hinc := incrementP_eval false false
      (rawList Encoding.encodeNat xs ++ rest) nextOutput a base 0
    have hpop := pop_inputList xs true false rest nextOutput a (base + 1)
    have hb := hread.seq (hemit.seq (hclear.seq (hinc.seq hpop)))
    have he := Eval.while_true (test := (0 : Fin 2)) (body := transitionItem)
      (a := afterInputTag (x :: xs) rest output a base) rfl
      (by simpa only [transitionItem, afterInputTag, List.append_assoc] using hb)
      (ih (base + 1) nextOutput)
    have hc : (3 * x + 2 + (48 * base + 24 * x + 154 +
        (2 * x + 3 + (2 + 1)))) + transitionLoopCost (base + 1) xs + 1 =
        transitionLoopCost base (x :: xs) := by
      simp only [transitionLoopCost]
      omega
    rw [hc] at he
    simpa [transitionLoop, transitionItem, emitTransitions, nextOutput,
      fragment, CounterClauseEmitProgram.fragment, List.flatMap_append,
      List.reverse_append, List.append_assoc, Nat.add_assoc, Nat.add_comm,
      Nat.add_left_comm] using he

theorem scanTransitions_eval (xs : List ℕ) (v p : Bool)
    (rest output : List Bool) (a base : ℕ) :
    Eval scanTransitions (transitionLoopCost base xs + 1)
      (data v p (rawList Encoding.encodeNat xs ++ rest) output a base 0)
      (data false true rest ((fragment (emitTransitions base xs)).reverse ++ output)
        a (base + xs.length) 0) := by
  have he := (pop_inputList xs v p rest output a base).seq
    (transitionLoop_eval xs a base rest output)
  simpa only [scanTransitions, Nat.add_comm] using he

theorem row_eval (xs : List ℕ) (v p : Bool) (rest output : List Bool) (base : ℕ) :
    Eval row (rowCost base xs)
      (data v p (rawList Encoding.encodeNat xs ++ rest) output base 0 0)
      (data true false rest ((fragment (emitRow base xs)).reverse ++ output)
        (base + xs.length + 1) 0 0) := by
  let unitOutput := (fragment [[2 * base], [2 * (base + xs.length) + 1]]).reverse ++ output
  let nextOutput := (fragment (emitTransitions base xs)).reverse ++ unitOutput
  have hc := copyBase_eval v p (rawList Encoding.encodeNat xs ++ rest) output base 0
  have hb := bufferRow_eval xs false false rest output base base 0
  have hu := emitUnits_eval false false (rawList Encoding.encodeNat xs ++ rest)
    output (base + xs.length) base 0
  have ht := scanTransitions_eval xs false false rest unitOutput (base + xs.length) base
  have hclear := clearBase_eval false true rest nextOutput
    (base + xs.length) (base + xs.length) 0
  have hi := incrementA_eval false false rest nextOutput (base + xs.length) 0 0
  have he := hc.seq (hb.seq (hu.seq (ht.seq (hclear.seq hi))))
  have hcost : 7 * base + 5 + (6 * xs.sum + 13 * xs.length + 9 +
      (8 * base + 8 * (base + xs.length) + 41 +
      (transitionLoopCost base xs + 1 + (2 * (base + xs.length) + 3 + 2)))) =
      rowCost base xs := by
    simp only [rowCost]
    omega
  rw [hcost] at he
  simpa only [row, emitRow, fragment, CounterClauseEmitProgram.fragment,
    List.flatMap_append, List.reverse_append, List.append_assoc, nextOutput, unitOutput]
    using he

private def afterRowTag (rows : List (List ℕ)) (rest output : List Bool) (base : ℕ) : Data :=
  match rows with
  | [] => data false true rest output base 0 0
  | xs :: rows => data true true
      (rawList Encoding.encodeNat xs ++ rawList (rawList Encoding.encodeNat) rows ++ rest)
      output base 0 0

private theorem pop_rows (rows : List (List ℕ)) (v p : Bool)
    (rest output : List Bool) (base : ℕ) :
    Eval pop 1
      (data v p (rawList (rawList Encoding.encodeNat) rows ++ rest) output base 0 0)
      (afterRowTag rows rest output base) := by
  cases rows with
  | nil => simpa [rawList, afterRowTag] using pop_data false v p rest output base 0 0
  | cons xs rows =>
      simpa [rawList, afterRowTag, List.append_assoc] using
        (pop_data true v p
          (rawList Encoding.encodeNat xs ++ rawList (rawList Encoding.encodeNat) rows ++ rest)
          output base 0 0)

theorem rowLoop_eval (rows : List (List ℕ)) (base : ℕ) (rest output : List Bool) :
    Eval rowLoop (rowLoopCost base rows) (afterRowTag rows rest output base)
      (data false true rest ((fragment (emitRows base rows)).reverse ++ output)
        (finalBase base rows) 0 0) := by
  induction rows generalizing base output with
  | nil => simpa [rowLoop, rowLoopCost, afterRowTag, data, regs, finalBase,
      emitRows, fragment, CounterClauseEmitProgram.fragment] using
      (Eval.while_false (test := (0 : Fin 2)) (body := rowItem)
        (a := data false true rest output base 0 0) rfl)
  | cons xs rows ih =>
    let nextOutput := (fragment (emitRow base xs)).reverse ++ output
    have hr := row_eval xs true true
      (rawList (rawList Encoding.encodeNat) rows ++ rest) output base
    have hp := pop_rows rows true false rest nextOutput (base + xs.length + 1)
    have he := Eval.while_true (test := (0 : Fin 2)) (body := rowItem)
      (a := afterRowTag (xs :: rows) rest output base) rfl
      (by simpa only [rowItem, afterRowTag, List.append_assoc] using hr.seq hp)
      (ih (base + xs.length + 1) nextOutput)
    have hc : rowCost base xs + 1 + rowLoopCost (base + xs.length + 1) rows + 1 =
        rowLoopCost base (xs :: rows) := by
      simp only [rowLoopCost]
      omega
    rw [hc] at he
    simpa only [rowLoop, rowItem, emitRows, finalBase, nextOutput,
      fragment, CounterClauseEmitProgram.fragment, List.flatMap_append,
      List.reverse_append, List.append_assoc] using he

theorem scanRows_eval (rows : List (List ℕ)) (v p : Bool)
    (rest output : List Bool) (base : ℕ) :
    Eval scanRows (rowLoopCost base rows + 1)
      (data v p (rawList (rawList Encoding.encodeNat) rows ++ rest) output base 0 0)
      (data false true rest ((fragment (emitRows base rows)).reverse ++ output)
        (finalBase base rows) 0 0) := by
  have he := (pop_rows rows v p rest output base).seq (rowLoop_eval rows base rest output)
  simpa only [scanRows, Nat.add_comm] using he

private def pushed (dst : Fin 8) (b : Bool) (d : Data) : Data :=
  ⟨Function.update d.regs 0 b, Function.update d.stacks dst (b :: d.stacks dst)⟩

private def transferred (src dst : Fin 8) (d : Data) : Data :=
  ⟨readRegs d.regs 0 1 none, StackRoutines.transferStacks src dst d.stacks⟩

private theorem transfer_eval (src dst : Fin 8) (hsd : src ≠ dst) (d : Data) :
    Eval (.call (StackRoutines.transferProgram src dst 0 1))
      (3 * (d.stacks src).length + 3) d (transferred src dst d) := by
  apply Eval.call
  simpa only [ListRegisterProgram.Run, transferred, StructuredProgram.State.withPC] using
    ListRegisterProgram.transfer_run src dst (0 : Fin 2) 1 hsd (by decide) d.regs d.stacks

/-- The last counter is consumed to construct the header, and every scratch
stack and register is empty at the output boundary. -/
theorem finish_eval (codes : List (List ℕ)) (v p : Bool) (V : ℕ) :
    Eval finish
      (3 * (rawList (rawList Encoding.encodeNat) codes).length + 3 * V + 10)
      (data v p [] (fragment codes).reverse V 0 0)
      (StructuredProgram.ioState (1 : Fin 8) (rawCNF V codes)) := by
  let d0 := data v p [] (fragment codes).reverse V 0 0
  let d1 := pushed 2 false d0
  let d2 := transferred 2 1 d1
  let d3 := pushed 1 false d2
  let d4 := transferred 3 1 d3
  have h1 := setPush_eval 2 false d0
  have h2 := transfer_eval 2 1 (by decide) d1
  have h3 := setPush_eval 1 false d2
  have h4 := transfer_eval 3 1 (by decide) d3
  have he := h1.seq (h2.seq (h3.seq h4))
  have hc : 2 + (3 * (d1.stacks 2).length + 3 +
      (2 + (3 * (d3.stacks 3).length + 3))) =
      3 * (rawList (rawList Encoding.encodeNat) codes).length + 3 * V + 10 := by
    simp [d1, d2, d3, d0, pushed, transferred, data, fragment,
      StackRoutines.transferStacks, CounterClauseEmitProgram.rawList_eq_fragment] <;> omega
  have hd : d4 = StructuredProgram.ioState (1 : Fin 8) (rawCNF V codes) := by
    apply congrArg₂ StructuredProgram.State.mk
    · funext i
      fin_cases i <;> simp [d4, d3, d2, d1, d0, transferred, pushed, data, regs,
        readRegs, StructuredProgram.ioState]
    · funext i
      fin_cases i <;> simp [d4, d3, d2, d1, d0, transferred, pushed, data,
        StackRoutines.transferStacks, StructuredProgram.ioState, rawCNF, Encoding.encodeNat,
        CounterClauseEmitProgram.rawList_eq_fragment, List.reverse_append, List.append_assoc]
  change Eval finish _ d0 d4 at he
  rw [hc, hd] at he
  exact he

/-- Exact source instruction count, including row parsing and every copied
counter bit; final program compilation adds one halt instruction. -/
def instructionCost (m : ℕ) (rows : List (List ℕ)) : ℕ :=
  3 * m + rowLoopCost m rows +
    3 * (rawList (rawList Encoding.encodeNat) (emitRows m rows)).length +
    3 * finalBase m rows + 13

private theorem initialData_eq (input : List Bool) :
    data false false input [] 0 0 0 = StructuredProgram.ioState (0 : Fin 8) input := by
  apply congrArg₂ StructuredProgram.State.mk
  · funext i; fin_cases i <;> simp [data, regs, StructuredProgram.ioState]
  · funext i; fin_cases i <;> simp [data, StructuredProgram.ioState]

/-- A complete clean-boundary execution of the fixed row-to-CNF producer. -/
theorem command_eval (m : ℕ) (rows : List (List ℕ)) :
    Eval command (instructionCost m rows)
      (StructuredProgram.ioState (0 : Fin 8) (rawCNF m rows))
      (StructuredProgram.ioState (1 : Fin 8) (rawCNF (finalBase m rows) (emitRows m rows))) := by
  have hh := readGlobal_eval m 0 0 0 false false
    (rawList (rawList Encoding.encodeNat) rows) []
  have hr := scanRows_eval rows false true [] [] m
  have hf := finish_eval (emitRows m rows) false true (finalBase m rows)
  simp only [Nat.add_zero, List.append_nil] at hh hr
  have he := hh.seq (hr.seq hf)
  have hc : 3 * m + 2 + (rowLoopCost m rows + 1 +
      (3 * (rawList (rawList Encoding.encodeNat) (emitRows m rows)).length +
      3 * finalBase m rows + 10)) = instructionCost m rows := by
    simp only [instructionCost]
    omega
  rw [hc, initialData_eq] at he
  exact he

/-- The program's finite instruction table is independent of the input. -/
def program := StructuredCalls.compiled command (0 : Fin 8) 1

theorem trace (m : ℕ) (rows : List (List ℕ)) :
    Trace program (instructionCost m rows + 1)
      (initial program (rawCNF m rows))
      (terminal program (rawCNF (finalBase m rows) (emitRows m rows))) :=
  StructuredCalls.compiled_io_trace 0 1 (command_eval m rows)

theorem primitive (m : ℕ) (rows : List (List ℕ)) :
    Computation.RunsIn (BitProgram.primitive program).step
      (primitiveOverhead program * (instructionCost m rows + 1))
      (primitiveCfg program (initial program (rawCNF m rows)))
      (primitiveCfg program
        (terminal program (rawCNF (finalBase m rows) (emitRows m rows)))) :=
  primitive_trace _ (trace m rows)

end Sudoku.RowClauseProgram
