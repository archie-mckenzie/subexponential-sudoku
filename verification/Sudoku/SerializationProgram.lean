import Sudoku.SerializationWire
import OAI.Algorithms.SubexponentialSAT.StructuredCalls
import OAI.Algorithms.SubexponentialSAT.ListRegisterProgram

/-!
# A fixed bit program for the nested CNF wire format

The source is the unframed unary syntax `SerializationWire.rawCNF`; the
destination is the exact upstream escaped encoding. Every transition below
is a Boolean-register instruction or a single stack read/write, with an
actual `StructuredCalls.Eval` proof. Constructing and sorting the source
numeric syntax are separate preprocessing tasks.
-/

namespace Sudoku.SerializationProgram

open OAI.Algorithms.SubexponentialSAT
open BitProgram StructuredCalls SerializationWire

abbrev Data := State 4 2
abbrev Code := Cmd 4 2

def data (v p : Bool) (input output : List Bool) : Data :=
  ⟨![v, p, true, false], ![input, output]⟩

abbrev pop : Code := .base (.atom (.pop 0 0 1))

def emit : List Bool → Code
  | [] => .base .skip
  | b :: bs => .seq (.base (.atom (.push 1 (if b then 2 else 3)))) (emit bs)

theorem pop_eval (b v p : Bool) (input output : List Bool) :
    Eval pop 1 (data v p (b :: input) output) (data b true input output) := by
  have h : (StructuredProgram.Atom.pop (r := 4) (s := 2) 0 0 1).eval
      (data v p (b :: input) output) = data b true input output := by
    apply congrArg₂ StructuredProgram.State.mk
    · funext i
      fin_cases i <;> simp [StructuredProgram.Atom.instr, execInstr, data,
        readRegs]
    · funext i
      fin_cases i <;> simp [StructuredProgram.Atom.instr, execInstr, data]
  rw [← h]
  exact .base (.atom _ _)

theorem push_eval (b v p : Bool) (input output : List Bool) :
    Eval (.base (.atom (.push 1 (if b then 2 else 3)))) 1
      (data v p input output) (data v p input (b :: output)) := by
  have h : (StructuredProgram.Atom.push (r := 4) (s := 2) 1
      (if b then 2 else 3)).eval (data v p input output) =
        data v p input (b :: output) := by
    apply congrArg₂ StructuredProgram.State.mk
    · rfl
    · funext i
      cases b <;> fin_cases i <;>
        simp [StructuredProgram.Atom.instr, execInstr, data]
  rw [← h]
  exact .base (.atom _ _)

theorem emit_eval (bits : List Bool) (v p : Bool) (input output : List Bool) :
    Eval (emit bits) bits.length (data v p input output)
      (data v p input (bits.reverse ++ output)) := by
  induction bits generalizing output with
  | nil => simpa [emit] using Eval.base (StructuredProgram.Eval.skip (data v p input output))
  | cons b bits ih =>
    have h := (push_eval b v p input output).seq (ih (b :: output))
    simpa only [emit, List.length_cons, List.reverse_cons, List.append_assoc,
      List.singleton_append, Nat.add_comm] using h

def afterFirst : ℕ → List Bool → List Bool → Data
  | 0, rest, output => data false true rest output
  | n + 1, rest, output => data true true (Encoding.encodeNat n ++ rest) output

theorem pop_nat (n : ℕ) (v p : Bool) (rest output : List Bool) :
    Eval pop 1 (data v p (Encoding.encodeNat n ++ rest) output)
      (afterFirst n rest output) := by
  cases n with
  | zero => simpa [Encoding.encodeNat, afterFirst] using pop_eval false v p rest output
  | succ n =>
    simpa [Encoding.encodeNat, afterFirst, List.replicate_succ] using
      pop_eval true v p (Encoding.encodeNat n ++ rest) output

def unaryLoop (pattern : List Bool) : Code :=
  .while 0 (.seq (emit pattern) pop)

def unary (pattern : List Bool) : Code := .seq pop (unaryLoop pattern)

theorem unaryLoop_eval (pattern : List Bool) (n : ℕ) (rest output : List Bool) :
    Eval (unaryLoop pattern) (n * (pattern.length + 2) + 1)
      (afterFirst n rest output)
      (data false true rest ((repeatBits pattern n).reverse ++ output)) := by
  induction n generalizing output with
  | zero => simpa [unaryLoop, afterFirst, repeatBits, data] using
      (Eval.while_false (test := (0 : Fin 4))
        (body := .seq (emit pattern) pop) (a := data false true rest output) rfl)
  | succ n ih =>
    have he := emit_eval pattern true true (Encoding.encodeNat n ++ rest) output
    have hp := pop_nat n true true rest (pattern.reverse ++ output)
    have hb := he.seq hp
    have h := Eval.while_true (test := (0 : Fin 4)) (body := .seq (emit pattern) pop)
      (a := afterFirst (n + 1) rest output) rfl hb (ih (pattern.reverse ++ output))
    have hc : (pattern.length + 1) + (n * (pattern.length + 2) + 1) + 1 =
        (n + 1) * (pattern.length + 2) + 1 := by ring
    rw [hc] at h
    simpa only [unaryLoop, repeatBits, List.reverse_append, List.append_assoc] using h

theorem unary_eval (pattern : List Bool) (n : ℕ) (v p : Bool) (rest output : List Bool) :
    Eval (unary pattern) (n * (pattern.length + 2) + 2)
      (data v p (Encoding.encodeNat n ++ rest) output)
      (data false true rest ((repeatBits pattern n).reverse ++ output)) := by
  have h := (pop_nat n v p rest output).seq (unaryLoop_eval pattern n rest output)
  have hc : 1 + (n * (pattern.length + 2) + 1) = n * (pattern.length + 2) + 2 := by omega
  rw [hc] at h
  exact h

def literal : Code :=
  .seq (unary [true, true, true, true]) (emit [true, true, true, false, true, false])

theorem literal_eval (n : ℕ) (v p : Bool) (rest output : List Bool) :
    Eval literal (6 * n + 8)
      (data v p (Encoding.encodeNat n ++ rest) output)
      (data false true rest ((literalFragment n).reverse ++ output)) := by
  have h := (unary_eval [true, true, true, true] n v p rest output).seq
    (emit_eval [true, true, true, false, true, false] false true rest
      ((repeatBits [true, true, true, true] n).reverse ++ output))
  simpa only [literal, List.length_cons, List.length_nil, Nat.add_zero,
    show n * (4 + 2) + 2 + 6 = 6 * n + 8 by omega,
    literalFragment_eq, List.reverse_append, List.append_assoc] using h

def afterTag {α : Type*} (enc : α → List Bool) : List α → List Bool → List Bool → Data
  | [], rest, output => data false true rest output
  | a :: as, rest, output => data true true (enc a ++ rawList enc as ++ rest) output

theorem pop_list {α : Type*} (enc : α → List Bool) (xs : List α)
    (v p : Bool) (rest output : List Bool) :
    Eval pop 1 (data v p (rawList enc xs ++ rest) output) (afterTag enc xs rest output) := by
  cases xs with
  | nil => simpa [rawList, afterTag] using pop_eval false v p rest output
  | cons a as =>
    simpa [rawList, afterTag, List.append_assoc] using
      (pop_eval true v p (enc a ++ rawList enc as ++ rest) output)

def listLoop (item : Code) : Code := .while 0 (.seq item pop)
def scanList (item : Code) : Code := .seq pop (listLoop item)
def listCost {α : Type*} (cost : α → ℕ) (xs : List α) : ℕ :=
  (xs.map (fun a => cost a + 2)).sum

theorem listLoop_eval {α : Type*} (enc fragment : α → List Bool)
    (item : Code) (cost : α → ℕ)
    (hitem : ∀ a rest output,
      Eval item (cost a) (data true true (enc a ++ rest) output)
        (data false true rest ((fragment a).reverse ++ output)))
    (xs : List α) (rest output : List Bool) :
    Eval (listLoop item) (listCost cost xs + 1) (afterTag enc xs rest output)
      (data false true rest ((xs.flatMap fragment).reverse ++ output)) := by
  induction xs generalizing output with
  | nil => simpa [listLoop, listCost, afterTag, data] using
      (Eval.while_false (test := (0 : Fin 4)) (body := .seq item pop)
        (a := data false true rest output) rfl)
  | cons a as ih =>
    have hi := hitem a (rawList enc as ++ rest) output
    have hp := pop_list enc as false true rest ((fragment a).reverse ++ output)
    have hb := hi.seq hp
    have h := Eval.while_true (test := (0 : Fin 4)) (body := .seq item pop)
      (a := afterTag enc (a :: as) rest output) rfl
      (by simpa only [afterTag, List.append_assoc] using hb)
      (ih ((fragment a).reverse ++ output))
    have hc : (cost a + 1) + (listCost cost as + 1) + 1 =
        listCost cost (a :: as) + 1 := by
      simp only [listCost, List.map_cons, List.sum_cons]
      omega
    rw [hc] at h
    simpa only [listLoop, List.flatMap_cons, List.reverse_append, List.append_assoc] using h

theorem scanList_eval {α : Type*} (enc fragment : α → List Bool)
    (item : Code) (cost : α → ℕ)
    (hitem : ∀ a rest output,
      Eval item (cost a) (data true true (enc a ++ rest) output)
        (data false true rest ((fragment a).reverse ++ output)))
    (xs : List α) (v p : Bool) (rest output : List Bool) :
    Eval (scanList item) (listCost cost xs + 2)
      (data v p (rawList enc xs ++ rest) output)
      (data false true rest ((xs.flatMap fragment).reverse ++ output)) := by
  have h := (pop_list enc xs v p rest output).seq
    (listLoop_eval enc fragment item cost hitem xs rest output)
  have hc : 1 + (listCost cost xs + 1) = listCost cost xs + 2 := by omega
  rw [hc] at h
  exact h

def literalItem : Code := .seq (emit [true, true]) literal
def literalRecord (n : ℕ) : List Bool := [true, true] ++ literalFragment n

theorem literalItem_eval (n : ℕ) (rest output : List Bool) :
    Eval literalItem (6 * n + 10)
      (data true true (Encoding.encodeNat n ++ rest) output)
      (data false true rest ((literalRecord n).reverse ++ output)) := by
  have h := (emit_eval [true, true] true true (Encoding.encodeNat n ++ rest) output).seq
    (literal_eval n true true rest (([true, true] : List Bool).reverse ++ output))
  have hc : ([true, true] : List Bool).length + (6 * n + 8) = 6 * n + 10 := by
    simp only [List.length_cons, List.length_nil]
    omega
  rw [hc] at h
  simpa [literalItem, literalRecord, List.reverse_append, List.append_assoc] using h

def clause : Code := .seq (scanList literalItem) (emit [true, false, false])
def clauseCost (xs : List ℕ) : ℕ := listCost (fun n => 6 * n + 10) xs + 5

theorem clauseFragment_flatMap (xs : List ℕ) :
    clauseFragment xs = xs.flatMap literalRecord ++ [true, false, false] := by
  induction xs with
  | nil => simp
  | cons n xs ih => simp [clauseFragment_cons, ih, literalRecord, List.append_assoc]

theorem clause_eval (xs : List ℕ) (v p : Bool) (rest output : List Bool) :
    Eval clause (clauseCost xs)
      (data v p (rawList Encoding.encodeNat xs ++ rest) output)
      (data false true rest ((clauseFragment xs).reverse ++ output)) := by
  have hs := scanList_eval Encoding.encodeNat literalRecord literalItem
    (fun n => 6 * n + 10) literalItem_eval xs v p rest output
  have h := hs.seq (emit_eval [true, false, false] false true rest
    ((xs.flatMap literalRecord).reverse ++ output))
  simpa [clause, clauseCost, clauseFragment_flatMap, List.reverse_append,
    List.append_assoc, Nat.add_assoc] using h

def clauseItem : Code := .seq (emit [true]) clause
def clauseRecord (xs : List ℕ) : List Bool := [true] ++ clauseFragment xs

theorem clauseItem_eval (xs : List ℕ) (rest output : List Bool) :
    Eval clauseItem (clauseCost xs + 1)
      (data true true (rawList Encoding.encodeNat xs ++ rest) output)
      (data false true rest ((clauseRecord xs).reverse ++ output)) := by
  have h := (emit_eval [true] true true (rawList Encoding.encodeNat xs ++ rest) output).seq
    (clause_eval xs true true rest (([true] : List Bool).reverse ++ output))
  simpa [clauseItem, clauseRecord, List.reverse_append, List.append_assoc,
    Nat.add_comm] using h

def body : Code := .seq (scanList clauseItem) (emit [false])
def bodyCost (xs : List (List ℕ)) : ℕ := listCost (fun c => clauseCost c + 1) xs + 3

theorem bodyFragment_flatMap (xs : List (List ℕ)) :
    bodyFragment xs = xs.flatMap clauseRecord ++ [false] := by
  induction xs with
  | nil => simp
  | cons c xs ih => simp [bodyFragment_cons, ih, clauseRecord, List.append_assoc]

theorem body_eval (xs : List (List ℕ)) (v p : Bool) (rest output : List Bool) :
    Eval body (bodyCost xs)
      (data v p (rawList (rawList Encoding.encodeNat) xs ++ rest) output)
      (data false true rest ((bodyFragment xs).reverse ++ output)) := by
  have hs := scanList_eval (rawList Encoding.encodeNat) clauseRecord clauseItem
    (fun c => clauseCost c + 1) clauseItem_eval xs v p rest output
  have h := hs.seq (emit_eval [false] false true rest
    ((xs.flatMap clauseRecord).reverse ++ output))
  simpa [body, bodyCost, bodyFragment_flatMap, List.reverse_append,
    List.append_assoc, Nat.add_assoc] using h

def header : Code := .seq (unary [true]) (emit [false])

theorem encodeNat_repeatBits (n : ℕ) :
    Encoding.encodeNat n = repeatBits [true] n ++ [false] := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simpa [Encoding.encodeNat, repeatBits, List.replicate_succ] using
      (congrArg (List.cons true) ih)

theorem header_eval (n : ℕ) (v p : Bool) (rest output : List Bool) :
    Eval header (3 * n + 3) (data v p (Encoding.encodeNat n ++ rest) output)
      (data false true rest ((Encoding.encodeNat n).reverse ++ output)) := by
  have h := (unary_eval [true] n v p rest output).seq
    (emit_eval [false] false true rest ((repeatBits [true] n).reverse ++ output))
  simpa [header, encodeNat_repeatBits, List.reverse_append, List.append_assoc,
    Nat.mul_comm, Nat.add_assoc] using h

def reversed : Code := .seq header body
def reverseCost (n : ℕ) (xs : List (List ℕ)) : ℕ := 3 * n + 3 + bodyCost xs

theorem reversed_eval (n : ℕ) (xs : List (List ℕ)) (v p : Bool)
    (output : List Bool) :
    Eval reversed (reverseCost n xs) (data v p (rawCNF n xs) output)
      (data false true [] ((serialized n xs).reverse ++ output)) := by
  have hb := body_eval xs false true [] ((Encoding.encodeNat n).reverse ++ output)
  simp only [List.append_nil] at hb
  have h := (header_eval n v p (rawList (rawList Encoding.encodeNat) xs) output).seq hb
  simpa [reversed, reverseCost, rawCNF, serialized, List.reverse_append,
    List.append_assoc] using h

def setConstants : Code := .base (.atom (.set 2 true))

theorem setConstants_eval (input : List Bool) :
    Eval setConstants 1 (StructuredProgram.ioState 0 input) (data false false input []) := by
  have h : (StructuredProgram.Atom.set (r := 4) (s := 2) 2 true).eval
      (StructuredProgram.ioState 0 input) = data false false input [] := by
    apply congrArg₂ StructuredProgram.State.mk
    · funext i
      fin_cases i <;> simp [StructuredProgram.Atom.instr, execInstr,
        StructuredProgram.ioState, data]
    · funext i
      fin_cases i <;> simp [StructuredProgram.Atom.instr, execInstr,
        StructuredProgram.ioState, data]
  rw [← h]
  exact .base (.atom _ _)

def finish : Code := .call (StackRoutines.transferProgram 1 0 0 1)

theorem finish_eval (bits : List Bool) :
    Eval finish (3 * bits.length + 3) (data false true [] bits.reverse)
      (data false false bits []) := by
  apply Eval.call
  have h := ListRegisterProgram.transfer_run (1 : Fin 2) 0 (0 : Fin 4) 1
    (by decide) (by decide) (data false true [] bits.reverse).regs
    (data false true [] bits.reverse).stacks
  have hr : readRegs (data false true [] bits.reverse).regs 0 1 none =
      (data false false bits []).regs := by
    funext i
    fin_cases i <;> simp [data, readRegs]
  have hs : StackRoutines.transferStacks (1 : Fin 2) 0
      (data false true [] bits.reverse).stacks = (data false false bits []).stacks := by
    funext i
    fin_cases i <;> simp [data, StackRoutines.transferStacks]
  rw [hr, hs] at h
  simpa only [ListRegisterProgram.Run, StructuredProgram.State.withPC,
    data, Matrix.cons_val_one, Matrix.cons_val_zero, List.length_reverse] using h

def reset : Code := .base (.atom (.set 2 false))

theorem reset_eval (output : List Bool) :
    Eval reset 1 (data false false output []) (StructuredProgram.ioState 0 output) := by
  have h : (StructuredProgram.Atom.set (r := 4) (s := 2) 2 false).eval
      (data false false output []) = StructuredProgram.ioState 0 output := by
    apply congrArg₂ StructuredProgram.State.mk
    · funext i
      fin_cases i <;> simp [StructuredProgram.Atom.instr, execInstr,
        StructuredProgram.ioState, data]
    · funext i
      fin_cases i <;> simp [StructuredProgram.Atom.instr, execInstr,
        StructuredProgram.ioState, data]
  rw [← h]
  exact .base (.atom _ _)

/-- One finite instruction table is used for every variable bound and every formula. -/
def command : Code := .seq setConstants (.seq reversed (.seq finish reset))

def instructionCost (n : ℕ) (codes : List (List ℕ)) : ℕ :=
  reverseCost n codes + 3 * (serialized n codes).length + 6

theorem command_eval (n : ℕ) (codes : List (List ℕ)) :
    Eval command (instructionCost n codes - 1)
      (StructuredProgram.ioState 0 (rawCNF n codes))
      (StructuredProgram.ioState 0 (serialized n codes)) := by
  have hs := reversed_eval n codes false false []
  simp only [List.append_nil] at hs
  have h := (setConstants_eval (rawCNF n codes)).seq
    (hs.seq ((finish_eval (serialized n codes)).seq (reset_eval (serialized n codes))))
  have hc : 1 + (reverseCost n codes + ((3 * (serialized n codes).length + 3) + 1)) =
      instructionCost n codes - 1 := by
    unfold instructionCost
    omega
  rw [hc] at h
  exact h

theorem clauseCost_eq (xs : List ℕ) :
    clauseCost xs = 6 * xs.sum + 12 * xs.length + 5 := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    simp only [clauseCost, listCost, List.map_cons, List.sum_cons, List.length_cons] at *
    omega

theorem bodyCost_eq (codes : List (List ℕ)) :
    bodyCost codes = 6 * codeSum codes + 12 * literalCount codes + 8 * codes.length + 3 := by
  induction codes with
  | nil => rfl
  | cons c cs ih =>
    simp only [bodyCost, listCost, List.map_cons, List.sum_cons] at ih ⊢
    rw [clauseCost_eq]
    simp only [codeSum_cons, literalCount_cons, List.length_cons]
    omega

theorem instructionCost_eq (n : ℕ) (codes : List (List ℕ)) :
    instructionCost n codes =
      6 * n + 18 * codeSum codes + 36 * literalCount codes + 20 * codes.length + 18 := by
  rw [instructionCost, reverseCost, bodyCost_eq, length_serialized]
  omega

theorem instructionCost_le (n : ℕ) (codes : List (List ℕ)) :
    instructionCost n codes ≤ 7 * (serialized n codes).length + 4 := by
  rw [instructionCost, reverseCost, bodyCost_eq, length_serialized]
  omega

/-- The program does not depend on the input, its variable count, or its formula. -/
def program := StructuredCalls.compiled command 0 0

theorem serialize_trace (n : ℕ) (codes : List (List ℕ)) :
    Trace program (instructionCost n codes)
      (initial program (rawCNF n codes)) (terminal program (serialized n codes)) := by
  have h := StructuredCalls.compiled_io_trace 0 0 (command_eval n codes)
  have hp : 0 < instructionCost n codes := by simp [instructionCost]
  simpa only [program, Nat.sub_add_cancel (by omega : 1 ≤ instructionCost n codes)] using h

theorem serialize_runsIn (n : ℕ) (codes : List (List ℕ)) :
    RunsIn program (7 * (serialized n codes).length + 4)
      (initial program (rawCNF n codes)) (terminal program (serialized n codes)) :=
  ⟨instructionCost n codes, instructionCost_le n codes, serialize_trace n codes⟩

/-- Exact canonical upstream serialization, with a bound for the executing bit program. -/
theorem serialize_canonical {n : ℕ} (F : SAT.CNF (Fin n)) :
    RunsIn program (7 * Encoding.formulaBitLength F + 4)
      (initial program (rawCNF n (Encoding.cnfNumbers F)))
      (terminal program (Encoding.encodeCNF F)) := by
  simpa only [serialized_canonical, Encoding.formulaBitLength] using
    serialize_runsIn n (Encoding.cnfNumbers F)

/-- Strong whole-word input/output correctness on the compiled bit machine. -/
theorem serialize_bitMachine (n : ℕ) (codes : List (List ℕ)) :
    (BitProgram.bitMachine program).OutputsInTime (rawCNF n codes)
      (serialized n codes) (7 * (serialized n codes).length + 4) :=
  BitProgram.bitMachine_outputs program (serialize_runsIn n codes)

/-- The same fixed compiler output executes at the primitive bit-machine level. -/
theorem serialize_primitive (n : ℕ) (codes : List (List ℕ)) :
    Computation.RunsIn (BitProgram.primitive program).step
      (BitProgram.primitiveOverhead program * (7 * (serialized n codes).length + 4))
      ((BitProgram.primitive program).init (rawCNF n codes))
      (BitProgram.primitiveCfg program (terminal program (serialized n codes))) := by
  simpa only [BitProgram.primitive_initial] using
    BitProgram.primitive_execution program (serialize_runsIn n codes)

theorem serialize_canonical_primitive {n k : ℕ} (F : SAT.CNF (Fin n))
    (hw : SAT.WidthAtMost k F) :
    Computation.RunsIn (BitProgram.primitive program).step
      (BitProgram.primitiveOverhead program *
        (7 * (n + 2 + (4 + (8 * n + 8) * k) * F.card) + 4))
      ((BitProgram.primitive program).init (rawCNF n (Encoding.cnfNumbers F)))
      (BitProgram.primitiveCfg program (terminal program (Encoding.encodeCNF F))) := by
  have h := BitProgram.primitive_execution program (serialize_canonical F)
  simp only [BitProgram.primitive_initial] at h
  exact h.mono (Nat.mul_le_mul_left _
    (Nat.add_le_add_right (Nat.mul_le_mul_left _ (Encoding.formulaBitLength_upper F hw)) _))

end Sudoku.SerializationProgram
