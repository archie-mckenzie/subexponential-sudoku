import Sudoku.SerializationWire
import OAI.Algorithms.SubexponentialSAT.ListRegisterProgram

/-!
# A native unary-row prepass

The fixed command reads one raw incidence row, saves every consumed Boolean
on a scratch stack, increments a unary counter once per row entry, and restores
the complete row to the input stack. All work is Boolean-register/stack work.
The unread source suffix and all data outside the declared ports are framed.
-/

namespace Sudoku.RowBufferProgram

open OAI.Algorithms.SubexponentialSAT
open BitProgram StructuredCalls SerializationWire

structure Ports (r s : ℕ) where
  value : Fin r
  present : Fin r
  source : Fin s
  buffer : Fin s
  counter : Fin s
  value_ne_present : value ≠ present
  source_ne_buffer : source ≠ buffer
  source_ne_counter : source ≠ counter
  buffer_ne_counter : buffer ≠ counter

variable {r s : ℕ}

/-- Only these two registers and three stacks are exposed by the helper. -/
def state (p : Ports r s) (base : State r s) (v pr : Bool)
    (src buf count : List Bool) : State r s :=
  ⟨Function.update (Function.update base.regs p.value v) p.present pr,
    Function.update (Function.update (Function.update base.stacks p.source src)
      p.buffer buf) p.counter count⟩

@[simp] theorem state_value (p : Ports r s) (base : State r s) (v pr : Bool)
    (src buf count : List Bool) : (state p base v pr src buf count).regs p.value = v := by
  simp [state, p.value_ne_present]

@[simp] theorem state_present (p : Ports r s) (base : State r s) (v pr : Bool)
    (src buf count : List Bool) : (state p base v pr src buf count).regs p.present = pr := by
  simp [state]

@[simp] theorem state_source (p : Ports r s) (base : State r s) (v pr : Bool)
    (src buf count : List Bool) : (state p base v pr src buf count).stacks p.source = src := by
  simp [state, p.source_ne_buffer, p.source_ne_counter]

@[simp] theorem state_buffer (p : Ports r s) (base : State r s) (v pr : Bool)
    (src buf count : List Bool) : (state p base v pr src buf count).stacks p.buffer = buf := by
  simp [state, p.buffer_ne_counter]

@[simp] theorem state_counter (p : Ports r s) (base : State r s) (v pr : Bool)
    (src buf count : List Bool) : (state p base v pr src buf count).stacks p.counter = count := by
  simp [state]

theorem state_register_frame (p : Ports r s) (base : State r s) (v pr : Bool)
    (src buf count : List Bool) (i : Fin r) (hv : i ≠ p.value) (hp : i ≠ p.present) :
    (state p base v pr src buf count).regs i = base.regs i := by
  simp [state, hv, hp]

theorem state_stack_frame (p : Ports r s) (base : State r s) (v pr : Bool)
    (src buf count : List Bool) (i : Fin s)
    (hs : i ≠ p.source) (hb : i ≠ p.buffer) (hc : i ≠ p.counter) :
    (state p base v pr src buf count).stacks i = base.stacks i := by
  simp [state, hs, hb, hc]

abbrev atom (a : StructuredProgram.Atom r s) : Cmd r s := .base (.atom a)

abbrev savePop (p : Ports r s) : Cmd r s :=
  .seq (atom (.pop p.source p.value p.present)) (atom (.push p.buffer p.value))

theorem pop_eval (p : Ports r s) (base : State r s) (v pr b : Bool)
    (src buf count : List Bool) :
    Eval (atom (.pop p.source p.value p.present)) 1
      (state p base v pr (b :: src) buf count) (state p base b true src buf count) := by
  have h : (StructuredProgram.Atom.pop p.source p.value p.present).eval
      (state p base v pr (b :: src) buf count) = state p base b true src buf count := by
    apply congrArg₂ StructuredProgram.State.mk
    · funext i
      by_cases hv : i = p.value <;> by_cases hp : i = p.present <;>
        simp_all [StructuredProgram.Atom.instr, execInstr, readRegs, state,
          p.value_ne_present, p.source_ne_buffer, p.source_ne_counter]
    · funext i
      by_cases hs : i = p.source <;> by_cases hb : i = p.buffer <;>
        by_cases hc : i = p.counter <;>
        simp_all [StructuredProgram.Atom.instr, execInstr, state,
          p.source_ne_buffer, p.source_ne_counter, p.buffer_ne_counter,
          Ne.symm p.source_ne_buffer, Ne.symm p.source_ne_counter,
          Ne.symm p.buffer_ne_counter]
  rw [← h]
  exact .base (.atom _ _)

theorem push_buffer_eval (p : Ports r s) (base : State r s) (v pr : Bool)
    (src buf count : List Bool) :
    Eval (atom (.push p.buffer p.value)) 1 (state p base v pr src buf count)
      (state p base v pr src (v :: buf) count) := by
  have h : (StructuredProgram.Atom.push p.buffer p.value).eval
      (state p base v pr src buf count) = state p base v pr src (v :: buf) count := by
    apply congrArg₂ StructuredProgram.State.mk
    · rfl
    · funext i
      by_cases hs : i = p.source <;> by_cases hb : i = p.buffer <;>
        by_cases hc : i = p.counter <;>
        simp_all [StructuredProgram.Atom.instr, execInstr, state,
          p.value_ne_present, p.source_ne_buffer, p.source_ne_counter, p.buffer_ne_counter,
          Ne.symm p.source_ne_buffer, Ne.symm p.source_ne_counter,
          Ne.symm p.buffer_ne_counter]
  rw [← h]
  exact .base (.atom _ _)

theorem savePop_eval (p : Ports r s) (base : State r s) (v pr b : Bool)
    (src buf count : List Bool) :
    Eval (savePop p) 2 (state p base v pr (b :: src) buf count)
      (state p base b true src (b :: buf) count) := by
  exact (pop_eval p base v pr b src buf count).seq
    (push_buffer_eval p base b true src buf count)

theorem increment_eval (p : Ports r s) (base : State r s) (pr : Bool)
    (src buf count : List Bool) :
    Eval (atom (.push p.counter p.value)) 1 (state p base true pr src buf count)
      (state p base true pr src buf (true :: count)) := by
  have h : (StructuredProgram.Atom.push p.counter p.value).eval
      (state p base true pr src buf count) = state p base true pr src buf (true :: count) := by
    apply congrArg₂ StructuredProgram.State.mk
    · rfl
    · simp [StructuredProgram.Atom.instr, execInstr, state, p.value_ne_present]
  rw [← h]
  exact .base (.atom _ _)

def afterNatHead (p : Ports r s) (base : State r s)
    (n : ℕ) (rest buf count : List Bool) : State r s :=
  match n with
  | 0 => state p base false true rest (false :: buf) count
  | n + 1 => state p base true true (Encoding.encodeNat n ++ rest) (true :: buf) count

theorem saveNatHead_eval (p : Ports r s) (base : State r s) (n : ℕ)
    (v pr : Bool) (rest buf count : List Bool) :
    Eval (savePop p) 2 (state p base v pr (Encoding.encodeNat n ++ rest) buf count)
      (afterNatHead p base n rest buf count) := by
  cases n with
  | zero => simpa [Encoding.encodeNat, afterNatHead] using
      savePop_eval p base v pr false rest buf count
  | succ n => simpa [Encoding.encodeNat, afterNatHead, List.replicate_succ] using
      savePop_eval p base v pr true (Encoding.encodeNat n ++ rest) buf count

abbrev natLoop (p : Ports r s) : Cmd r s := .while p.value (savePop p)
abbrev copyNat (p : Ports r s) : Cmd r s := .seq (savePop p) (natLoop p)

theorem natLoop_eval (p : Ports r s) (base : State r s) (n : ℕ)
    (rest buf count : List Bool) :
    Eval (natLoop p) (3 * n + 1) (afterNatHead p base n rest buf count)
      (state p base false true rest ((Encoding.encodeNat n).reverse ++ buf) count) := by
  induction n generalizing buf with
  | zero =>
    simpa [natLoop, afterNatHead, Encoding.encodeNat] using
      (Eval.while_false (test := p.value) (body := savePop p)
        (a := state p base false true rest (false :: buf) count) (by simp))
  | succ n ih =>
    have hbody := saveNatHead_eval p base n true true rest (true :: buf) count
    have h := Eval.while_true (test := p.value) (body := savePop p)
      (a := afterNatHead p base (n + 1) rest buf count) (by simp [afterNatHead])
      hbody (ih (true :: buf))
    have hc : 2 + (3 * n + 1) + 1 = 3 * (n + 1) + 1 := by omega
    rw [hc] at h
    simpa only [natLoop, Encoding.encodeNat, List.replicate_succ,
      List.cons_append, List.reverse_cons, List.append_assoc, List.singleton_append,
      List.nil_append] using h

theorem copyNat_eval (p : Ports r s) (base : State r s) (n : ℕ)
    (v pr : Bool) (rest buf count : List Bool) :
    Eval (copyNat p) (3 * n + 3)
      (state p base v pr (Encoding.encodeNat n ++ rest) buf count)
      (state p base false true rest ((Encoding.encodeNat n).reverse ++ buf) count) := by
  have h := (saveNatHead_eval p base n v pr rest buf count).seq
    (natLoop_eval p base n rest buf count)
  have hc : 2 + (3 * n + 1) = 3 * n + 3 := by omega
  simpa only [hc] using h

def afterRowHead (p : Ports r s) (base : State r s)
    (xs : List ℕ) (rest buf count : List Bool) : State r s :=
  match xs with
  | [] => state p base false true rest (false :: buf) count
  | x :: xs => state p base true true
      (Encoding.encodeNat x ++ rawList Encoding.encodeNat xs ++ rest) (true :: buf) count

theorem saveRowHead_eval (p : Ports r s) (base : State r s) (xs : List ℕ)
    (v pr : Bool) (rest buf count : List Bool) :
    Eval (savePop p) 2 (state p base v pr (rawList Encoding.encodeNat xs ++ rest) buf count)
      (afterRowHead p base xs rest buf count) := by
  cases xs with
  | nil => simpa [rawList, afterRowHead] using
      savePop_eval p base v pr false rest buf count
  | cons x xs =>
      simpa [rawList, afterRowHead, List.append_assoc] using
        (savePop_eval p base v pr true
          (Encoding.encodeNat x ++ rawList Encoding.encodeNat xs ++ rest) buf count)

abbrev rowBody (p : Ports r s) : Cmd r s :=
  .seq (atom (.push p.counter p.value)) (.seq (copyNat p) (savePop p))

abbrev rowLoop (p : Ports r s) : Cmd r s := .while p.value (rowBody p)
abbrev scanRow (p : Ports r s) : Cmd r s := .seq (savePop p) (rowLoop p)

def loopCost (xs : List ℕ) : ℕ := (xs.map (fun x => 3 * x + 7)).sum + 1

theorem rowLoop_eval (p : Ports r s) (base : State r s) (xs : List ℕ)
    (rest buf count : List Bool) :
    Eval (rowLoop p) (loopCost xs) (afterRowHead p base xs rest buf count)
      (state p base false true rest ((rawList Encoding.encodeNat xs).reverse ++ buf)
        (List.replicate xs.length true ++ count)) := by
  induction xs generalizing buf count with
  | nil =>
    simpa [rowLoop, loopCost, afterRowHead, rawList] using
      (Eval.while_false (test := p.value) (body := rowBody p)
        (a := state p base false true rest (false :: buf) count) (by simp))
  | cons x xs ih =>
    have hinc := increment_eval p base true
      (Encoding.encodeNat x ++ (rawList Encoding.encodeNat xs ++ rest)) (true :: buf) count
    have hnat := copyNat_eval p base x true true
      (rawList Encoding.encodeNat xs ++ rest) (true :: buf) (true :: count)
    have htag := saveRowHead_eval p base xs false true rest
      ((Encoding.encodeNat x).reverse ++ true :: buf) (true :: count)
    have hbody := hinc.seq (hnat.seq htag)
    have h := Eval.while_true (test := p.value) (body := rowBody p)
      (a := afterRowHead p base (x :: xs) rest buf count) (by simp [afterRowHead])
      (by simpa only [afterRowHead, List.append_assoc] using hbody)
      (ih ((Encoding.encodeNat x).reverse ++ true :: buf) (true :: count))
    have hc : (1 + ((3 * x + 3) + 2)) + loopCost xs + 1 = loopCost (x :: xs) := by
      simp only [loopCost, List.map_cons, List.sum_cons]
      omega
    rw [hc] at h
    simpa only [rowLoop, rawList, List.reverse_cons, List.reverse_append,
      List.append_assoc, List.singleton_append, List.length_cons,
      List.replicate_succ', List.cons_append, List.append_nil, List.nil_append] using h

theorem scanRow_eval (p : Ports r s) (base : State r s) (xs : List ℕ)
    (v pr : Bool) (rest buf count : List Bool) :
    Eval (scanRow p) (loopCost xs + 2)
      (state p base v pr (rawList Encoding.encodeNat xs ++ rest) buf count)
      (state p base false true rest ((rawList Encoding.encodeNat xs).reverse ++ buf)
        (List.replicate xs.length true ++ count)) := by
  have h := (saveRowHead_eval p base xs v pr rest buf count).seq
    (rowLoop_eval p base xs rest buf count)
  simpa only [Nat.add_comm] using h

abbrev restore (p : Ports r s) : Cmd r s :=
  .call (StackRoutines.transferProgram p.buffer p.source p.value p.present)

theorem restore_eval (p : Ports r s) (base : State r s) (v pr : Bool)
    (src buf count : List Bool) :
    Eval (restore p) (3 * buf.length + 3) (state p base v pr src buf count)
      (state p base false false (buf.reverse ++ src) [] count) := by
  have hr : readRegs (state p base v pr src buf count).regs p.value p.present none =
      (state p base false false (buf.reverse ++ src) [] count).regs := by
    funext i
    by_cases hv : i = p.value <;> by_cases hp : i = p.present <;>
      simp_all [state, readRegs, p.value_ne_present]
  have hs : StackRoutines.transferStacks p.buffer p.source
      (state p base v pr src buf count).stacks =
      (state p base false false (buf.reverse ++ src) [] count).stacks := by
    funext i
    by_cases hsrc : i = p.source <;> by_cases hb : i = p.buffer <;>
      by_cases hc : i = p.counter <;>
      simp_all [state, StackRoutines.transferStacks, p.source_ne_buffer,
        p.source_ne_counter, p.buffer_ne_counter, Ne.symm p.source_ne_buffer,
        Ne.symm p.source_ne_counter, Ne.symm p.buffer_ne_counter]
  apply Eval.call
  simpa only [ListRegisterProgram.Run, state_buffer, hr, hs,
    StructuredProgram.State.withPC] using
    ListRegisterProgram.transfer_run p.buffer p.source p.value p.present
      (Ne.symm p.source_ne_buffer) p.value_ne_present
      (state p base v pr src buf count).regs (state p base v pr src buf count).stacks

/-- Fixed syntax, independent of the row's values or length. -/
abbrev command (p : Ports r s) : Cmd r s := .seq (scanRow p) (restore p)

/-- Exact actual instruction count for scanning, copying, counting, and restoring. -/
def instructionCost (xs : List ℕ) : ℕ := 6 * xs.sum + 13 * xs.length + 9

theorem loopCost_eq (xs : List ℕ) :
    loopCost xs = 3 * xs.sum + 7 * xs.length + 1 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [loopCost, List.map_cons, List.sum_cons] at ih ⊢
    simp only [List.length_cons]
    omega

/-- The source row and complete unread suffix are preserved, the scratch
stack is restored, and precisely one unary successor is added per entry. -/
theorem command_eval (p : Ports r s) (base : State r s) (xs : List ℕ)
    (v pr : Bool) (rest count : List Bool) :
    Eval (command p) (instructionCost xs)
      (state p base v pr (rawList Encoding.encodeNat xs ++ rest) [] count)
      (state p base false false (rawList Encoding.encodeNat xs ++ rest) []
        (List.replicate xs.length true ++ count)) := by
  have hscan := scanRow_eval p base xs v pr rest [] count
  have hrestore := restore_eval p base false true rest
    (rawList Encoding.encodeNat xs).reverse (List.replicate xs.length true ++ count)
  have hs : Eval (scanRow p) (loopCost xs + 2)
      (state p base v pr (rawList Encoding.encodeNat xs ++ rest) [] count)
      (state p base false true rest (rawList Encoding.encodeNat xs).reverse
        (List.replicate xs.length true ++ count)) := by
    simpa only [List.append_nil] using hscan
  have h := hs.seq hrestore
  have hc : (loopCost xs + 2) +
      (3 * (rawList Encoding.encodeNat xs).reverse.length + 3) = instructionCost xs := by
    rw [List.length_reverse, length_rawClause, loopCost_eq]
    simp only [instructionCost]
    omega
  rw [hc] at h
  simpa only [List.reverse_reverse] using h

theorem command_eval_unary (p : Ports r s) (base : State r s) (xs : List ℕ)
    (A : ℕ) (v pr : Bool) (rest : List Bool) :
    Eval (command p) (instructionCost xs)
      (state p base v pr (rawList Encoding.encodeNat xs ++ rest) [] (List.replicate A true))
      (state p base false false (rawList Encoding.encodeNat xs ++ rest) []
        (List.replicate (A + xs.length) true)) := by
  simpa only [← List.replicate_add, Nat.add_comm] using
    command_eval p base xs v pr rest (List.replicate A true)

theorem instructionCost_le (xs : List ℕ) :
    instructionCost xs ≤ 7 * (rawList Encoding.encodeNat xs).length + 2 := by
  rw [instructionCost, length_rawClause]
  omega

def program (p : Ports r s) := StructuredCalls.compiled (command p) p.source p.source

theorem trace (p : Ports r s) (base : State r s) (xs : List ℕ)
    (v pr : Bool) (rest count : List Bool) :
    Trace (program p) (instructionCost xs + 1)
      ((state p base v pr (rawList Encoding.encodeNat xs ++ rest) [] count).withPC
        (some (program p).entry))
      ((state p base false false (rawList Encoding.encodeNat xs ++ rest) []
        (List.replicate xs.length true ++ count)).withPC none) :=
  StructuredCalls.compiled_halt_trace (command_eval p base xs v pr rest count) p.source p.source

theorem primitive (p : Ports r s) (base : State r s) (xs : List ℕ)
    (v pr : Bool) (rest count : List Bool) :
    Computation.RunsIn (BitProgram.primitive (program p)).step
      (primitiveOverhead (program p) * (instructionCost xs + 1))
      (primitiveCfg (program p)
        ((state p base v pr (rawList Encoding.encodeNat xs ++ rest) [] count).withPC
          (some (program p).entry)))
      (primitiveCfg (program p)
        ((state p base false false (rawList Encoding.encodeNat xs ++ rest) []
          (List.replicate xs.length true ++ count)).withPC none)) :=
  primitive_trace _ (trace p base xs v pr rest count)

end Sudoku.RowBufferProgram

