import Sudoku.FramedWordParser
import Sudoku.MeasuredSATCall

/-!
# A fixed instruction controller for a list of SAT calls

The controller operates on a framed list of input words. Source SAT traces
are invoked through the concrete finite linker; work stacks and registers
are explicitly reset between calls. The input list does not change the
controller's finite instruction table.
-/

namespace Sudoku.SATBatchController

open OAI.Algorithms.SubexponentialSAT
open BitProgram StructuredCalls

def bank {n : ℕ} (i : Fin n) : Fin (n + 3) := i.castAdd 3
def extra (n : ℕ) (i : Fin 3) : Fin (n + 3) := ⟨n + i.val, by omega⟩

theorem bank_injective (n : ℕ) : Function.Injective (@bank n) := by
  intro i j h
  have hv : (bank i).val = (bank j).val := congrArg (fun k : Fin (n + 3) => k.val) h
  exact Fin.ext hv

@[simp] theorem extra_eq_extra {n : ℕ} (i j : Fin 3) : extra n i = extra n j ↔ i = j := by
  constructor
  · intro h
    apply Fin.ext
    have := congrArg Fin.val h
    simp only [extra] at this
    omega
  · intro h; rw [h]

@[simp] theorem bank_ne_extra {n : ℕ} (i : Fin n) (j : Fin 3) : bank i ≠ extra n j := by
  intro h
  have := congrArg Fin.val h
  simp only [bank, extra, Fin.val_castAdd] at this
  omega

@[simp] theorem extra_ne_bank {n : ℕ} (i : Fin 3) (j : Fin n) : extra n i ≠ bank j :=
  Ne.symm (bank_ne_extra j i)

abbrev value (r : ℕ) : Fin (r + 3) := extra r 0
abbrev present (r : ℕ) : Fin (r + 3) := extra r 1
abbrev go (r : ℕ) : Fin (r + 3) := extra r 2
abbrev pending (s : ℕ) : Fin (s + 3) := extra s 0
abbrev temporary (s : ℕ) : Fin (s + 3) := extra s 1
abbrev answer (s : ℕ) : Fin (s + 3) := extra s 2

def wireWords (words : List (List Bool)) : List Bool := words.flatMap FramedWordParser.wire

@[simp] theorem wireWords_nil : wireWords [] = [] := rfl
@[simp] theorem wireWords_cons (word : List Bool) (words : List (List Bool)) :
    wireWords (word :: words) = FramedWordParser.wire word ++ wireWords words := rfl

theorem wireWords_length (ws : List (List Bool)) :
    (wireWords ws).length = 2 * (ws.map List.length).sum + ws.length := by
  induction ws with
  | nil => rfl
  | cons word ws ih =>
      simp only [wireWords_cons, List.length_append, FramedWordParser.wire_length,
        List.map_cons, List.sum_cons, List.length_cons, ih]
      omega

theorem wire_ne_nil (word : List Bool) : FramedWordParser.wire word ≠ [] := by
  cases word <;> simp [FramedWordParser.wire]

variable {r s l : ℕ}

abbrev Data (r s : ℕ) := State (r + 3) (s + 3)

def atom (a : StructuredProgram.Atom (r + 3) (s + 3)) : Cmd (r + 3) (s + 3) :=
  .base (.atom a)

def peekState (port : Fin (s + 3)) (a : Data r s) : Data r s :=
  ⟨readRegs a.regs (value r) (present r) (a.stacks port).head?, a.stacks⟩

def popState (port : Fin (s + 3)) (a : Data r s) : Data r s :=
  ⟨readRegs a.regs (value r) (present r) (a.stacks port).head?,
    Function.update a.stacks port (a.stacks port).tail⟩

def pushState (port : Fin (s + 3)) (a : Data r s) : Data r s :=
  ⟨a.regs, Function.update a.stacks port (a.regs (value r) :: a.stacks port)⟩

def setState (reg : Fin (r + 3)) (bit : Bool) (a : Data r s) : Data r s :=
  ⟨Function.update a.regs reg bit, a.stacks⟩

theorem peek_eval (port : Fin (s + 3)) (a : Data r s) :
    Eval (atom (.peek port (value r) (present r))) 1 a (peekState port a) :=
  .base (.atom _ _)

theorem pop_eval (port : Fin (s + 3)) (a : Data r s) :
    Eval (atom (.pop port (value r) (present r))) 1 a (popState port a) :=
  .base (.atom _ _)

theorem push_eval (port : Fin (s + 3)) (a : Data r s) :
    Eval (atom (.push port (value r))) 1 a (pushState port a) :=
  .base (.atom _ _)

theorem set_eval (reg : Fin (r + 3)) (bit : Bool) (a : Data r s) :
    Eval (atom (.set reg bit)) 1 a (setState reg bit a) := .base (.atom _ _)

/-- At an outer-loop boundary the SAT workspace is genuinely empty and
reset. Only the two parser scratch registers may retain arbitrary bits. -/
structure Ready (words : List (List Bool)) (a : Data r s) : Prop where
  regs : ∀ i : Fin r, a.regs (bank i) = false
  go : a.regs (go r) = true
  work : ∀ i : Fin s, a.stacks (bank i) = []
  pending : a.stacks (pending s) = wireWords words
  temporary : a.stacks (temporary s) = []
  answer : a.stacks (answer s) = []

def parsed (p : Program r s l) (a : Data r s) (word : List Bool)
    (rest : List (List Bool)) : Data r s :=
  ⟨readRegs a.regs (value r) (present r) none,
    FramedWordParser.parsedStacks (pending s) (temporary s) (bank p.inputStack)
      a.stacks word (wireWords rest)⟩

def parse (p : Program r s l) : Cmd (r + 3) (s + 3) :=
  .call (FramedWordParser.program (pending s) (temporary s) (bank p.inputStack)
    (value r) (present r))

theorem parse_eval (p : Program r s l) (a : Data r s) (word : List Bool)
    (rest : List (List Bool))
    (hi : a.stacks (pending s) = wireWords (word :: rest))
    (ht : a.stacks (temporary s) = []) :
    Eval (parse p) (7 * word.length + 5) a (parsed p a word rest) := by
  exact FramedWordParser.call_eval _ _ _ _ _ (by simp) (by simp) (by simp)
    (by simp) word (wireWords rest) a.regs a.stacks hi ht

theorem parsed_regs (p : Program r s l) (a : Data r s) (word : List Bool)
    (rest : List (List Bool)) (i : Fin r) :
    (parsed p a word rest).regs (bank i) = a.regs (bank i) := by
  simp [parsed, readRegs]

theorem parsed_work (p : Program r s l) (a : Data r s) (word : List Bool)
    (rest : List (List Bool)) (hw : ∀ i : Fin s, a.stacks (bank i) = []) (i : Fin s) :
    (parsed p a word rest).stacks (bank i) = if i = p.inputStack then word else [] := by
  by_cases h : i = p.inputStack
  · subst i; simp [parsed, FramedWordParser.parsedStacks, hw]
  · have h' : bank i ≠ bank p.inputStack := fun he => h (bank_injective s he)
    simp [parsed, FramedWordParser.parsedStacks, h', hw, h]

theorem parsed_pending (p : Program r s l) (a : Data r s) (word : List Bool)
    (rest : List (List Bool)) :
    (parsed p a word rest).stacks (pending s) = wireWords rest := by
  simp [parsed, FramedWordParser.parsedStacks]

theorem parsed_temporary (p : Program r s l) (a : Data r s) (word : List Bool)
    (rest : List (List Bool)) :
    (parsed p a word rest).stacks (temporary s) = [] := by
  simp [parsed, FramedWordParser.parsedStacks]

theorem parsed_answer (p : Program r s l) (a : Data r s) (word : List Bool)
    (rest : List (List Bool)) :
    (parsed p a word rest).stacks (answer s) = a.stacks (answer s) := by
  simp [parsed, FramedWordParser.parsedStacks]

theorem parsed_go (p : Program r s l) (a : Data r s) (word : List Bool)
    (rest : List (List Bool)) :
    (parsed p a word rest).regs (go r) = a.regs (go r) := by
  simp [parsed, readRegs]

theorem ready_peek {words : List (List Bool)} {a : Data r s} (h : Ready words a)
    (port : Fin (s + 3)) : Ready words (peekState port a) := by
  refine ⟨?_, ?_, h.work, h.pending, h.temporary, h.answer⟩
  · intro i; simpa [peekState, readRegs] using h.regs i
  · simpa [peekState, readRegs] using h.go

theorem peek_present (port : Fin (s + 3)) (a : Data r s) :
    (peekState port a).regs (present r) = (a.stacks port).head?.isSome := by
  simp [peekState]

theorem peek_value (port : Fin (s + 3)) (a : Data r s) :
    (peekState port a).regs (value r) = (a.stacks port).head?.getD false := by
  exact readRegs_value _ _ _ _ (by simp)

/-- Evidence of an actual execution of the one fixed source program. This
contains no execution or correctness assumption about the controller. -/
structure Run (p : Program r s l) where
  word : List Bool
  bit : Bool
  steps : ℕ
  terminal : State r s
  trace : Trace p steps (initial p word) (terminal.withPC none)
  output : (terminal.stacks p.outputStack).head? = some bit

def words {p : Program r s l} (runs : List (Run p)) : List (List Bool) := runs.map Run.word

def resultBit {p : Program r s l} (runs : List (Run p)) : Bool := runs.any Run.bit

def allowance {p : Program r s l} (run : Run p) : ℕ :=
  3 * run.steps + 9 * run.word.length + 3 * s + r + 20

def budget {p : Program r s l} (runs : List (Run p)) : ℕ :=
  (runs.map allowance).sum

@[simp] theorem words_nil {p : Program r s l} : words ([] : List (Run p)) = [] := rfl
@[simp] theorem words_cons {p : Program r s l} (run : Run p) (runs : List (Run p)) :
    words (run :: runs) = run.word :: words runs := rfl
@[simp] theorem resultBit_nil {p : Program r s l} : resultBit ([] : List (Run p)) = false := rfl
@[simp] theorem resultBit_cons {p : Program r s l} (run : Run p) (runs : List (Run p)) :
    resultBit (run :: runs) = (run.bit || resultBit runs) := by simp [resultBit]
@[simp] theorem budget_nil {p : Program r s l} : budget ([] : List (Run p)) = 0 := rfl
@[simp] theorem budget_cons {p : Program r s l} (run : Run p) (runs : List (Run p)) :
    budget (run :: runs) = allowance run + budget runs := rfl

/-- The source-call wrapper has reset the source banks while retaining the
answer in a separate stack and the unprocessed records in the input stack. -/
structure Completed (rest : List (List Bool)) (bit : Bool) (a : Data r s) : Prop where
  regs : ∀ i : Fin r, a.regs (bank i) = false
  go : a.regs (go r) = true
  work : ∀ i : Fin s, a.stacks (bank i) = []
  pending : a.stacks (pending s) = wireWords rest
  temporary : a.stacks (temporary s) = []
  answer : a.stacks (answer s) = [bit]

theorem completed_peek {rest : List (List Bool)} {bit : Bool} {a : Data r s}
    (h : Completed rest bit a) : Completed rest bit (peekState (answer s) a) := by
  refine ⟨?_, ?_, h.work, h.pending, h.temporary, h.answer⟩
  · intro i; simpa [peekState, readRegs] using h.regs i
  · simpa [peekState, readRegs] using h.go

theorem completed_pop {rest : List (List Bool)} {bit : Bool} {a : Data r s}
    (h : Completed rest bit a) : Ready rest (popState (answer s) a) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; simpa [popState, readRegs] using h.regs i
  · simpa [popState, readRegs] using h.go
  · intro i; simpa [popState] using h.work i
  · simpa [popState] using h.pending
  · simpa [popState] using h.temporary
  · simp [popState, h.answer]

def finish : Cmd (r + 3) (s + 3) :=
  .seq (atom (.peek (answer s) (value r) (present r)))
    (.ite (value r) (atom (.set (go r) false))
      (atom (.pop (answer s) (value r) (present r))))

theorem finish_false {rest : List (List Bool)} {a : Data r s}
    (h : Completed rest false a) :
    ∃ b, Eval finish 3 a b ∧ Ready rest b := by
  refine ⟨popState (answer s) (peekState (answer s) a), ?_,
    completed_pop (completed_peek h)⟩
  have hv : (peekState (answer s) a).regs (value r) = false := by
    rw [peek_value, h.answer]; rfl
  exact (peek_eval _ _).seq (.ite_false hv (pop_eval _ _))

theorem finish_true {rest : List (List Bool)} {a : Data r s}
    (h : Completed rest true a) :
    ∃ b, Eval finish 3 a b ∧ b.regs (go r) = false ∧ b.stacks (answer s) = [true] := by
  refine ⟨setState (go r) false (peekState (answer s) a), ?_, ?_, h.answer⟩
  · have hv : (peekState (answer s) a).regs (value r) = true := by
      rw [peek_value, h.answer]; rfl
    exact (peek_eval _ _).seq (.ite_true hv (set_eval _ _ _))
  · simp [setState]

def noMore : Cmd (r + 3) (s + 3) :=
  .seq (atom (.set (value r) false))
    (.seq (atom (.push (answer s) (value r))) (atom (.set (go r) false)))

theorem noMore_eval (a : Data r s) (ha : a.stacks (answer s) = []) :
    ∃ b, Eval noMore 3 a b ∧ b.regs (go r) = false ∧ b.stacks (answer s) = [false] := by
  refine ⟨setState (go r) false
      (pushState (answer s) (setState (value r) false a)), ?_, ?_, ?_⟩
  · exact (set_eval _ _ _).seq ((push_eval _ _).seq (set_eval _ _ _))
  · simp [setState]
  · simp [setState, pushState, ha]

def record (p : Program r s l) : Cmd (r + 3) (s + 3) :=
  .seq (parse p)
    (MeasuredSATCall.command p bank bank (value r) (present r) (answer s))

theorem record_eval (p : Program r s l) (run : Run p) (rest : List (List Bool))
    (a : Data r s) (h : Ready (run.word :: rest) a) :
    ∃ n b, Eval (record p) n a b ∧
      n ≤ 3 * run.steps + 9 * run.word.length + 3 * s + r + 7 ∧
      Completed rest run.bit b := by
  have hr (i : Fin r) : (parsed p a run.word rest).regs (bank i) = false := by
    rw [parsed_regs]; exact h.regs i
  obtain ⟨n, b, he, hn, hregs, hstacks, hans, hsf, hrf⟩ :=
    MeasuredSATCall.execute_from_state p bank bank (value r) (present r) (answer s)
      (parsed p a run.word rest) (bank_injective r) (bank_injective s)
      (by simp) (by simp) hr (parsed_work p a run.word rest h.work)
      run.trace run.output
  refine ⟨7 * run.word.length + 5 + n, b,
    (parse_eval p a run.word rest h.pending h.temporary).seq he, by omega,
    hregs, ?_, hstacks, ?_, ?_, ?_⟩
  · rw [hrf (go r) (by simp) (by simp) (by simp), parsed_go]
    exact h.go
  · rw [hsf (pending s) (by simp) (by simp), parsed_pending]
  · rw [hsf (temporary s) (by simp) (by simp), parsed_temporary]
  · rw [hans, parsed_answer, h.answer]

def body (p : Program r s l) : Cmd (r + 3) (s + 3) :=
  .seq (atom (.peek (pending s) (value r) (present r)))
    (.ite (present r) (.seq (record p) finish) noMore)

def loop (p : Program r s l) : Cmd (r + 3) (s + 3) := .while (go r) (body p)

def command (p : Program r s l) : Cmd (r + 3) (s + 3) :=
  .seq (atom (.set (go r) true)) (loop p)

theorem pending_present (word : List Bool) (rest : List (List Bool)) (a : Data r s)
    (h : Ready (word :: rest) a) :
    (peekState (pending s) a).regs (present r) = true := by
  rw [peek_present, h.pending, wireWords_cons]
  cases word <;> rfl

theorem body_false (p : Program r s l) (run : Run p) (hbit : run.bit = false)
    (rest : List (List Bool)) (a : Data r s) (h : Ready (run.word :: rest) a) :
    ∃ n b, Eval (body p) n a b ∧
      n ≤ 3 * run.steps + 9 * run.word.length + 3 * s + r + 12 ∧ Ready rest b := by
  obtain ⟨n, b, he, hn, hb⟩ := record_eval p run rest (peekState (pending s) a)
    (ready_peek h _)
  rw [hbit] at hb
  obtain ⟨c, hc, hready⟩ := finish_false hb
  refine ⟨1 + (n + 3 + 1), c, ?_, by omega, hready⟩
  exact (peek_eval _ _).seq (.ite_true (pending_present _ _ _ h) (he.seq hc))

theorem body_true (p : Program r s l) (run : Run p) (hbit : run.bit = true)
    (rest : List (List Bool)) (a : Data r s) (h : Ready (run.word :: rest) a) :
    ∃ n b, Eval (body p) n a b ∧
      n ≤ 3 * run.steps + 9 * run.word.length + 3 * s + r + 12 ∧
      b.regs (go r) = false ∧ b.stacks (answer s) = [true] := by
  obtain ⟨n, b, he, hn, hb⟩ := record_eval p run rest (peekState (pending s) a)
    (ready_peek h _)
  rw [hbit] at hb
  obtain ⟨c, hc, hg, ha⟩ := finish_true hb
  refine ⟨1 + (n + 3 + 1), c, ?_, by omega, hg, ha⟩
  exact (peek_eval _ _).seq (.ite_true (pending_present _ _ _ h) (he.seq hc))

theorem body_empty (p : Program r s l) (a : Data r s) (h : Ready [] a) :
    ∃ b, Eval (body p) 5 a b ∧
      b.regs (go r) = false ∧ b.stacks (answer s) = [false] := by
  obtain ⟨b, he, hg, ha⟩ := noMore_eval (peekState (pending s) a) h.answer
  refine ⟨b, ?_, hg, ha⟩
  have hp : (peekState (pending s) a).regs (present r) = false := by
    rw [peek_present, h.pending]; rfl
  exact (peek_eval _ _).seq (.ite_false hp he)

/-- The loop proof executes the finite syntax. It accounts for every guard,
parser, source instruction, answer capture, and physical workspace reset. -/
theorem loop_eval (p : Program r s l) (runs : List (Run p))
    (a : Data r s) (h : Ready (words runs) a) :
    ∃ n b, Eval (loop p) n a b ∧ n ≤ budget runs + 7 ∧
      b.regs (go r) = false ∧ b.stacks (answer s) = [resultBit runs] := by
  induction runs generalizing a with
  | nil =>
      obtain ⟨b, hb, hg, ha⟩ := body_empty p a h
      refine ⟨7, b, ?_, by simp, hg, ha⟩
      exact .while_true h.go hb (.while_false hg)
  | cons run runs ih =>
      cases hbit : run.bit with
      | false =>
          obtain ⟨n, b, hb, hn, hready⟩ := body_false p run hbit (words runs) a h
          obtain ⟨m, c, hc, hm, hg, ha⟩ := ih b hready
          refine ⟨n + m + 1, c, .while_true h.go hb hc, ?_, hg, ?_⟩
          · simp only [budget_cons, allowance]
            omega
          · simpa [hbit] using ha
      | true =>
          obtain ⟨n, b, hb, hn, hg, ha⟩ := body_true p run hbit (words runs) a h
          refine ⟨n + 1 + 1, b, .while_true h.go hb (.while_false hg), ?_, hg, ?_⟩
          · simp only [budget_cons, allowance]
            omega
          · simpa [hbit] using ha

theorem initial_ready (ws : List (List Bool)) :
    Ready ws (setState (go r) true
      (StructuredProgram.ioState (pending s) (wireWords ws))) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; simp [setState]
  · simp [setState]
  · intro i; simp [setState]
  · simp [setState]
  · simp [setState]
  · simp [setState]

theorem command_eval (p : Program r s l) (runs : List (Run p)) :
    ∃ n b, Eval (command p) n
      (StructuredProgram.ioState (pending s) (wireWords (words runs))) b ∧
      n ≤ budget runs + 8 ∧ b.stacks (answer s) = [resultBit runs] := by
  obtain ⟨n, b, he, hn, _, ha⟩ := loop_eval p runs _ (initial_ready (words runs))
  exact ⟨1 + n, b, (set_eval _ _ _).seq he, by omega, ha⟩

def program (p : Program r s l) : Program (r + 3) (s + 3) (size (command p) + 1) :=
  compiled (command p) (pending s) (answer s)

/-- A concrete instruction trace of one fixed, finite controller, independent
of the number and contents of the SAT instances supplied on its input tape. -/
theorem program_trace (p : Program r s l) (runs : List (Run p)) :
    ∃ n, ∃ b : Data r s, Trace (program p) n
      (initial (program p) (wireWords (words runs))) (b.withPC none) ∧
      n ≤ budget runs + 9 ∧ b.stacks (answer s) = [resultBit runs] := by
  obtain ⟨n, b, he, hn, ha⟩ := command_eval p runs
  exact ⟨n + 1, b, compiled_halt_trace he (pending s) (answer s), by omega, ha⟩

end Sudoku.SATBatchController
