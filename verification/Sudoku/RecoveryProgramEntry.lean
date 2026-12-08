import Sudoku.RecoveryProgram

/-!
# Recovery from one physical input word

The immutable decision context is framed; the remaining input bits are the
membership mask in its original candidate order. A single fixed program
parses this input, makes the initial feasibility call, and executes every
adaptive deletion. This module exposes both its source trace and the verified
primitive-machine simulation of that trace.
-/

namespace Sudoku.RecoveryProgramEntry

open OAI.Algorithms.SubexponentialSAT
open BitProgram StructuredCalls RecoveryProgram

variable {r s l : ℕ}

def inputWord (ctx mask : List Bool) : List Bool := FramedWordParser.wire ctx ++ mask

def initializeEntry : Cmd (r + 4) (s + 8) :=
  .seq (.call (FramedWordParser.program (pending s) (temporary s) (contextPort s)
    (value r) (present r))) (atom (.set (go r) true))

def initialized (ctx mask : List Bool) : Data r s :=
  applyAtom (.set (go r) true)
    ⟨readRegs (fun _ => false) (value r) (present r) none,
      FramedWordParser.parsedStacks (pending s) (temporary s) (contextPort s)
        (StructuredProgram.ioState (r := r + 4) (pending s) (inputWord ctx mask)).stacks ctx mask⟩

theorem initialize_eval (ctx mask : List Bool) :
    Eval initializeEntry (7 * ctx.length + 6)
      (StructuredProgram.ioState (pending s) (inputWord ctx mask))
      (initialized (r := r) (s := s) ctx mask) := by
  have hp := FramedWordParser.call_eval (pending s) (temporary s) (contextPort s)
    (value r) (present r) (by simp) (by simp) (by simp) (by simp) ctx mask
    (fun _ => false) (StructuredProgram.ioState (r := r + 4) (pending s) (inputWord ctx mask)).stacks
    (by simp [inputWord, StructuredProgram.ioState])
    (by simp [StructuredProgram.ioState])
  convert hp.seq (atom_eval (.set (go r) true) _) using 1 <;> first | rfl | omega

theorem initialized_ready (ctx mask : List Bool) :
    Ready ctx [] mask (initialized (r := r) (s := s) ctx mask) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    simp [initialized, applyAtom, StructuredProgram.Atom.eval,
      StructuredProgram.Atom.instr, execInstr, StructuredProgram.State.ofCfg, readRegs,
      FramedWordParser.parsedStacks, StructuredProgram.ioState]

def prepareInitial (p : Program r s l) : Cmd (r + 4) (s + 8) :=
  RecoveryProgramStack.initialQuery (queryPorts p) (value r) (present r)

def preparedInitial (p : Program r s l) (a : Data r s) : Data r s :=
  RecoveryProgramStack.initialQueryState (queryPorts p) (value r) (present r) a

theorem prepareInitial_eval (p : Program r s l) {ctx mask : List Bool} {a : Data r s}
    (h : Ready ctx [] mask a) :
    Eval (prepareInitial p) (7 * ctx.length + 7 * mask.length + 10)
      a (preparedInitial p a) := by
  simpa [prepareInitial, preparedInitial, queryPorts, h.context, h.pending] using
    RecoveryProgramStack.initialQuery_eval (queryPorts p) (queryPorts_injective p)
      (value r) (present r) (by simp) a (h.work p.inputStack) h.temporary

theorem preparedInitial_register (p : Program r s l) (a : Data r s)
    (j : Fin (r + 4)) (hv : j ≠ value r) (hp : j ≠ present r) :
    (preparedInitial p a).regs j = a.regs j :=
  StackRoutines.readRegs_frame _ _ _ _ _ hv hp

theorem preparedInitial_frame (p : Program r s l) (a : Data r s)
    (j : Fin (s + 8)) (hj : j ≠ stackBank p.inputStack) :
    (preparedInitial p a).stacks j = a.stacks j := by
  simp [preparedInitial, RecoveryProgramStack.initialQueryState, queryPorts, hj]

theorem preparedInitial_work (p : Program r s l) {ctx mask : List Bool}
    {a : Data r s} (h : Ready ctx [] mask a) (i : Fin s) :
    (preparedInitial p a).stacks (stackBank i) =
      if i = p.inputStack then ctx ++ mask else [] := by
  by_cases hi : i = p.inputStack
  · subst i
    simp [preparedInitial, RecoveryProgramStack.initialQueryState, queryPorts,
      h.context, h.pending]
  · rw [preparedInitial_frame p a _ (fun he => hi (stackBank_injective s he)), if_neg hi]
    exact h.work i

def initialCall (p : Program r s l) : Cmd (r + 4) (s + 8) :=
  .seq (prepareInitial p)
    (MeasuredSATCall.command p regBank stackBank (value r) (present r) (answer s))

theorem initialCall_eval (p : Program r s l) (ctx mask : List Bool)
    (backend : List Bool → Bool) (T : ℕ)
    (hsource : SourceContract p ctx backend mask.length T)
    (a : Data r s) (h : Ready ctx [] mask a) :
    ∃ n b, Eval (initialCall p) n a b ∧
      n ≤ 3 * T + 9 * (ctx.length + mask.length) + 3 * s + r + 12 ∧
      Stable ctx [] mask [] [backend mask] b := by
  let a₁ := preparedInitial p a
  obtain ⟨t, final, htrace, ht, hout⟩ := hsource mask rfl
  have hr (i : Fin r) : a₁.regs (regBank i) = false := by
    rw [preparedInitial_register p a _ (by simp) (by simp)]
    exact h.regs i
  obtain ⟨n, b, he, hn, hregs, hstacks, hans, hsf, hrf⟩ :=
    MeasuredSATCall.execute_from_state p regBank stackBank (value r) (present r)
      (answer s) a₁ (regBank_injective r) (stackBank_injective s) (by simp) (by simp)
      hr (preparedInitial_work p h) htrace hout
  refine ⟨7 * ctx.length + 7 * mask.length + 10 + n, b,
    (prepareInitial_eval p h).seq he, ?_, ?_⟩
  · simp only [List.length_append] at hn
    omega
  · refine ⟨hregs, ?_, hstacks, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hrf (go r) (by simp) (by simp) (by simp),
        preparedInitial_register p a _ (by simp) (by simp)]
      exact h.go
    · rw [hsf (contextPort s) (by simp) (by simp), preparedInitial_frame p a _ (by simp)]
      exact h.context
    · rw [hsf (pending s) (by simp) (by simp), preparedInitial_frame p a _ (by simp)]
      exact h.pending
    · rw [hsf (done s) (by simp) (by simp), preparedInitial_frame p a _ (by simp)]
      exact h.done
    · rw [hsf (temporary s) (by simp) (by simp), preparedInitial_frame p a _ (by simp)]
      exact h.temporary
    · rw [hsf (reverseTemp s) (by simp) (by simp), preparedInitial_frame p a _ (by simp)]
      exact h.reverseTemp
    · rw [hans, preparedInitial_frame p a _ (by simp), h.answer]
    · rw [hsf (saved s) (by simp) (by simp), preparedInitial_frame p a _ (by simp)]
      exact h.saved
    · rw [hsf (output s) (by simp) (by simp), preparedInitial_frame p a _ (by simp)]
      exact h.output

def clearAnswer (a : Data r s) : Data r s :=
  applyAtom (.pop (answer s) (value r) (present r)) (peekState (answer s) a)

theorem clearAnswer_ready {ctx mask : List Bool} {reply : Bool} {a : Data r s}
    (h : Stable ctx [] mask [] [reply] a) : Ready ctx [] mask (clearAnswer a) := by
  rcases h with ⟨hregs, hgo, hwork, hcontext, hpending, hdone,
    htemporary, hreverseTemp, hanswer, hsaved, houtput⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    simp_all [clearAnswer, peekState, applyAtom, StructuredProgram.Atom.eval,
      StructuredProgram.Atom.instr, execInstr, StructuredProgram.State.ofCfg,
      StructuredProgram.State.withPC, readRegs]

def choose (p : Program r s l) : Cmd (r + 4) (s + 8) :=
  .seq (atom (.peek (answer s) (value r) (present r)))
    (.ite (value r)
      (.seq (atom (.pop (answer s) (value r) (present r))) (loop p))
      (RecoveryProgramStack.pushFalse (output s) (value r)))

theorem choose_eval (p : Program r s l) (ctx mask : List Bool)
    (backend : List Bool → Bool) (T : ℕ)
    (hsource : SourceContract p ctx backend mask.length T)
    (a : Data r s) (h : Stable ctx [] mask [] [backend mask] a) :
    ∃ n b, Eval (choose p) n a b ∧
      n ≤ mask.length * (3 * T + 12 * (ctx.length + mask.length) + 3 * s + r + 32) +
        3 * mask.length + 14 ∧
      b.stacks (output s) = RecoveryProgramSemantics.outputWire backend mask := by
  cases hr : backend mask with
  | false =>
    have htest : (peekState (answer s) a).regs (value r) = false := by
      rw [peek_value, h.answer, hr]
      rfl
    let b := RecoveryProgramStack.pushFalseState (output s) (value r) (peekState (answer s) a)
    refine ⟨4, b, (atom_eval _ _).seq (.ite_false htest
      (RecoveryProgramStack.pushFalse_eval _ _ _)), ?_, ?_⟩
    · omega
    · simp [b, RecoveryProgramStack.pushFalseState, peekState, applyAtom,
        StructuredProgram.Atom.eval, StructuredProgram.Atom.instr, execInstr,
        StructuredProgram.State.ofCfg, h.output, RecoveryProgramSemantics.outputWire, hr]
  | true =>
    have htest : (peekState (answer s) a).regs (value r) = true := by
      rw [peek_value, h.answer, hr]
      rfl
    obtain ⟨n, b, he, hn, _, hout⟩ := loop_eval p ctx backend mask.length T hsource
      [] mask (clearAnswer a) (clearAnswer_ready h) (by simp)
    refine ⟨1 + ((1 + n) + 1), b, (atom_eval _ _).seq
      (.ite_true htest ((atom_eval _ _).seq he)), ?_, ?_⟩
    · omega
    · simpa [RecoveryProgramSemantics.outputWire, hr] using hout

def command (p : Program r s l) : Cmd (r + 4) (s + 8) :=
  .seq initializeEntry (.seq (initialCall p) (choose p))

/-- The instruction table depends on the one fixed decision program, not on
the context, board size, mask, or number of recovery queries. -/
def program (p : Program r s l) :
    Program (r + 4) (s + 8) (StructuredCalls.size (command p) + 1) :=
  StructuredCalls.compiled (command p) (pending s) (output s)

def sourceBound (p : Program r s l) (ctx : List Bool) (m T : ℕ) : ℕ :=
  (m + 1) * (3 * T + 30 * (ctx.length + m + 1) + 3 * s + r + 80)

theorem command_eval (p : Program r s l) (ctx mask : List Bool)
    (backend : List Bool → Bool) (T : ℕ)
    (hsource : SourceContract p ctx backend mask.length T) :
    ∃ n b, Eval (command p) n
      (StructuredProgram.ioState (pending s) (inputWord ctx mask)) b ∧
      n ≤ sourceBound p ctx mask.length T ∧
      b.stacks (output s) = RecoveryProgramSemantics.outputWire backend mask := by
  obtain ⟨n, a, he, hn, hstable⟩ := initialCall_eval p ctx mask backend T hsource
    (initialized ctx mask) (initialized_ready ctx mask)
  obtain ⟨k, b, hb, hk, hout⟩ := choose_eval p ctx mask backend T hsource a hstable
  refine ⟨7 * ctx.length + 6 + (n + k), b,
    (initialize_eval ctx mask).seq (he.seq hb), ?_, hout⟩
  have hstep :
      3 * T + 12 * (ctx.length + mask.length) + 3 * s + r + 32 ≤
        3 * T + 30 * (ctx.length + mask.length + 1) + 3 * s + r + 80 := by omega
  have hm := Nat.mul_le_mul_left mask.length hstep
  unfold sourceBound
  rw [Nat.add_mul, Nat.one_mul]
  omega

/-- A source trace from the actual single-stack input, including its final
halt. The result wire reports infeasibility or returns a complete mask. -/
theorem source_trace (p : Program r s l) (ctx mask : List Bool)
    (backend : List Bool → Bool) (T : ℕ)
    (hsource : SourceContract p ctx backend mask.length T) :
    ∃ n : ℕ, ∃ b : Data r s, Trace (program p) n (initial (program p) (inputWord ctx mask))
      (b.withPC none) ∧ n ≤ sourceBound p ctx mask.length T + 1 ∧
      b.stacks (output s) = RecoveryProgramSemantics.outputWire backend mask := by
  obtain ⟨n, b, he, hn, hout⟩ := command_eval p ctx mask backend T hsource
  exact ⟨n + 1, b, StructuredCalls.compiled_halt_trace he _ _, Nat.add_le_add_right hn 1, hout⟩

/-- The primitive machine performs every parsing, query, call, cleanup,
and recovery instruction. The final source configuration is represented by
the verified compiler's `primitiveCfg`; no free raw-tape decoding is assumed. -/
theorem primitive_runs (p : Program r s l) (ctx mask : List Bool)
    (backend : List Bool → Bool) (T : ℕ)
    (hsource : SourceContract p ctx backend mask.length T) :
    ∃ b : Data r s,
      Computation.RunsIn (BitProgram.primitive (program p)).step
        (BitProgram.primitiveOverhead (program p) * (sourceBound p ctx mask.length T + 1))
        ((BitProgram.primitive (program p)).init (inputWord ctx mask))
        (BitProgram.primitiveCfg (program p) (b.withPC none)) ∧
      b.stacks (output s) = RecoveryProgramSemantics.outputWire backend mask := by
  obtain ⟨n, b, ht, hn, hout⟩ := source_trace p ctx mask backend T hsource
  refine ⟨b, ?_, hout⟩
  have he := BitProgram.primitive_trace (program p) ht
  rw [BitProgram.primitive_initial] at he
  exact he.mono (Nat.mul_le_mul_left _ hn)

open RecoveryProgramMask in
/-- The actual primitive execution returns the selected candidate positions
whose cover correctness is proved by the finite recovery invariant. -/
theorem primitive_recovers (p : Program r s l) (ctx mask result : List Bool)
    (backend : List Bool → Bool) (T budget : ℕ) (Covers : Finset ℕ → Prop)
    (hsource : SourceContract p ctx backend mask.length T)
    (hcorrect : ∀ available ⊆ selected mask,
      backend (maskOf mask.length available) = true ↔
        ∃ chosen ⊆ available, chosen.card ≤ budget ∧ Covers chosen)
    (hresult : RecoveryProgramSemantics.solve backend mask = some result) :
    ∃ b : Data r s,
      Computation.RunsIn (BitProgram.primitive (program p)).step
        (BitProgram.primitiveOverhead (program p) * (sourceBound p ctx mask.length T + 1))
        ((BitProgram.primitive (program p)).init (inputWord ctx mask))
        (BitProgram.primitiveCfg (program p) (b.withPC none)) ∧
      b.stacks (output s) = true :: result ∧ selected result ⊆ selected mask ∧
        (selected result).card ≤ budget ∧ Covers (selected result) := by
  obtain ⟨b, he, hout⟩ := primitive_runs p ctx mask backend T hsource
  rw [RecoveryProgramSemantics.outputWire_of_some backend mask result hresult] at hout
  exact ⟨b, he, hout,
    RecoveryProgramSemantics.solve_some_correct backend mask result budget Covers hcorrect hresult⟩

end Sudoku.RecoveryProgramEntry
