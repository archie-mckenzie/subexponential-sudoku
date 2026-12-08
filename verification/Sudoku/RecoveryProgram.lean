import Sudoku.MeasuredSATCall
import Sudoku.FramedWordParser
import Sudoku.RecoveryProgramStack
import Sudoku.RecoveryProgramSemantics

/-!
# A fixed bit-program controller for solution recovery

The input consists of a framed, immutable context followed by one membership
bit per original candidate. Candidate positions never change when a bit is
deleted. The decision subroutine receives `context ++ membership`, and is a
fixed finite Boolean-stack program. Source executions, copying, reversal,
tests, answer capture, and physical workspace erasure are all charged.
-/

namespace Sudoku.RecoveryProgram

open OAI.Algorithms.SubexponentialSAT
open BitProgram StructuredCalls

def regBank {r : ℕ} (i : Fin r) : Fin (r + 4) := i.castAdd 4
def stackBank {s : ℕ} (i : Fin s) : Fin (s + 8) := i.castAdd 8
def regExtra (r : ℕ) (i : Fin 4) : Fin (r + 4) := ⟨r + i.val, by omega⟩
def stackExtra (s : ℕ) (i : Fin 8) : Fin (s + 8) := ⟨s + i.val, by omega⟩

theorem regBank_injective (r : ℕ) : Function.Injective (@regBank r) := by
  intro i j h
  exact Fin.ext (congrArg (fun k : Fin (r + 4) => k.val) h)

theorem stackBank_injective (s : ℕ) : Function.Injective (@stackBank s) := by
  intro i j h
  exact Fin.ext (congrArg (fun k : Fin (s + 8) => k.val) h)

@[simp] theorem regExtra_eq {r : ℕ} (i j : Fin 4) :
    regExtra r i = regExtra r j ↔ i = j := by
  constructor
  · intro h; apply Fin.ext
    have := congrArg Fin.val h
    simp only [regExtra] at this
    omega
  · rintro rfl; rfl

@[simp] theorem stackExtra_eq {s : ℕ} (i j : Fin 8) :
    stackExtra s i = stackExtra s j ↔ i = j := by
  constructor
  · intro h; apply Fin.ext
    have := congrArg Fin.val h
    simp only [stackExtra] at this
    omega
  · rintro rfl; rfl

@[simp] theorem regBank_ne_extra {r : ℕ} (i : Fin r) (j : Fin 4) :
    regBank i ≠ regExtra r j := by
  intro h
  have := congrArg Fin.val h
  simp only [regBank, regExtra, Fin.val_castAdd] at this
  omega

@[simp] theorem regExtra_ne_bank {r : ℕ} (i : Fin 4) (j : Fin r) :
    regExtra r i ≠ regBank j := Ne.symm (regBank_ne_extra j i)

@[simp] theorem stackBank_ne_extra {s : ℕ} (i : Fin s) (j : Fin 8) :
    stackBank i ≠ stackExtra s j := by
  intro h
  have := congrArg Fin.val h
  simp only [stackBank, stackExtra, Fin.val_castAdd] at this
  omega

@[simp] theorem stackExtra_ne_bank {s : ℕ} (i : Fin 8) (j : Fin s) :
    stackExtra s i ≠ stackBank j := Ne.symm (stackBank_ne_extra j i)

abbrev value (r : ℕ) : Fin (r + 4) := regExtra r 0
abbrev present (r : ℕ) : Fin (r + 4) := regExtra r 1
abbrev keep (r : ℕ) : Fin (r + 4) := regExtra r 2
abbrev go (r : ℕ) : Fin (r + 4) := regExtra r 3
abbrev contextPort (s : ℕ) : Fin (s + 8) := stackExtra s 0
abbrev pending (s : ℕ) : Fin (s + 8) := stackExtra s 1
abbrev done (s : ℕ) : Fin (s + 8) := stackExtra s 2
abbrev temporary (s : ℕ) : Fin (s + 8) := stackExtra s 3
abbrev reverseTemp (s : ℕ) : Fin (s + 8) := stackExtra s 4
abbrev answer (s : ℕ) : Fin (s + 8) := stackExtra s 5
abbrev saved (s : ℕ) : Fin (s + 8) := stackExtra s 6
abbrev output (s : ℕ) : Fin (s + 8) := stackExtra s 7

variable {r s l : ℕ}

abbrev Data (r s : ℕ) := State (r + 4) (s + 8)

def atom (a : StructuredProgram.Atom (r + 4) (s + 8)) : Cmd (r + 4) (s + 8) :=
  .base (.atom a)

def applyAtom (op : StructuredProgram.Atom (r + 4) (s + 8))
    (a : Data r s) : Data r s := op.eval a

theorem atom_eval (op : StructuredProgram.Atom (r + 4) (s + 8)) (a : Data r s) :
    Eval (atom op) 1 a (applyAtom op a) := .base (.atom _ _)

def peekState (port : Fin (s + 8)) (a : Data r s) : Data r s :=
  applyAtom (.peek port (value r) (present r)) a

theorem peek_value (port : Fin (s + 8)) (a : Data r s) :
    (peekState port a).regs (value r) = (a.stacks port).head?.getD false := by
  simp only [peekState, applyAtom, StructuredProgram.Atom.eval,
    StructuredProgram.Atom.instr, execInstr, StructuredProgram.State.ofCfg,
    StructuredProgram.State.withPC]
  exact readRegs_value _ _ _ _ (by simp)

theorem peek_present (port : Fin (s + 8)) (a : Data r s) :
    (peekState port a).regs (present r) = (a.stacks port).head?.isSome := by
  simp [peekState, applyAtom, StructuredProgram.Atom.eval,
    StructuredProgram.Atom.instr, execInstr, StructuredProgram.State.ofCfg, readRegs]

structure Stable (ctx prefixRev todo savedWord answerWord : List Bool)
    (a : Data r s) : Prop where
  regs : ∀ i : Fin r, a.regs (regBank i) = false
  go : a.regs (go r) = true
  work : ∀ i : Fin s, a.stacks (stackBank i) = []
  context : a.stacks (contextPort s) = ctx
  pending : a.stacks (pending s) = todo
  done : a.stacks (done s) = prefixRev
  temporary : a.stacks (temporary s) = []
  reverseTemp : a.stacks (reverseTemp s) = []
  answer : a.stacks (answer s) = answerWord
  saved : a.stacks (saved s) = savedWord
  output : a.stacks (output s) = []

abbrev Ready (ctx prefixRev todo : List Bool) (a : Data r s) : Prop :=
  Stable ctx prefixRev todo [] [] a

theorem ready_peek {ctx prefixRev todo : List Bool} {a : Data r s}
    (h : Ready ctx prefixRev todo a) (port : Fin (s + 8)) :
    Ready ctx prefixRev todo (peekState port a) := by
  refine ⟨?_, ?_, h.work, h.context, h.pending, h.done,
    h.temporary, h.reverseTemp, h.answer, h.saved, h.output⟩
  · intro i
    simpa [peekState, applyAtom, StructuredProgram.Atom.eval,
      StructuredProgram.Atom.instr, execInstr, StructuredProgram.State.ofCfg, readRegs] using h.regs i
  · simpa [peekState, applyAtom, StructuredProgram.Atom.eval,
      StructuredProgram.Atom.instr, execInstr, StructuredProgram.State.ofCfg, readRegs] using h.go

/-- The source contract supplies traces of one fixed decision program, on
all membership masks of the specified length. It supplies no controller
execution or preprocessing charge. -/
def SourceContract (p : Program r s l) (ctx : List Bool)
    (decide : List Bool → Bool) (m T : ℕ) : Prop :=
  ∀ mask : List Bool, mask.length = m →
    ∃ t : ℕ, ∃ b : State r s, Trace p t (initial p (ctx ++ mask)) (b.withPC none) ∧
      t ≤ T ∧ (b.stacks p.outputStack).head? = some (decide mask)

def queryPorts (p : Program r s l) : Fin 6 → Fin (s + 8) :=
  ![contextPort s, done s, pending s, stackBank p.inputStack,
    temporary s, reverseTemp s]

theorem queryPorts_injective (p : Program r s l) : Function.Injective (queryPorts p) := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp [queryPorts] at h ⊢

def saveHead : Cmd (r + 4) (s + 8) :=
  .seq (atom (.pop (pending s) (value r) (present r)))
    (atom (.push (saved s) (value r)))

def savedHead (a : Data r s) : Data r s :=
  applyAtom (.push (saved s) (value r))
    (applyAtom (.pop (pending s) (value r) (present r)) a)

theorem saveHead_eval (a : Data r s) : Eval saveHead 2 a (savedHead a) :=
  (atom_eval _ _).seq (atom_eval _ _)

def finishStep : Cmd (r + 4) (s + 8) :=
  .seq (atom (.pop (answer s) (keep r) (present r)))
    (.seq (atom (.pop (saved s) (value r) (present r)))
      (.seq (atom (.bnot (keep r) (keep r)))
        (.seq (atom (.band (value r) (value r) (keep r)))
          (atom (.push (done s) (value r))))))

def finishedStep (a : Data r s) : Data r s :=
  applyAtom (.push (done s) (value r))
    (applyAtom (.band (value r) (value r) (keep r))
      (applyAtom (.bnot (keep r) (keep r))
        (applyAtom (.pop (saved s) (value r) (present r))
          (applyAtom (.pop (answer s) (keep r) (present r)) a))))

theorem finishStep_eval (a : Data r s) : Eval finishStep 5 a (finishedStep a) :=
  (atom_eval _ _).seq ((atom_eval _ _).seq ((atom_eval _ _).seq
    ((atom_eval _ _).seq (atom_eval _ _))))

theorem savedHead_stable {ctx prefixRev tail : List Bool} {head : Bool}
    {a : Data r s} (h : Ready ctx prefixRev (head :: tail) a) :
    Stable ctx prefixRev tail [head] [] (savedHead a) := by
  rcases h with ⟨hregs, hgo, hwork, hcontext, hpending, hdone,
    htemporary, hreverseTemp, hanswer, hsaved, houtput⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    simp_all [savedHead, applyAtom, StructuredProgram.Atom.eval,
      StructuredProgram.Atom.instr, execInstr, StructuredProgram.State.ofCfg,
      StructuredProgram.State.withPC, readRegs]

theorem finishStep_ready {ctx prefixRev tail : List Bool} {head reply : Bool}
    {a : Data r s} (h : Stable ctx prefixRev tail [head] [reply] a) :
    Ready ctx ((head && !reply) :: prefixRev) tail (finishedStep a) := by
  rcases h with ⟨hregs, hgo, hwork, hcontext, hpending, hdone,
    htemporary, hreverseTemp, hanswer, hsaved, houtput⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    simp_all [finishedStep, applyAtom, StructuredProgram.Atom.eval,
      StructuredProgram.Atom.instr, execInstr, StructuredProgram.State.ofCfg,
      StructuredProgram.State.withPC, readRegs]

def prepare (p : Program r s l) : Cmd (r + 4) (s + 8) :=
  RecoveryProgramStack.query (queryPorts p) (value r) (present r)

def prepared (p : Program r s l) (a : Data r s) : Data r s :=
  RecoveryProgramStack.queryState (queryPorts p) (value r) (present r) a

theorem prepare_eval (p : Program r s l)
    {ctx prefixRev tail savedWord answerWord : List Bool} {a : Data r s}
    (h : Stable ctx prefixRev tail savedWord answerWord a) :
    Eval (prepare p) (7 * ctx.length + 10 * prefixRev.length + 7 * tail.length + 20)
      a (prepared p a) := by
  have ht := RecoveryProgramStack.query_eval (queryPorts p) (queryPorts_injective p)
    (value r) (present r) (by simp) a (h.work p.inputStack) h.temporary h.reverseTemp
  simpa [prepare, prepared, RecoveryProgramStack.queryTime, queryPorts, h.context, h.done,
    h.pending] using ht

theorem prepared_register (p : Program r s l) (a : Data r s) (j : Fin (r + 4))
    (hv : j ≠ value r) (hp : j ≠ present r) :
    (prepared p a).regs j = a.regs j :=
  RecoveryProgramStack.query_register_frame _ _ _ _ _ hv hp

theorem prepared_frame (p : Program r s l) (a : Data r s) (j : Fin (s + 8))
    (hj : j ≠ stackBank p.inputStack) :
    (prepared p a).stacks j = a.stacks j :=
  RecoveryProgramStack.query_frame _ _ _ _ _ hj

theorem prepared_work (p : Program r s l)
    {ctx prefixRev tail savedWord answerWord : List Bool} {a : Data r s}
    (h : Stable ctx prefixRev tail savedWord answerWord a) (i : Fin s) :
    (prepared p a).stacks (stackBank i) =
      if i = p.inputStack then
        ctx ++ RecoveryProgramSemantics.query prefixRev tail else [] := by
  by_cases hi : i = p.inputStack
  · subst i
    simpa [prepared, RecoveryProgramStack.queryState, queryPorts,
      h.context, h.done, h.pending, RecoveryProgramSemantics.query,
      RecoveryProgramSemantics.current, List.append_assoc]
  · have hb : stackBank i ≠ stackBank p.inputStack :=
      fun he => hi (stackBank_injective s he)
    rw [prepared_frame p a _ hb, if_neg hi]
    exact h.work i

def stepCommand (p : Program r s l) : Cmd (r + 4) (s + 8) :=
  .seq saveHead (.seq (prepare p)
    (.seq (MeasuredSATCall.command p regBank stackBank (value r) (present r) (answer s))
      finishStep))

/-- A single deletion attempts an actual decision call and leaves the
original candidate indexing unchanged. The stated time counts every bit
instruction, including copying the immutable context and clearing the call. -/
theorem step_eval (p : Program r s l) (ctx : List Bool) (backend : List Bool → Bool)
    (m T : ℕ) (hsource : SourceContract p ctx backend m T)
    (prefixRev tail : List Bool) (head : Bool) (a : Data r s)
    (h : Ready ctx prefixRev (head :: tail) a)
    (hlen : prefixRev.length + (head :: tail).length = m) :
    ∃ n b, Eval (stepCommand p) n a b ∧
      n ≤ 3 * T + 12 * (ctx.length + m) + 3 * s + r + 29 ∧
      Ready ctx (RecoveryProgramSemantics.nextBit backend prefixRev head tail :: prefixRev)
        tail b := by
  let a₁ := savedHead a
  have h₁ : Stable ctx prefixRev tail [head] [] a₁ := savedHead_stable h
  let a₂ := prepared p a₁
  have hquerylen : (RecoveryProgramSemantics.query prefixRev tail).length = m := by
    simp only [RecoveryProgramSemantics.query, RecoveryProgramSemantics.current,
      List.length_append, List.length_reverse, List.length_cons] at ⊢
    simpa only [List.length_cons] using hlen
  obtain ⟨t, final, htrace, ht, hout⟩ := hsource _ hquerylen
  have hr (i : Fin r) : a₂.regs (regBank i) = false := by
    rw [prepared_register p a₁ _ (by simp) (by simp)]
    exact h₁.regs i
  obtain ⟨n, b, he, hn, hregs, hstacks, hans, hsf, hrf⟩ :=
    MeasuredSATCall.execute_from_state p regBank stackBank (value r) (present r)
      (answer s) a₂ (regBank_injective r) (stackBank_injective s) (by simp) (by simp)
      hr (prepared_work p h₁) htrace hout
  have hb : Stable ctx prefixRev tail [head]
      [backend (RecoveryProgramSemantics.query prefixRev tail)] b := by
    refine ⟨hregs, ?_, hstacks, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hrf (go r) (by simp) (by simp) (by simp),
        prepared_register p a₁ _ (by simp) (by simp)]
      exact h₁.go
    · rw [hsf (contextPort s) (by simp) (by simp), prepared_frame p a₁ _ (by simp)]
      exact h₁.context
    · rw [hsf (pending s) (by simp) (by simp), prepared_frame p a₁ _ (by simp)]
      exact h₁.pending
    · rw [hsf (done s) (by simp) (by simp), prepared_frame p a₁ _ (by simp)]
      exact h₁.done
    · rw [hsf (temporary s) (by simp) (by simp), prepared_frame p a₁ _ (by simp)]
      exact h₁.temporary
    · rw [hsf (reverseTemp s) (by simp) (by simp), prepared_frame p a₁ _ (by simp)]
      exact h₁.reverseTemp
    · rw [hans, prepared_frame p a₁ _ (by simp), h₁.answer]
    · rw [hsf (saved s) (by simp) (by simp), prepared_frame p a₁ _ (by simp)]
      exact h₁.saved
    · rw [hsf (output s) (by simp) (by simp), prepared_frame p a₁ _ (by simp)]
      exact h₁.output
  refine ⟨2 + ((7 * ctx.length + 10 * prefixRev.length + 7 * tail.length + 20) +
      (n + 5)), finishedStep b, ?_, ?_, finishStep_ready hb⟩
  · exact (saveHead_eval a).seq ((prepare_eval p h₁).seq (he.seq (finishStep_eval b)))
  · simp only [List.length_append, hquerylen] at hn
    simp only [List.length_cons] at hlen
    omega

def noMore : Cmd (r + 4) (s + 8) :=
  .seq (RecoveryProgramStack.transfer (done s) (output s) (value r) (present r))
    (.seq (atom (.set (value r) true))
      (.seq (atom (.push (output s) (value r))) (atom (.set (go r) false))))

def body (p : Program r s l) : Cmd (r + 4) (s + 8) :=
  .seq (atom (.peek (pending s) (value r) (present r)))
    (.ite (present r) (stepCommand p) noMore)

def loop (p : Program r s l) : Cmd (r + 4) (s + 8) := .while (go r) (body p)

theorem noMore_eval (ctx prefixRev : List Bool) (a : Data r s)
    (h : Ready ctx prefixRev [] a) :
    ∃ b, Eval noMore (3 * prefixRev.length + 6) a b ∧
      b.regs (go r) = false ∧ b.stacks (output s) = true :: prefixRev.reverse := by
  let a₁ := RecoveryProgramStack.transferState (done s) (output s) (value r) (present r) a
  let a₂ := applyAtom (.set (value r) true) a₁
  let a₃ := applyAtom (.push (output s) (value r)) a₂
  let a₄ := applyAtom (.set (go r) false) a₃
  refine ⟨a₄, ?_, ?_, ?_⟩
  · have ht := RecoveryProgramStack.transfer_eval (done s) (output s) (value r)
      (present r) (by simp) (by simp) a
    rw [h.done] at ht
    have he := ht.seq ((atom_eval (.set (value r) true) a₁).seq
      ((atom_eval (.push (output s) (value r)) a₂).seq
        (atom_eval (.set (go r) false) a₃)))
    convert he using 1 <;> first | rfl | omega
  · simp [a₄, applyAtom, StructuredProgram.Atom.eval, StructuredProgram.Atom.instr,
      execInstr, StructuredProgram.State.ofCfg]
  · simp [a₄, a₃, a₂, a₁, applyAtom, StructuredProgram.Atom.eval,
      StructuredProgram.Atom.instr, execInstr, StructuredProgram.State.ofCfg,
      RecoveryProgramStack.transferState,
      StackRoutines.transferStacks, h.output, h.done]

/-- Uniform runtime for the actual fixed recovery loop. The source bound
is uniform over every membership mask of the original length, so it applies
to the adaptive queries as well. -/
theorem loop_eval (p : Program r s l) (ctx : List Bool) (backend : List Bool → Bool)
    (m T : ℕ) (hsource : SourceContract p ctx backend m T)
    (prefixRev todo : List Bool) (a : Data r s) (h : Ready ctx prefixRev todo a)
    (hlen : prefixRev.length + todo.length = m) :
    ∃ n b, Eval (loop p) n a b ∧
      n ≤ todo.length * (3 * T + 12 * (ctx.length + m) + 3 * s + r + 32) +
        3 * m + 10 ∧
      b.regs (go r) = false ∧
      b.stacks (output s) = true :: RecoveryProgramSemantics.run backend prefixRev todo := by
  induction todo generalizing prefixRev a with
  | nil =>
      have hp := ready_peek h (pending s)
      obtain ⟨b, hb, hg, ho⟩ := noMore_eval ctx prefixRev _ hp
      have he : (peekState (pending s) a).regs (present r) = false := by
        rw [peek_present, h.pending]; rfl
      have hbody : Eval (body p) (1 + (3 * prefixRev.length + 6 + 1)) a b :=
        (atom_eval (.peek (pending s) (value r) (present r)) a).seq (.ite_false he hb)
      refine ⟨1 + (3 * prefixRev.length + 6 + 1) + 1 + 1, b,
        .while_true h.go hbody (.while_false hg), ?_, hg, ho⟩
      simp only [List.length_nil, Nat.add_zero] at hlen
      simp only [List.length_nil, Nat.zero_mul, Nat.zero_add]
      omega
  | cons head tail ih =>
      obtain ⟨n, b, hb, hn, hready⟩ := step_eval p ctx backend m T hsource
        prefixRev tail head (peekState (pending s) a) (ready_peek h _) hlen
      have he : (peekState (pending s) a).regs (present r) = true := by
        rw [peek_present, h.pending]; rfl
      have hbody : Eval (body p) (1 + (n + 1)) a b :=
        (atom_eval _ _).seq (.ite_true he hb)
      have hlen' :
          (RecoveryProgramSemantics.nextBit backend prefixRev head tail :: prefixRev).length +
            tail.length = m := by
        simp only [List.length_cons] at hlen ⊢
        omega
      obtain ⟨k, c, hc, hk, hg, ho⟩ := ih _ b hready hlen'
      refine ⟨1 + (n + 1) + k + 1, c, .while_true h.go hbody hc, ?_, hg, ho⟩
      simp only [List.length_cons, Nat.add_mul, Nat.one_mul]
      omega

end Sudoku.RecoveryProgram
