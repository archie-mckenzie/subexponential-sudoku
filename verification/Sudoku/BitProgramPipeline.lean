import Sudoku.MeasuredWordCall
import OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.GuardedCompiler

/-!
Two fixed finite bit programs are joined by an actual preserving word copy
and a physical reset of the first workspace. The second program starts with
its usual one-word input and zero registers. The instruction table is chosen
before any input, intermediate word, or execution certificate.
-/

namespace Sudoku.BitProgramPipeline

open OAI.Algorithms.SubexponentialSAT
open BitProgram StructuredCalls

def low {a b : ℕ} (i : Fin a) : Fin (a + b + 2) := ⟨i.val, by omega⟩
def high {a b : ℕ} (i : Fin b) : Fin (a + b + 2) := ⟨a + i.val, by omega⟩
def extra (a b : ℕ) (i : Fin 2) : Fin (a + b + 2) := ⟨a + b + i.val, by omega⟩

theorem low_injective (a b : ℕ) : Function.Injective (@low a b) := by
  intro i j h
  exact Fin.ext (congrArg (fun k : Fin (a + b + 2) => k.val) h)

theorem high_injective (a b : ℕ) : Function.Injective (@high a b) := by
  intro i j h
  apply Fin.ext
  have hv := congrArg Fin.val h
  simp only [high] at hv
  omega

@[simp] theorem low_eq_low {a b : ℕ} (i j : Fin a) :
    (low i : Fin (a + b + 2)) = low j ↔ i = j := (low_injective a b).eq_iff

@[simp] theorem high_eq_high {a b : ℕ} (i j : Fin b) :
    (high i : Fin (a + b + 2)) = high j ↔ i = j := (high_injective a b).eq_iff

@[simp] theorem low_ne_high {a b : ℕ} (i : Fin a) (j : Fin b) :
    (low i : Fin (a + b + 2)) ≠ high j := by
  intro h
  have hv := congrArg Fin.val h
  simp only [low, high] at hv
  omega

@[simp] theorem high_ne_low {a b : ℕ} (i : Fin b) (j : Fin a) :
    (high i : Fin (a + b + 2)) ≠ low j := Ne.symm (low_ne_high j i)

@[simp] theorem low_ne_extra {a b : ℕ} (i : Fin a) (j : Fin 2) :
    (low i : Fin (a + b + 2)) ≠ extra a b j := by
  intro h
  have hv := congrArg Fin.val h
  simp only [low, extra] at hv
  omega

@[simp] theorem high_ne_extra {a b : ℕ} (i : Fin b) (j : Fin 2) :
    (high i : Fin (a + b + 2)) ≠ extra a b j := by
  intro h
  have hv := congrArg Fin.val h
  simp only [high, extra] at hv
  omega

@[simp] theorem extra_ne_low {a b : ℕ} (i : Fin 2) (j : Fin a) :
    extra a b i ≠ low j := Ne.symm (low_ne_extra j i)

@[simp] theorem extra_ne_high {a b : ℕ} (i : Fin 2) (j : Fin b) :
    extra a b i ≠ high j := Ne.symm (high_ne_extra j i)

@[simp] theorem extra_eq_extra {a b : ℕ} (i j : Fin 2) :
    extra a b i = extra a b j ↔ i = j := by
  constructor
  · intro h
    apply Fin.ext
    have hv := congrArg Fin.val h
    simp only [extra] at hv
    omega
  · rintro rfl
    rfl

variable {r₁ s₁ l₁ r₂ s₂ l₂ : ℕ}

def command (p : Program r₁ s₁ l₁) (q : Program r₂ s₂ l₂) :
    Cmd (r₁ + r₂ + 2) (s₁ + s₂ + 2) :=
  .seq (MeasuredWordCall.command p low low (extra r₁ r₂ 0) (extra r₁ r₂ 1)
    (high q.inputStack) (extra s₁ s₂ 0))
    (.call (ProgramLinking.liftProgram q high high))

def program (p : Program r₁ s₁ l₁) (q : Program r₂ s₂ l₂) :=
  compiled (command p q) (low p.inputStack) (high q.outputStack)

def sourceBound (p : Program r₁ s₁ l₁) (_q : Program r₂ s₂ l₂)
    (input : List Bool) (firstTime secondTime : ℕ) : ℕ :=
  10 * firstTime + 9 * input.length + 3 * s₁ + r₁ + secondTime + 6

theorem command_eval (p : Program r₁ s₁ l₁) (q : Program r₂ s₂ l₂)
    (input middle : List Bool) (firstTime secondTime : ℕ)
    (first : State r₁ s₁) (second : State r₂ s₂)
    (hfirst : Trace p firstTime (initial p input) (first.withPC none))
    (hword : first.stacks p.outputStack = middle)
    (hsecond : Trace q secondTime (initial q middle) (second.withPC none)) :
    ∃ n final, Eval (command p q) n
      (StructuredProgram.ioState (low p.inputStack) input) final ∧
      n + 1 ≤ sourceBound p q input firstTime secondTime ∧
      final.stacks (high q.outputStack) = second.stacks q.outputStack := by
  let a : State (r₁ + r₂ + 2) (s₁ + s₂ + 2) :=
    StructuredProgram.ioState (low p.inputStack) input
  obtain ⟨n, b, hb, hn, _, _, hw, hf, hr⟩ :=
    MeasuredWordCall.execute_from_state p low low (extra r₁ r₂ 0) (extra r₁ r₂ 1)
      (high q.inputStack) (extra s₁ s₂ 0) a
      (low_injective r₁ r₂) (low_injective s₁ s₂)
      (by simp) (by simp) (by simp) (by simp) (by simp [a, StructuredProgram.ioState])
      (by intro i; rfl) (by intro i; simp [a, StructuredProgram.ioState]) hfirst
  have hregs (i : Fin r₂) : b.regs (high i) = false := by
    rw [hr (high i) (by simp) (by simp) (by simp)]
  have hstacks (i : Fin s₂) :
      b.stacks (high i) = if i = q.inputStack then middle else [] := by
    by_cases hi : i = q.inputStack
    · subst i
      rw [hw, hword]
      simp [a, StructuredProgram.ioState]
    · rw [hf (high i) (by simp) (by simpa using hi), if_neg hi]
      simp [a, StructuredProgram.ioState]
  have hq := eval_call_lifted q (@high r₁ r₂) (@high s₁ s₂) b
    (high_injective r₁ r₂) (high_injective s₁ s₂)
    (a := StructuredProgram.ioState q.inputStack middle) (b := second) hsecond
  rw [MeasuredSATCall.embedded_initial_eq q high high b middle
    (high_injective r₁ r₂) (high_injective s₁ s₂) hregs hstacks] at hq
  refine ⟨n + secondTime, embedState high high b second, hb.seq hq, ?_, ?_⟩
  · unfold sourceBound
    omega
  · exact embedState_stack high high b second (high_injective s₁ s₂) q.outputStack

/-- The physical handoff and source halt are included in this bound. -/
theorem source_trace (p : Program r₁ s₁ l₁) (q : Program r₂ s₂ l₂)
    (input middle : List Bool) (firstTime secondTime : ℕ)
    (first : State r₁ s₁) (second : State r₂ s₂)
    (hfirst : Trace p firstTime (initial p input) (first.withPC none))
    (hword : first.stacks p.outputStack = middle)
    (hsecond : Trace q secondTime (initial q middle) (second.withPC none)) :
    ∃ n, ∃ final : State (r₁ + r₂ + 2) (s₁ + s₂ + 2),
      Trace (program p q) n (initial (program p q) input) (final.withPC none) ∧
      n ≤ sourceBound p q input firstTime secondTime ∧
      final.stacks (program p q).outputStack = second.stacks q.outputStack := by
  obtain ⟨n, final, hn, ht, ho⟩ :=
    command_eval p q input middle firstTime secondTime first second hfirst hword hsecond
  exact ⟨n + 1, final, compiled_halt_trace hn _ _, ht, ho⟩

noncomputable abbrev machine (p : Program r₁ s₁ l₁) (q : Program r₂ s₂ l₂) :=
  SqrtLogSpace.GuardedCompiler.primitive (program p q)

/-- The complete final word is present on the primitive output tape. -/
theorem primitive_word_execution (p : Program r₁ s₁ l₁) (q : Program r₂ s₂ l₂)
    (input middle : List Bool) (firstTime secondTime : ℕ)
    (first : State r₁ s₁) (second : State r₂ s₂)
    (hfirst : Trace p firstTime (initial p input) (first.withPC none))
    (hword : first.stacks p.outputStack = middle)
    (hsecond : Trace q secondTime (initial q middle) (second.withPC none)) :
    ∃ c : (machine p q).Cfg,
      Computation.RunsIn (machine p q).step
        (7 * sourceBound p q input firstTime secondTime) ((machine p q).init input) c ∧
      c.state = .inl ((second.stacks q.outputStack).head?.getD false) ∧
      c.tapes (program p q).outputStack =
        Turing.Tape.mk₁ ((second.stacks q.outputStack).map some) := by
  obtain ⟨n, final, hn, ht, ho⟩ :=
    source_trace p q input middle firstTime secondTime first second hfirst hword hsecond
  exact SqrtLogSpace.GuardedCompiler.primitive_word_execution (program p q)
    ⟨n, ht, hn⟩ rfl ho

end Sudoku.BitProgramPipeline
