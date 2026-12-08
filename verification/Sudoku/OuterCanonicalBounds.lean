import Sudoku.OuterPreprocessingPorts
import Sudoku.MeasuredWordCall
import Sudoku.CoverSentinelProgram
import Sudoku.CoverFiniteBudgetProgram

/-!
# Paid construction of the canonical-query bounds in the outer workspace

Both bounds are constructed from copies of the original membership word.
The fixed constructors inspect only its length. The returned binary words
are copied to permanent caller stacks before the constructors' registers
and stacks are physically reset. Every other caller field is preserved.
-/

namespace Sudoku.OuterCanonicalBounds

open OAI.Algorithms.SubexponentialSAT BitProgram StructuredCalls
open OuterPreprocessingPorts

abbrev register : Fin 2 → Fin 40 := registers (by decide)
abbrev stack : Fin 2 → Fin 160 := «stacks» (by decide)

private theorem outside_stack (j : Fin 160) (hj : 2 ≤ j.val) :
    ¬ ∃ i, stack i = j := by
  rintro ⟨i, hi⟩
  have he := congrArg (fun i : Fin 160 => i.val) hi
  change i.val = j.val at he
  have := i.isLt
  omega

private theorem outside_register (j : Fin 40) (hj : 2 ≤ j.val) :
    ¬ ∃ i, register i = j := by
  rintro ⟨i, hi⟩
  have he := congrArg (fun i : Fin 40 => i.val) hi
  change i.val = j.val at he
  have := i.isLt
  omega

abbrev copyInput : Code := copy Port.retained 0

def copied (a : Data) : Data :=
  RecoveryProgramStack.copyState Port.retained 0 Reg.value Reg.present a

private theorem copied_stack_frame (a : Data) (j : Fin 160) (hj : j ≠ 0) :
    (copied a).stacks j = a.stacks j := by
  simp only [copied, RecoveryProgramStack.copyState, StackRoutines.copyStacks,
    Function.update_of_ne hj]

private theorem copied_register_frame (a : Data) (j : Fin 40)
    (hv : j ≠ Reg.value) (hp : j ≠ Reg.present) :
    (copied a).regs j = a.regs j :=
  StackRoutines.readRegs_frame a.regs Reg.value Reg.present j none hv hp

abbrev one {l : ℕ} (p : Program 2 2 l) (destination : Fin 160) : Code :=
  .seq copyInput (MeasuredWordCall.command p register stack Reg.value Reg.present
    destination Port.temporary)

/-- These two finite calls do not depend on the number of candidates. -/
abbrev command : Code :=
  .seq (one CoverSentinelProgram.program Port.sentinel)
    (one CoverFiniteBudgetProgram.program Port.finiteBudget)

abbrev program := compiled command Port.retained Port.sentinel

structure Ready (a : Data) : Prop where
  core : CoreEmpty a
  temporary : a.stacks Port.temporary = []
  sentinel : a.stacks Port.sentinel = []
  finiteBudget : a.stacks Port.finiteBudget = []

structure Result (a b : Data) : Prop where
  core : CoreEmpty b
  temporary : b.stacks Port.temporary = []
  sentinel : b.stacks Port.sentinel = CoverSentinelProgram.word (a.stacks Port.retained).length
  finiteBudget : b.stacks Port.finiteBudget =
    CoverFiniteBudgetProgram.word (a.stacks Port.retained).length
  «stacks» : ∀ j : Fin 160, 64 ≤ j.val → j ≠ Port.sentinel → j ≠ Port.finiteBudget →
    b.stacks j = a.stacks j
  registers : ∀ j : Fin 40, 32 ≤ j.val → j ≠ Reg.value → j ≠ Reg.present →
    b.regs j = a.regs j

def sourceBound (m : ℕ) : ℕ := 300 * (m + 1)

private def done (output : Word) : State 2 2 := ⟨![false, false], ![[], output]⟩

/-- Internal call-composition lemma. Its trace premise is instantiated below
with each constructor's checked literal source program. -/
private theorem one_eval {l : ℕ} (p : Program 2 2 l)
    (hinput : p.inputStack = 0) (houtput : p.outputStack = 1)
    (destination : Fin 160) (hdestination : 64 ≤ destination.val)
    (hdt : destination ≠ Port.temporary) (a : Data)
    (hcore : CoreEmpty a) (htmp : a.stacks Port.temporary = [])
    (hdempty : a.stacks destination = []) (t : ℕ) (output : Word)
    (htrace : Trace p t (initial p (a.stacks Port.retained)) ((done output).withPC none)) :
    ∃ n b, Eval (one p destination) n a b ∧
      n ≤ 10 * t + 16 * (a.stacks Port.retained).length + 18 ∧
      CoreEmpty b ∧ b.stacks Port.temporary = [] ∧ b.stacks destination = output ∧
      (∀ j : Fin 160, 64 ≤ j.val → j ≠ destination → b.stacks j = a.stacks j) ∧
      (∀ j : Fin 40, 32 ≤ j.val → j ≠ Reg.value → j ≠ Reg.present →
        b.regs j = a.regs j) := by
  have hcopy := RecoveryProgramStack.copy_eval Port.retained (0 : Fin 160)
    Port.temporary Reg.value Reg.present (by decide) (by decide) (by decide) (by decide) a htmp
  have hcoreStack (i : Fin 2) : a.stacks (stack i) = [] :=
    hcore.1 (i.castLE (by decide))
  have hcoreReg (i : Fin 2) : a.regs (register i) = false :=
    hcore.2 (i.castLE (by decide))
  have hzero : a.stacks 0 = [] := hcoreStack 0
  have hregs : ∀ i, (copied a).regs (register i) = false := by
    intro i
    have hv : register i ≠ Reg.value := by
      intro h
      have he := congrArg (fun i : Fin 40 => i.val) h
      change i.val = 36 at he
      have := i.isLt
      omega
    have hp : register i ≠ Reg.present := by
      intro h
      have he := congrArg (fun i : Fin 40 => i.val) h
      change i.val = 37 at he
      have := i.isLt
      omega
    rw [copied_register_frame a (register i) hv hp]
    exact hcoreReg i
  have hstacks : ∀ i, (copied a).stacks (stack i) =
      if i = p.inputStack then a.stacks Port.retained else [] := by
    intro i
    rw [hinput]
    by_cases hi : i = 0
    · subst i
      simp only [copied, RecoveryProgramStack.copyState, StackRoutines.copyStacks,
        show stack 0 = (0 : Fin 160) from rfl, Function.update_self, hzero,
        List.append_nil, ↓reduceIte]
    · have hz : stack i ≠ 0 := by
        intro he
        apply hi
        exact Fin.ext (congrArg (fun j : Fin 160 => j.val) he)
      rw [if_neg hi, copied_stack_frame a (stack i) hz]
      exact hcoreStack i
  have htmp' : (copied a).stacks Port.temporary = [] := by
    rw [copied_stack_frame a Port.temporary (by decide)]
    exact htmp
  obtain ⟨n, b, he, hn, hbregs, hbstacks, hbout, hsframe, hrframe⟩ :=
    MeasuredWordCall.execute_from_state p register stack Reg.value Reg.present
      destination Port.temporary (copied a) (registers_injective (by decide))
      (stacks_injective (by decide)) (outside_stack destination (by omega))
      (outside_stack Port.temporary (by decide)) hdt.symm (by decide) htmp'
      hregs hstacks htrace
  have hcoreB : CoreEmpty b := by
    constructor
    · intro i
      by_cases hi : i.val < 2
      · let j : Fin 2 := ⟨i.val, hi⟩
        have hj : stack j = «stacks» (by decide) i := Fin.ext rfl
        simpa only [hj] using hbstacks j
      · have houtside := outside_stack («stacks» (by decide) i) (by change 2 ≤ i.val; omega)
        have hne : «stacks» (by decide) i ≠ destination := by
          intro he
          have hv := congrArg (fun j : Fin 160 => j.val) he
          change i.val = destination.val at hv
          have := i.isLt
          omega
        have hz : «stacks» (by decide) i ≠ (0 : Fin 160) := by
          intro he
          have hv := congrArg (fun j : Fin 160 => j.val) he
          change i.val = 0 at hv
          omega
        rw [hsframe _ houtside hne, copied_stack_frame a _ hz]
        exact hcore.1 i
    · intro i
      by_cases hi : i.val < 2
      · let j : Fin 2 := ⟨i.val, hi⟩
        have hj : register j = registers (by decide) i := Fin.ext rfl
        simpa only [hj] using hbregs j
      · have houtside := outside_register (registers (by decide) i)
          (by change 2 ≤ i.val; omega)
        have hv : registers (by decide) i ≠ Reg.value := by
          intro he
          have hx := congrArg (fun j : Fin 40 => j.val) he
          change i.val = 36 at hx
          have := i.isLt
          omega
        have hp : registers (by decide) i ≠ Reg.present := by
          intro he
          have hx := congrArg (fun j : Fin 40 => j.val) he
          change i.val = 37 at hx
          have := i.isLt
          omega
        rw [hrframe _ houtside hv hp, copied_register_frame a _ hv hp]
        exact hcore.2 i
  have htempB : b.stacks Port.temporary = [] := by
    rw [hsframe _ (outside_stack Port.temporary (by decide)) hdt.symm]
    exact htmp'
  have hdest0 : destination ≠ (0 : Fin 160) := by
    intro he
    subst destination
    norm_num at hdestination
  have hout : b.stacks destination = output := by
    rw [copied_stack_frame a destination hdest0, hdempty] at hbout
    simpa [houtput, done] using hbout
  refine ⟨7 * (a.stacks Port.retained).length + 5 + n, b,
    hcopy.seq he, by omega, hcoreB, htempB, hout, ?_, ?_⟩
  · intro j hj hne
    have hz : j ≠ 0 := by intro he; subst j; norm_num at hj
    rw [hsframe j (outside_stack j (by omega)) hne, copied_stack_frame a j hz]
  · intro j hj hv hp
    rw [hrframe j (outside_register j (by omega)) hv hp,
      copied_register_frame a j hv hp]

/-- Both permanent binary words are constructed by actual fixed calls,
including preserving copies and complete cleanup of the called workspaces. -/
theorem command_eval (a : Data) (ha : Ready a) :
    ∃ n b, Eval command n a b ∧
      n ≤ sourceBound (a.stacks Port.retained).length ∧ Result a b := by
  obtain ⟨n₁, a₁, h₁, hn₁, hc₁, ht₁, hs₁, hf₁, hr₁⟩ :=
    one_eval CoverSentinelProgram.program rfl rfl Port.sentinel (by decide) (by decide)
      a ha.core ha.temporary ha.sentinel (5 * (a.stacks Port.retained).length + 7)
      (CoverSentinelProgram.word (a.stacks Port.retained).length)
      (CoverSentinelProgram.source_trace (a.stacks Port.retained))
  have hretained : a₁.stacks Port.retained = a.stacks Port.retained :=
    hf₁ Port.retained (by decide) (by decide)
  have hfinite : a₁.stacks Port.finiteBudget = [] := by
    rw [hf₁ Port.finiteBudget (by decide) (by decide)]
    exact ha.finiteBudget
  obtain ⟨n₂, b, h₂, hn₂, hc₂, ht₂, hf₂, hframe₂, hregs₂⟩ :=
    one_eval CoverFiniteBudgetProgram.program rfl rfl Port.finiteBudget (by decide) (by decide)
      a₁ hc₁ ht₁ hfinite (5 * (a₁.stacks Port.retained).length + 5)
      (CoverFiniteBudgetProgram.word (a₁.stacks Port.retained).length)
      (CoverFiniteBudgetProgram.source_trace (a₁.stacks Port.retained))
  refine ⟨n₁ + n₂, b, h₁.seq h₂, ?_, ?_⟩
  · rw [hretained] at hn₂
    unfold sourceBound
    omega
  · refine ⟨hc₂, ht₂, ?_, ?_, ?_, ?_⟩
    · rw [hframe₂ Port.sentinel (by decide) (by decide)]
      exact hs₁
    · simpa only [hretained] using hf₂
    · intro j hj hs hf
      exact (hframe₂ j hj hf).trans (hf₁ j hj hs)
    · intro j hj hv hp
      exact (hregs₂ j hj hv hp).trans (hr₁ j hj hv hp)

theorem retained_preserved (a b : Data) (h : Result a b) :
    b.stacks Port.retained = a.stacks Port.retained :=
  h.stacks Port.retained (by decide) (by decide) (by decide)

theorem program_runs (a : Data) (ha : Ready a) :
    ∃ b, Result a b ∧ RunsIn program (sourceBound (a.stacks Port.retained).length + 1)
      (a.withPC (some program.entry)) (b.withPC none) := by
  obtain ⟨n, b, he, hn, hb⟩ := command_eval a ha
  exact ⟨b, hb, n + 1, Nat.add_le_add_right hn 1,
    compiled_halt_trace he Port.retained Port.sentinel⟩

theorem primitive_runs (a : Data) (ha : Ready a) :
    ∃ b, Result a b ∧
      Computation.RunsIn (BitProgram.primitive program).step
        (BitProgram.primitiveOverhead program * (sourceBound (a.stacks Port.retained).length + 1))
        (BitProgram.primitiveCfg program (a.withPC (some program.entry)))
        (BitProgram.primitiveCfg program (b.withPC none)) := by
  obtain ⟨b, hb, hrun⟩ := program_runs a ha
  exact ⟨b, hb, primitive_execution program hrun⟩

end Sudoku.OuterCanonicalBounds
