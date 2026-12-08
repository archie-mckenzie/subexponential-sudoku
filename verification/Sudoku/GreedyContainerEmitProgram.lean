import Sudoku.GreedyRoundActivePhase
import Sudoku.GreedyRoundInvariant
import Sudoku.PreprocessingBits
import OAI.Algorithms.SubexponentialSAT.SubexpNormalizeProgram

/-!
The final phase of one fingerprint execution.  The active set is recomputed
by the actual mask program, union is evaluated bit by bit, the resulting mask
is framed by the actual serializer, and every disposable word is erased.
-/

namespace Sudoku.GreedyContainerEmitProgram

open OAI.Algorithms.SubexponentialSAT
open BitProgram StructuredCalls SubexpScanPrimitives
open GreedyRoundProgram

abbrev output : Fin 64 := 47
abbrev source : Fin 64 := 61

def unionStacks : Fin 3 → Fin 64 := ![0, Port.active, 1]
def emitStacks : Fin 4 → Fin 64 := ![source, 2, output, 0]

theorem unionStacks_injective : Function.Injective unionStacks := by decide
theorem emitStacks_injective : Function.Injective emitStacks := by decide

abbrev unionCall : Code := .call (ProgramLinking.liftProgram
  (PreprocessingBits.wordProgram .union) (registers (by decide)) unionStacks)

abbrev emitCall : Code := .call (ProgramLinking.liftProgram
  SubexpNormalizeProgram.emitRecordProgram (registers (by decide)) emitStacks)

abbrev emitContainer : Code := .seq buildActive
  (.seq (copy Port.accepted 0) (.seq unionCall emitCall))

def completedScratch : List (Fin 64) :=
  (workStacks ++ roundBuffers ++ [Port.accepted, Port.rejected, Port.fuel]) ++ [Port.target]

abbrev finishFingerprint : Code :=
  CallWorkspace.reset 0 1 completedScratch workRegisters

abbrev command : Code := .seq emitContainer finishFingerprint

theorem register_frame {n : ℕ} (hn : n ≤ 20) (hn10 : n ≤ 10)
    (j : Fin 20) (hj : 10 ≤ j.val) : ¬ ∃ i : Fin n, registers hn i = j := by
  rintro ⟨i, hi⟩
  have hv := congrArg Fin.val hi
  have hi' := i.isLt
  change i.val = j.val at hv
  omega

/-- The Boolean union call executes on the three actual mapped stacks.
No bitwise set operation is inserted into the source instruction language. -/
theorem union_eval (a : Data) (xs ys : List Bool)
    (hx : a.stacks 0 = xs) (hy : a.stacks Port.active = ys)
    (hz : a.stacks 1 = []) (hwidth : xs.length = ys.length) :
    ∃ t b, t ≤ 12 * (xs.length + 1) ∧ Eval unionCall t a b ∧
      b.stacks 0 = List.zipWith (PreprocessingBits.gate .union) xs ys ∧
      b.stacks Port.active = [] ∧ b.stacks 1 = [] ∧
      (∀ j, j ≠ 0 → j ≠ Port.active → j ≠ 1 → b.stacks j = a.stacks j) ∧
      (∀ j : Fin 20, 10 ≤ j.val → b.regs j = a.regs j) := by
  let reg : Fin 5 → Fin 20 := registers (by decide)
  let small : State 5 3 :=
    ⟨fun i => a.regs (reg i), PreprocessingBits.stackState xs ys []⟩
  obtain ⟨rf, t, ht, hrun⟩ := PreprocessingBits.word_run .union small.regs xs ys hwidth
  let result : State 5 3 :=
    ⟨rf, PreprocessingBits.stackState (List.zipWith (PreprocessingBits.gate .union) xs ys) [] []⟩
  have htrace : Trace (PreprocessingBits.wordProgram .union) t
      (small.withPC (some (PreprocessingBits.wordProgram .union).entry))
      (result.withPC none) := hrun
  have he := eval_call_lifted (PreprocessingBits.wordProgram .union) reg unionStacks a
    (registers_injective (by decide)) unionStacks_injective htrace
  have hstart : embedState reg unionStacks a small = a := by
    apply embedState_eq reg unionStacks (registers_injective (by decide)) unionStacks_injective
    · intro i; rfl
    · intro i
      fin_cases i
      · exact hx
      · exact hy
      · exact hz
    · intros; rfl
    · intros; rfl
  rw [hstart] at he
  refine ⟨t, embedState reg unionStacks a result, ht, he, ?_, ?_, ?_, ?_, ?_⟩
  · exact embedState_stack reg unionStacks a result unionStacks_injective 0
  · exact embedState_stack reg unionStacks a result unionStacks_injective 1
  · exact embedState_stack reg unionStacks a result unionStacks_injective 2
  · intro j hj0 hja hj1
    apply embedState_stack_frame
    rintro ⟨i, hi⟩
    fin_cases i <;> simp_all [unionStacks]
  · intro j hj
    exact embedState_register_frame reg unionStacks a result j
      (register_frame (by decide) (by decide) j hj)

/-- The existing frame writer consumes the forward payload and writes the
reversed-mask record used throughout the canonical-family wire format. -/
theorem emit_eval (a : Data) (word : List Bool) (hw : a.stacks 0 = word) :
    ∃ b, Eval emitCall (5 * word.length + 7) a b ∧
      b.stacks output = true :: (Encoding.frame word.reverse ++ a.stacks output) ∧
      b.stacks 0 = [] ∧
      (∀ j, j ≠ 0 → j ≠ output → b.stacks j = a.stacks j) ∧
      (∀ j : Fin 20, 10 ≤ j.val → b.regs j = a.regs j) := by
  let reg : Fin 3 → Fin 20 := registers (by decide)
  let small := SubexpNormalizeProgram.filterState (a.regs 0) (a.regs 1) (a.regs 2)
    (a.stacks source) (a.stacks 2) (a.stacks output) word
  let result := SubexpNormalizeProgram.filterState true false (a.regs 2)
    (a.stacks source) (a.stacks 2)
    (true :: (Encoding.frame word.reverse ++ a.stacks output)) []
  have ht : Trace SubexpNormalizeProgram.emitRecordProgram (5 * word.length + 7)
      (small.withPC (some SubexpNormalizeProgram.emitRecordProgram.entry))
      (result.withPC none) := by
    simpa only [small, result, List.reverse_reverse, List.length_reverse] using
      SubexpNormalizeProgram.emitRecord_trace word.reverse (a.stacks source) (a.stacks 2)
        (a.stacks output) (a.regs 0) (a.regs 1) (a.regs 2)
  have he := eval_call_lifted SubexpNormalizeProgram.emitRecordProgram reg emitStacks a
    (registers_injective (by decide)) emitStacks_injective ht
  have hstart : embedState reg emitStacks a small = a := by
    apply embedState_eq reg emitStacks (registers_injective (by decide)) emitStacks_injective
    · intro i
      fin_cases i <;> rfl
    · intro i
      fin_cases i
      · rfl
      · rfl
      · rfl
      · exact hw
    · intros; rfl
    · intros; rfl
  rw [hstart] at he
  refine ⟨embedState reg emitStacks a result, he, ?_, ?_, ?_, ?_⟩
  · exact embedState_stack reg emitStacks a result emitStacks_injective 2
  · exact embedState_stack reg emitStacks a result emitStacks_injective 3
  · intro j hj0 hjo
    by_cases hjs : j = source
    · subst j
      exact embedState_stack reg emitStacks a result emitStacks_injective 0
    by_cases hj2 : j = 2
    · subst j
      exact embedState_stack reg emitStacks a result emitStacks_injective 1
    · apply embedState_stack_frame
      rintro ⟨i, hi⟩
      fin_cases i <;> simp_all [emitStacks]
  · intro j hj
    exact embedState_register_frame reg emitStacks a result j
      (register_frame (by decide) (by decide) j hj)

def prefixBudget (m rowCount liveBits : ℕ) : ℕ :=
  GreedyRoundActivePhase.budget m rowCount liveBits + 24 * m + 24

def budget (m rowCount liveBits : ℕ) : ℕ :=
  prefixBudget m rowCount liveBits +
    52 * (liveBits + prefixBudget m rowCount liveBits) + 88

theorem active_budget_mono {m r a b : ℕ} (h : a ≤ b) :
    GreedyRoundActivePhase.budget m r a ≤ GreedyRoundActivePhase.budget m r b := by
  unfold GreedyRoundActivePhase.budget GreedyRoundFrame.invokeBudget
  omega

/-- Concrete active construction, preserving copy, Boolean union and framed
serialization, including the exact contents of every preserved master. -/
theorem emitContainer_eval {m : ℕ} (ground target : Finset (Fin m))
    (rows : List (Finset (Fin m))) (ell d : ℕ)
    (st : GreedyContainers.State (Fin m)) (B : ℕ) (a : Data)
    (ha : Represents ground target rows ell d st a) (hB : stackBits a.stacks ≤ B) :
    ∃ t b, t ≤ prefixBudget m rows.length B ∧ Eval emitContainer t a b ∧
      b.stacks output = true :: (Encoding.frame
        (GreedyActiveProgram.mask (st.accepted ∪ GreedyContainers.active ground rows.toFinset st)).reverse
          ++ a.stacks output) ∧
      (∀ j : Fin 64, 16 ≤ j.val → j ≠ Port.active → j ≠ output →
        b.stacks j = a.stacks j) ∧
      (∀ j : Fin 20, 10 ≤ j.val → b.regs j = a.regs j) := by
  obtain ⟨p, a₁, hp, he, hactive, hframe, hwork, hregs, hcontrol⟩ :=
    GreedyRoundActivePhase.buildActive_eval ground target rows ell d st a ha
  have hp' := hp.trans (active_budget_mono hB)
  have hA : a₁.stacks Port.accepted = GreedyActiveProgram.mask st.accepted :=
    (hframe Port.accepted (by decide) (by decide)).trans ha.2.1
  have htmp : a₁.stacks Port.copyScratch = [] :=
    (hframe Port.copyScratch (by decide) (by decide)).trans ha.2.2.2.2.2.2.2.1
  let a₂ := afterCopy a₁ Port.accepted 0 0 1
  have hcopy : Eval (copy Port.accepted 0) (7 * m + 5) a₁ a₂ := by
    simpa [hA, a₂] using copy_eval Port.accepted 0 a₁
      (by decide) (by decide) (by decide) htmp
  have hleft : a₂.stacks 0 = GreedyActiveProgram.mask st.accepted := by
    simp [a₂, afterCopy, StackRoutines.copyStacks, hA, hwork 0 (by decide)]
  have hright : a₂.stacks Port.active =
      GreedyActiveProgram.mask (GreedyContainers.active ground rows.toFinset st) := by
    simpa only [a₂, afterCopy, StackRoutines.copyStacks,
      Function.update_of_ne (by decide : Port.active ≠ (0 : Fin 64))] using hactive
  have hscratch : a₂.stacks 1 = [] := by
    simpa [a₂, afterCopy, StackRoutines.copyStacks] using hwork 1 (by decide)
  obtain ⟨q, a₃, hq, hu, hunion, huactive, huwork, huframe, hucontrol⟩ :=
    union_eval a₂ _ _ hleft hright hscratch (by simp)
  have hword : a₃.stacks 0 = GreedyActiveProgram.mask
      (st.accepted ∪ GreedyContainers.active ground rows.toFinset st) := by
    rw [hunion]
    exact PreprocessingBits.mask_union id _ _
  obtain ⟨b, hw, hout, hzero, hwframe, hwcontrol⟩ := emit_eval a₃ _ hword
  have hq' : q ≤ 12 * (m + 1) := by simpa using hq
  refine ⟨p + ((7 * m + 5) + (q + (5 * m + 7))), b, ?_, ?_, ?_, ?_, ?_⟩
  · unfold prefixBudget
    omega
  · simpa only [GreedyActiveProgram.mask_length] using he.seq (hcopy.seq (hu.seq hw))
  · have huout := huframe output (by decide) (by decide) (by decide)
    have haout := hframe output (by decide) (by decide)
    simpa only [huout, a₂, afterCopy, StackRoutines.copyStacks,
      Function.update_of_ne (by decide : output ≠ (0 : Fin 64)), haout] using hout
  · intro j hj hja hjo
    have hj0 : j ≠ 0 := by intro hh; subst j; simp at hj
    have hj1 : j ≠ 1 := by intro hh; subst j; simp at hj
    rw [hwframe j hj0 hjo, huframe j hj0 hja hj1]
    simpa [a₂, afterCopy, StackRoutines.copyStacks, hj0] using hframe j hj hja
  · intro j hj
    have hj0 : j ≠ 0 := by intro hh; subst j; simp at hj
    have hj1 : j ≠ 1 := by intro hh; subst j; simp at hj
    rw [hwcontrol j hj, hucontrol j hj]
    simpa [a₂, afterCopy, readRegs, hj0, hj1] using hcontrol j hj

theorem not_completed_high (j : Fin 64) (hj : j ∉ completedScratch) : 16 ≤ j.val := by
  have hlow : ∀ j : Fin 64, j.val < 16 → j ∈ workStacks := by decide
  by_contra h
  have hm := hlow j (by omega)
  exact hj (by simp [completedScratch, hm])

theorem cleanup_time_le (a : Data) :
    CallWorkspace.clearTime 0 1 completedScratch a + workRegisters.length ≤
      52 * stackBits a.stacks + 88 := by
  have hc := CallWorkspace.reset_time_le (0 : Fin 20) 1 completedScratch workRegisters a
  have hs := GreedyRoundFrame.list_lengths_le completedScratch a.stacks (stackBits a.stacks)
    (fun j => GreedyRoundFrame.stack_length_le a.stacks j)
  have hsc : completedScratch.length = 26 := by decide
  have hrc : workRegisters.length = 10 := by decide
  rw [hsc] at hs
  rw [hsc, hrc] at hc
  omega

/-- Complete finalization of one fingerprint.  The erased target, masks,
fuel and work ports are charged by the actual cleanup execution.  Remaining
master words and the outer parser registers are preserved. -/
theorem command_eval {m : ℕ} (ground target : Finset (Fin m))
    (rows : List (Finset (Fin m))) (ell d : ℕ)
    (st : GreedyContainers.State (Fin m)) (B : ℕ) (a : Data)
    (ha : Represents ground target rows ell d st a) (hB : stackBits a.stacks ≤ B) :
    ∃ t b, t ≤ budget m rows.length B ∧ Eval command t a b ∧
      b.stacks output = true :: (Encoding.frame
        (GreedyActiveProgram.mask (st.accepted ∪ GreedyContainers.active ground rows.toFinset st)).reverse
          ++ a.stacks output) ∧
      (∀ j ∈ completedScratch, b.stacks j = []) ∧
      (∀ j, j ∉ completedScratch → j ≠ output → b.stacks j = a.stacks j) ∧
      (∀ j ∈ workRegisters, b.regs j = false) ∧
      (∀ j : Fin 20, 10 ≤ j.val → b.regs j = a.regs j) := by
  obtain ⟨p, a₁, hp, he, hout, hframe, hcontrol⟩ :=
    emitContainer_eval ground target rows ell d st B a ha hB
  let b := CallWorkspace.resetState 0 1 completedScratch workRegisters a₁
  have hreset := CallWorkspace.reset_eval 0 1 completedScratch workRegisters a₁
  have hbits := GreedyRoundInvariant.eval_bits_le he
  have hcleanup := cleanup_time_le a₁
  refine ⟨_, b, ?_, he.seq hreset, ?_, ?_, ?_, ?_, ?_⟩
  · unfold budget
    omega
  · simpa only [b, CallWorkspace.reset_stack, if_neg (by decide : output ∉ completedScratch)]
      using hout
  · intro j hj
    change (CallWorkspace.resetState 0 1 completedScratch workRegisters a₁).stacks j = []
    rw [CallWorkspace.reset_stack, if_pos hj]
  · intro j hj hjo
    change (CallWorkspace.resetState 0 1 completedScratch workRegisters a₁).stacks j = a.stacks j
    rw [CallWorkspace.reset_stack, if_neg hj]
    apply hframe j (not_completed_high j hj) _ hjo
    intro hh
    subst j
    exact hj (by decide)
  · intro j hj
    exact CallWorkspace.reset_register 0 1 completedScratch workRegisters a₁ j hj
  · intro j hj
    have hj0 : j ≠ 0 := by intro hh; subst j; simp at hj
    have hj1 : j ≠ 1 := by intro hh; subst j; simp at hj
    change (CallWorkspace.resetState 0 1 completedScratch workRegisters a₁).regs j = _
    simp only [CallWorkspace.resetState, RegisterResetProgram.cleared,
      GreedyRoundActivePhase.high_not_workRegisters j hj, ↓reduceIte]
    rw [CallWorkspace.clearedMany_register 0 1 completedScratch a₁ j hj0 hj1]
    exact hcontrol j hj

def program := compiled command Port.ground output

/-- Finalization adds only the emitted record to persistent storage.  Its
temporary execution budget is not charged again as persistent live data. -/
theorem final_bits_le {m : ℕ} (a b : Data) (row : Finset (Fin m))
    (hout : b.stacks output = true ::
      (Encoding.frame (GreedyActiveProgram.mask row).reverse ++ a.stacks output))
    (hzero : ∀ j ∈ completedScratch, b.stacks j = [])
    (hframe : ∀ j, j ∉ completedScratch → j ≠ output → b.stacks j = a.stacks j) :
    stackBits b.stacks ≤ stackBits a.stacks + (2 * m + 2) := by
  have hpoint : stackBits b.stacks ≤
      stackBits (Function.update a.stacks output (b.stacks output)) := by
    apply Finset.sum_le_sum
    intro j _
    by_cases hjo : j = output
    · subst j
      simp
    by_cases hj : j ∈ completedScratch
    · simp [hzero j hj]
    · simp [hframe j hj hjo, hjo]
  have hu := stackBits_update a.stacks output (b.stacks output)
  have hlen : (b.stacks output).length = (a.stacks output).length + (2 * m + 2) := by
    simp only [hout, List.length_cons, List.length_append, Encoding.length_frame,
      List.length_reverse, GreedyActiveProgram.mask_length]
    omega
  omega

theorem primitive_execution {m : ℕ} (ground target : Finset (Fin m))
    (rows : List (Finset (Fin m))) (ell d : ℕ)
    (st : GreedyContainers.State (Fin m)) (B : ℕ) (a : Data)
    (ha : Represents ground target rows ell d st a) (hB : stackBits a.stacks ≤ B) :
    ∃ b : Data, b.stacks output = true :: (Encoding.frame
        (GreedyActiveProgram.mask (st.accepted ∪ GreedyContainers.active ground rows.toFinset st)).reverse
          ++ a.stacks output) ∧
      Computation.RunsIn (primitive program).step
        (primitiveOverhead program * (budget m rows.length B + 1))
        (primitiveCfg program (a.withPC (some program.entry)))
        (primitiveCfg program (b.withPC none)) := by
  obtain ⟨t, b, ht, he, hout, _⟩ := command_eval ground target rows ell d st B a ha hB
  exact ⟨b, hout, BitProgram.primitive_execution program
    ⟨t + 1, Nat.add_le_add_right ht 1, compiled_halt_trace he Port.ground output⟩⟩

end Sudoku.GreedyContainerEmitProgram
