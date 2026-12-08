import Sudoku.GreedyRoundProgram
import Sudoku.GreedyRoundRepresentations

/-!
The active-mask phase of the fixed global greedy controller. Three measured
copies prepare the source masks. The actual active-driver execution is lifted
onto the global ports and followed by the actual workspace erasure program.
The initial live-bit term includes every master word, including runtime fuel.
-/

namespace Sudoku.GreedyRoundActivePhase

open OAI.Algorithms.SubexponentialSAT
open BitProgram StructuredCalls SubexpScanPrimitives
open GreedyRoundProgram
open scoped BigOperators

attribute [local simp] Port.family Port.accepted Port.rejected Port.ground Port.target
  Port.threshold Port.fuel Port.active Port.vertices Port.count Port.pool Port.scores
  Port.query Port.copyScratch

def prepared (a : GreedyRoundProgram.Data) : GreedyRoundProgram.Data :=
  afterCopy (afterCopy (afterCopy a Port.accepted 10 0 1) Port.rejected 11 0 1)
    Port.ground 12 0 1

def source (a : GreedyRoundProgram.Data) : GreedyActiveMaskDriver.Data :=
  ⟨fun i => a.regs (registers (by decide) i), fun i => a.stacks (activeStacks i)⟩

theorem copy_bits (a : GreedyRoundProgram.Data) (src dst : Fin 64) :
    stackBits (afterCopy a src dst 0 1).stacks =
      stackBits a.stacks + (a.stacks src).length := by
  have h := stackBits_update a.stacks dst (a.stacks src ++ a.stacks dst)
  simp only [List.length_append] at h
  change stackBits (Function.update a.stacks dst (a.stacks src ++ a.stacks dst)) = _
  omega

theorem source_bits_le (a : GreedyRoundProgram.Data) :
    stackBits (source a).stacks ≤ 16 * stackBits a.stacks := by
  calc
    stackBits (source a).stacks ≤ ∑ _i : Fin 16, stackBits a.stacks := by
      apply Finset.sum_le_sum
      intro i _
      exact GreedyRoundFrame.stack_length_le a.stacks (activeStacks i)
    _ = 16 * stackBits a.stacks := by simp

theorem high_not_work (j : Fin 64) (hj : 16 ≤ j.val) : j ∉ workStacks := by
  intro hm
  obtain ⟨i, _, he⟩ := List.mem_map.mp hm
  have hv := congrArg (fun i : Fin 64 => i.val) he
  have hi := i.isLt
  change i.val = j.val at hv
  omega

theorem high_not_workRegisters (j : Fin 20) (hj : 10 ≤ j.val) :
    j ∉ workRegisters := by
  intro hm
  obtain ⟨i, _, he⟩ := List.mem_map.mp hm
  have hv := congrArg (fun i : Fin 20 => i.val) he
  have hi := i.isLt
  change i.val = j.val at hv
  omega

theorem prepared_high (a : GreedyRoundProgram.Data) (j : Fin 64)
    (hj : 16 ≤ j.val) : (prepared a).stacks j = a.stacks j := by
  have h10 : j ≠ 10 := by intro h; subst j; simp at hj
  have h11 : j ≠ 11 := by intro h; subst j; simp at hj
  have h12 : j ≠ 12 := by intro h; subst j; simp at hj
  simp [prepared, afterCopy, StackRoutines.copyStacks, h10, h11, h12]

theorem source_embed (a : GreedyRoundProgram.Data) :
    embedState (registers (by decide)) activeStacks a (source a) = a := by
  apply embedState_eq (registers (by decide)) activeStacks
    (registers_injective (by decide)) activeStacks_injective
  · intro i; rfl
  · intro i; rfl
  · intro i hi; rfl
  · intro i hi; rfl

def budget (m rowCount liveBits : ℕ) : ℕ :=
  21 * m + 15 + GreedyRoundFrame.invokeBudget
    (300 * (m + 1) ^ 3 * (rowCount + 1) + 1) (17 * (liveBits + 3 * m)) 16 10

/-- Actual first-phase execution on the fixed global register/stack layout.
All live masters and controller bits survive, all work ports are erased,
and port 55 contains exactly the finite greedy active set. -/
theorem buildActive_eval {m : ℕ} (ground target : Finset (Fin m))
    (rows : List (Finset (Fin m))) (ell d : ℕ)
    (st : GreedyContainers.State (Fin m)) (a : GreedyRoundProgram.Data)
    (ha : Represents ground target rows ell d st a) :
    ∃ t b, t ≤ budget m rows.length (stackBits a.stacks) ∧
      Eval buildActive t a b ∧
      b.stacks Port.active = GreedyActiveProgram.mask
        (GreedyContainers.active ground rows.toFinset st) ∧
      (∀ j : Fin 64, 16 ≤ j.val → j ≠ Port.active → b.stacks j = a.stacks j) ∧
      (∀ j ∈ workStacks, b.stacks j = []) ∧
      (∀ j ∈ workRegisters, b.regs j = false) ∧
      (∀ j : Fin 20, 10 ≤ j.val → b.regs j = a.regs j) := by
  rcases ha with ⟨hfamily, haccepted, hrejected, hground, htarget, hthreshold,
    hempty, hcopy, hregisters⟩
  let a₁ := afterCopy a Port.accepted 10 0 1
  let a₂ := afterCopy a₁ Port.rejected 11 0 1
  let a₃ := prepared a
  have h₁ : Eval (copy Port.accepted 10) (7 * m + 5) a a₁ := by
    simpa [a₁, haccepted] using GreedyRoundProgram.copy_eval Port.accepted 10 a
      (by decide) (by decide) (by decide) hcopy
  have h₂ : Eval (copy Port.rejected 11) (7 * m + 5) a₁ a₂ := by
    simpa [a₂, a₁, afterCopy, StackRoutines.copyStacks, hrejected] using
      GreedyRoundProgram.copy_eval Port.rejected 11 a₁
        (by decide) (by decide) (by decide)
        (by simpa [a₁, afterCopy, StackRoutines.copyStacks] using hcopy)
  have h₃ : Eval (copy Port.ground 12) (7 * m + 5) a₂ a₃ := by
    simpa [a₃, prepared, a₂, a₁, afterCopy, StackRoutines.copyStacks, hground] using
      GreedyRoundProgram.copy_eval Port.ground 12 a₂
        (by decide) (by decide) (by decide)
        (by simpa [a₂, a₁, afterCopy, StackRoutines.copyStacks] using hcopy)
  have hzero (j : Fin 64) (hj : j ∈ workStacks ++ roundBuffers) : a.stacks j = [] :=
    hempty j hj
  have hdready : GreedyActiveMaskDriver.Ready (source a₃) := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [source, activeStacks, a₃, prepared, afterCopy, StackRoutines.copyStacks,
        hzero Port.active (by decide), hzero 1 (by decide), hzero 2 (by decide),
        hzero 3 (by decide), hzero 4 (by decide), hzero 8 (by decide)]
  have hdfamily : (source a₃).stacks 9 =
      Encoding.encodeList id (rows.map GreedyActiveMaskProgram.record) := by
    change (source a₃).stacks 9 =
      Encoding.encodeList id (rows.map GreedyColumnSemantics.incidenceRow)
    simpa [source, activeStacks, a₃, prepared, afterCopy, StackRoutines.copyStacks,
      familyWire] using hfamily
  have hdaccepted : (source a₃).stacks 14 = GreedyActiveProgram.mask st.accepted := by
    simpa [source, activeStacks, a₃, prepared, afterCopy, StackRoutines.copyStacks]
      using haccepted
  have hdA : (source a₃).stacks 10 = GreedyActiveProgram.mask st.accepted := by
    simp [source, activeStacks, a₃, prepared, afterCopy, StackRoutines.copyStacks,
      haccepted, hzero 10 (by decide)]
  have hdR : (source a₃).stacks 11 = GreedyActiveProgram.mask st.rejected := by
    simp [source, activeStacks, a₃, prepared, afterCopy, StackRoutines.copyStacks,
      hrejected, hzero 11 (by decide)]
  have hdG : (source a₃).stacks 12 = GreedyActiveProgram.mask ground := by
    simp [source, activeStacks, a₃, prepared, afterCopy, StackRoutines.copyStacks,
      hground, hzero 12 (by decide)]
  have hdindex : (source a₃).stacks 13 = [] := by
    simp [source, activeStacks, a₃, prepared, afterCopy, StackRoutines.copyStacks,
      hzero 13 (by decide)]
  have hdout : (source a₃).stacks 15 = [] := by
    simp [source, activeStacks, a₃, prepared, afterCopy, StackRoutines.copyStacks,
      hzero 15 (by decide)]
  obtain ⟨u, e, hu, he, hout, hfamily', haccepted', hclean, hfree⟩ :=
    GreedyActiveMaskDriver.command_eval ground st.accepted st.rejected rows (source a₃)
      hdready hdfamily hdaccepted hdA hdR hdG hdindex hdout
  have htrace := compiled_halt_trace he (12 : Fin 16) 0
  obtain ⟨v, hv, hvexec⟩ := GreedyRoundFrame.invoke_eval_bounded
    GreedyActiveMaskDriver.program (registers (by decide)) activeStacks 0 1
    workStacks workRegisters a₃ (registers_injective (by decide)) activeStacks_injective htrace
  let b := GreedyRoundFrame.result (registers (by decide)) activeStacks 0 1
    workStacks workRegisters a₃ e
  rw [source_embed] at hvexec
  change Eval (.seq activeCall clearWork) v a₃ b at hvexec
  have hall := h₁.seq (h₂.seq (h₃.seq hvexec))
  have hpreparedBits : stackBits a₃.stacks = stackBits a.stacks + 3 * m := by
    simp only [a₃, prepared, copy_bits]
    simp [afterCopy, StackRoutines.copyStacks, haccepted, hrejected, hground] <;> omega
  have hsourceBits := source_bits_le a₃
  have hlive : stackBits a₃.stacks + stackBits (source a₃).stacks ≤
      17 * (stackBits a.stacks + 3 * m) := by omega
  have hbudget : v ≤ GreedyRoundFrame.invokeBudget
      (300 * (m + 1) ^ 3 * (rows.length + 1) + 1)
      (17 * (stackBits a.stacks + 3 * m)) 16 10 := by
    apply hv.trans
    change GreedyRoundFrame.invokeBudget (u + 1)
      (stackBits a₃.stacks + stackBits (source a₃).stacks) 16 10 ≤ _
    unfold GreedyRoundFrame.invokeBudget
    omega
  refine ⟨(7 * m + 5) + ((7 * m + 5) + ((7 * m + 5) + v)), b,
    ?_, hall, ?_, ?_, ?_, ?_, ?_⟩
  · unfold budget
    omega
  · have h := GreedyRoundFrame.result_output (registers (by decide)) activeStacks 0 1
      workStacks workRegisters a₃ e activeStacks_injective (0 : Fin 16) (by decide)
    simpa [b, activeStacks] using h.trans hout
  · intro j hj hja
    by_cases hjf : j = Port.family
    · subst j
      have h := GreedyRoundFrame.result_output (registers (by decide)) activeStacks 0 1
        workStacks workRegisters a₃ e activeStacks_injective (9 : Fin 16) (by decide)
      have hlast := prepared_high a Port.family (by decide)
      exact h.trans (hfamily'.trans hlast)
    · by_cases hjA : j = Port.accepted
      · subst j
        have h := GreedyRoundFrame.result_output (registers (by decide)) activeStacks 0 1
          workStacks workRegisters a₃ e activeStacks_injective (14 : Fin 16) (by decide)
        have hlast := prepared_high a Port.accepted (by decide)
        exact h.trans (haccepted'.trans hlast)
      · have hnot : ¬ ∃ i, activeStacks i = j := by
          rintro ⟨i, hi⟩
          have hport : activeStacks i = Port.active ∨ activeStacks i = Port.family ∨
              activeStacks i = Port.accepted ∨ (activeStacks i).val < 16 := by
            fin_cases i <;> decide
          rcases hport with h | h | h | h
          · exact hja (hi.symm.trans h)
          · exact hjf (hi.symm.trans h)
          · exact hjA (hi.symm.trans h)
          · rw [hi] at h
            omega
        have hkeep := high_not_work j (by omega)
        exact (GreedyRoundFrame.result_frame (registers (by decide)) activeStacks 0 1
          workStacks workRegisters a₃ e j hnot hkeep).trans (prepared_high a j (by omega))
  · intro j hj
    exact GreedyRoundFrame.result_cleared (registers (by decide)) activeStacks 0 1
      workStacks workRegisters a₃ e j hj
  · intro j hj
    exact CallWorkspace.reset_register 0 1 workStacks workRegisters
      (embedState (registers (by decide)) activeStacks a₃ e) j hj
  · intro j hj
    have h0 : j ≠ 0 := by intro h; subst j; simp at hj
    have h1 : j ≠ 1 := by intro h; subst j; simp at hj
    have hnot : ¬ ∃ i : Fin 10, registers (by decide) i = j := by
      rintro ⟨i, hi⟩
      have hv := congrArg (fun i : Fin 20 => i.val) hi
      have hi' := i.isLt
      change i.val = j.val at hv
      omega
    change (CallWorkspace.resetState 0 1 workStacks workRegisters
      (embedState (registers (by decide)) activeStacks a₃ e)).regs j = _
    simp only [CallWorkspace.resetState, RegisterResetProgram.cleared,
      high_not_workRegisters j hj, ↓reduceIte]
    rw [CallWorkspace.clearedMany_register 0 1 workStacks _ j h0 h1,
      embedState_register_frame (registers (by decide)) activeStacks a₃ e j hnot]
    simp [a₃, prepared, afterCopy, readRegs, h0, h1]

end Sudoku.GreedyRoundActivePhase
