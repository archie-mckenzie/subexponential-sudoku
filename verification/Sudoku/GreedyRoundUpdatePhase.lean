import Sudoku.GreedyRoundProgram

/-!
The final phase of an actual greedy round: the selected runtime vertex word
drives the in-place accepted/rejected mask update, followed by physical
erasure of every round buffer and work stack. The bound includes all erased
bits and all reset registers. No execution premise is supplied by the caller.
-/

namespace Sudoku.GreedyRoundUpdatePhase

open OAI.Algorithms.SubexponentialSAT
open BitProgram StructuredCalls
open GreedyRoundProgram
open scoped BigOperators

def source (a : GreedyRoundProgram.Data) : State 5 8 :=
  GreedyRoundFrame.project (registers (by decide)) updateStacks a

def localState {m : ℕ} (regs : Fin 5 → Bool) (q : List Bool)
    (st : GreedyContainers.State (Fin m)) (target : Finset (Fin m)) : State 5 8 :=
  ⟨regs, ![q, GreedyQueryUpdateSemantics.mask st.accepted,
    GreedyQueryUpdateSemantics.mask st.rejected, GreedyQueryUpdateSemantics.mask target,
    [], [], [], []]⟩

def budget (m liveBits : ℕ) : ℕ :=
  GreedyRoundFrame.invokeBudget (21 * m) (9 * liveBits) 22 10

theorem budget_eq (m liveBits : ℕ) :
    budget m liveBits = 945 * m + 396 * liveBits + 76 := by
  unfold budget GreedyRoundFrame.invokeBudget
  omega

theorem source_embed (a : GreedyRoundProgram.Data) :
    embedState (registers (by decide)) updateStacks a (source a) = a :=
  GreedyRoundFrame.embed_project _ _ (registers_injective _) updateStacks_injective a

theorem source_bits_le (a : GreedyRoundProgram.Data) :
    stackBits (source a).stacks ≤ 8 * stackBits a.stacks := by
  calc
    stackBits (source a).stacks ≤ ∑ _i : Fin 8, stackBits a.stacks := by
      apply Finset.sum_le_sum
      intro i _
      exact GreedyRoundFrame.stack_length_le a.stacks (updateStacks i)
    _ = 8 * stackBits a.stacks := by simp

theorem source_eq {m : ℕ} (st : GreedyContainers.State (Fin m))
    (target : Finset (Fin m)) (a : GreedyRoundProgram.Data)
    (hA : a.stacks Port.accepted = GreedyQueryUpdateSemantics.mask st.accepted)
    (hR : a.stacks Port.rejected = GreedyQueryUpdateSemantics.mask st.rejected)
    (hT : a.stacks Port.target = GreedyQueryUpdateSemantics.mask target)
    (hempty : ∀ j ∈ ([4, 5, 6, 7] : List (Fin 64)), a.stacks j = []) :
    source a = localState (source a).regs (a.stacks Port.query) st target := by
  apply SubexpScanPrimitives.state_ext
  · rfl
  · funext i
    fin_cases i <;>
      simp [source, GreedyRoundFrame.project, updateStacks, localState, hA, hR, hT,
        hempty 4 (by simp), hempty 5 (by simp), hempty 6 (by simp), hempty 7 (by simp)]

theorem register_not_reset (j : Fin 20) (hj : 10 ≤ j.val) : j ∉ workRegisters := by
  intro hm
  obtain ⟨i, _, hi⟩ := List.mem_map.mp hm
  have heq := congrArg Fin.val hi
  have hib := i.isLt
  change i.val = j.val at heq
  omega

/-- Actual execution from an arbitrary global state satisfying the concrete
input representation. It updates the two persistent masks, physically clears
all round workspace, and preserves every other persistent port and register. -/
theorem updatePhase_eval {m : ℕ} (st : GreedyContainers.State (Fin m))
    (target : Finset (Fin m)) (v : Fin m) (a : GreedyRoundProgram.Data)
    (hq : (a.stacks Port.query).length = v.val)
    (hA : a.stacks Port.accepted = GreedyQueryUpdateSemantics.mask st.accepted)
    (hR : a.stacks Port.rejected = GreedyQueryUpdateSemantics.mask st.rejected)
    (hT : a.stacks Port.target = GreedyQueryUpdateSemantics.mask target)
    (hempty : ∀ j ∈ ([4, 5, 6, 7] : List (Fin 64)), a.stacks j = []) :
    let next := if v ∈ target then GreedyContainers.accept st v else GreedyContainers.reject st v
    ∃ t b, t ≤ budget m (stackBits a.stacks) ∧
      Eval (.seq updateCall finishRound) t a b ∧
      b.stacks Port.accepted = GreedyQueryUpdateSemantics.mask next.accepted ∧
      b.stacks Port.rejected = GreedyQueryUpdateSemantics.mask next.rejected ∧
      (∀ j, j ∉ workStacks ++ roundBuffers → j ≠ Port.accepted → j ≠ Port.rejected →
        b.stacks j = a.stacks j) ∧
      (∀ j ∈ workStacks ++ roundBuffers, b.stacks j = []) ∧
      (∀ j ∈ workRegisters, b.regs j = false) ∧
      (∀ j : Fin 20, 10 ≤ j.val → b.regs j = a.regs j) := by
  dsimp only
  let next := if v ∈ target then GreedyContainers.accept st v else GreedyContainers.reject st v
  obtain ⟨regs, he⟩ := GreedyQueryUpdateProgram.update_state_eval st target v
    (a.stacks Port.query) hq (source a).regs
  change Eval (.call GreedyQueryUpdateProgram.program) (21 * v.val + 20)
    (localState (source a).regs (a.stacks Port.query) st target)
    (localState regs (a.stacks Port.query) next target) at he
  rw [← source_eq st target a hA hR hT hempty] at he
  cases he with
  | call p ht =>
    obtain ⟨t, htime, hexec⟩ := GreedyRoundFrame.invoke_eval_bounded
      GreedyQueryUpdateProgram.program (registers (by decide)) updateStacks 0 1
      (workStacks ++ roundBuffers) workRegisters a (registers_injective _)
      updateStacks_injective ht
    let out := localState regs (a.stacks Port.query) next target
    let b := GreedyRoundFrame.result (registers (by decide)) updateStacks 0 1
      (workStacks ++ roundBuffers) workRegisters a out
    rw [source_embed] at hexec
    change Eval (.seq updateCall finishRound) t a b at hexec
    have hsource := source_bits_le a
    have hcost : 21 * v.val + 20 ≤ 21 * m := by have := v.isLt; omega
    have hbudget : t ≤ budget m (stackBits a.stacks) := by
      apply htime.trans
      change GreedyRoundFrame.invokeBudget (21 * v.val + 20)
        (stackBits a.stacks + stackBits (source a).stacks)
        (workStacks ++ roundBuffers).length workRegisters.length ≤ _
      have hw : (workStacks ++ roundBuffers).length = 22 := by decide
      have hr : workRegisters.length = 10 := by decide
      rw [hw, hr]
      unfold budget GreedyRoundFrame.invokeBudget
      omega
    refine ⟨t, b, hbudget, hexec, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact GreedyRoundFrame.result_output (registers (by decide)) updateStacks 0 1
        (workStacks ++ roundBuffers) workRegisters a out updateStacks_injective
        (1 : Fin 8) (by decide)
    · exact GreedyRoundFrame.result_output (registers (by decide)) updateStacks 0 1
        (workStacks ++ roundBuffers) workRegisters a out updateStacks_injective
        (2 : Fin 8) (by decide)
    · intro j hj hjA hjR
      by_cases hjT : j = Port.target
      · subst j
        have hout := GreedyRoundFrame.result_output (registers (by decide)) updateStacks 0 1
          (workStacks ++ roundBuffers) workRegisters a out updateStacks_injective
          (3 : Fin 8) (by decide)
        exact hout.trans hT.symm
      · have hnot : ¬ ∃ i, updateStacks i = j := by
          rintro ⟨i, hi⟩
          fin_cases i <;> simp only [updateStacks, Matrix.cons_val_zero,
            Matrix.cons_val_succ] at hi
          all_goals subst j
          all_goals first | exact hjA rfl | exact hjR rfl | exact hjT rfl |
            exact hj (by decide)
        exact GreedyRoundFrame.result_frame (registers (by decide)) updateStacks 0 1
          (workStacks ++ roundBuffers) workRegisters a out j hnot hj
    · intro j hj
      exact GreedyRoundFrame.result_cleared (registers (by decide)) updateStacks 0 1
        (workStacks ++ roundBuffers) workRegisters a out j hj
    · intro j hj
      exact CallWorkspace.reset_register 0 1 (workStacks ++ roundBuffers) workRegisters
        (embedState (registers (by decide)) updateStacks a out) j hj
    · intro j hj
      have h0 : j ≠ 0 := by intro h; subst j; simp at hj
      have h1 : j ≠ 1 := by intro h; subst j; simp at hj
      have hnot : ¬ ∃ i : Fin 5, registers (by decide) i = j := by
        rintro ⟨i, hi⟩
        have heq := congrArg Fin.val hi
        have hib := i.isLt
        change i.val = j.val at heq
        omega
      exact GreedyRoundFrame.result_register_frame (registers (by decide)) updateStacks 0 1
        (workStacks ++ roundBuffers) workRegisters a out j h0 h1
        (register_not_reset j hj) hnot

end Sudoku.GreedyRoundUpdatePhase
