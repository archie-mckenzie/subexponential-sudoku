import Sudoku.GreedyRoundInvariant

/-!
Actual workspace resets used between greedy phases and on the stopped branch.
These wrappers expose the frame and zero-workspace facts of the concrete
erasure commands together with their uniform bit-operation bounds.
-/

namespace Sudoku.GreedyRoundResetPhase

open OAI.Algorithms.SubexponentialSAT
open BitProgram StructuredCalls
open GreedyRoundProgram

theorem high_not_work (j : Fin 64) (hj : 16 ≤ j.val) : j ∉ workStacks := by
  intro hm
  obtain ⟨i, _, hi⟩ := List.mem_map.mp hm
  have he := congrArg Fin.val hi
  have hib := i.isLt
  change i.val = j.val at he
  omega

theorem high_not_workRegisters (j : Fin 20) (hj : 10 ≤ j.val) : j ∉ workRegisters := by
  intro hm
  obtain ⟨i, _, hi⟩ := List.mem_map.mp hm
  have he := congrArg Fin.val hi
  have hib := i.isLt
  change i.val = j.val at he
  omega

theorem reset_register_high (ports : List (Fin 64)) (a : Data)
    (j : Fin 20) (hj : 10 ≤ j.val) :
    (CallWorkspace.resetState 0 1 ports workRegisters a).regs j = a.regs j := by
  have h0 : j ≠ 0 := by intro h; subst j; simp at hj
  have h1 : j ≠ 1 := by intro h; subst j; simp at hj
  simp only [CallWorkspace.resetState, RegisterResetProgram.cleared,
    high_not_workRegisters j hj, ↓reduceIte]
  exact CallWorkspace.clearedMany_register 0 1 ports a j h0 h1

theorem reset_bits_le (ports : List (Fin 64)) (a : Data) :
    stackBits (CallWorkspace.resetState 0 1 ports workRegisters a).stacks ≤
      stackBits a.stacks := by
  apply Finset.sum_le_sum
  intro j _
  rw [CallWorkspace.reset_stack]
  split <;> simp

/-- Clear all sixteen work stacks and ten work registers. All higher stack
ports and control registers survive, and live storage cannot increase. -/
theorem clearWork_eval (a : Data) :
    ∃ t b, t ≤ 32 * stackBits a.stacks + 58 ∧
      Eval clearWork t a b ∧
      (∀ j ∈ workStacks, b.stacks j = []) ∧
      (∀ j ∈ workRegisters, b.regs j = false) ∧
      (∀ j : Fin 64, 16 ≤ j.val → b.stacks j = a.stacks j) ∧
      (∀ j : Fin 20, 10 ≤ j.val → b.regs j = a.regs j) ∧
      stackBits b.stacks ≤ stackBits a.stacks := by
  refine ⟨_, CallWorkspace.resetState 0 1 workStacks workRegisters a,
    GreedyRoundInvariant.clearWork_time_le a, GreedyRoundProgram.clearWork_eval a,
    ?_, ?_, ?_, ?_, reset_bits_le workStacks a⟩
  · intro j hj
    rw [CallWorkspace.reset_stack, if_pos hj]
  · intro j hj
    exact CallWorkspace.reset_register 0 1 workStacks workRegisters a j hj
  · intro j hj
    rw [CallWorkspace.reset_stack, if_neg (high_not_work j hj)]
  · intro j hj
    exact reset_register_high workStacks a j hj

/-- Final cleanup includes all six round buffers. Its cost includes every
erased bit and every reset register, uniformly over arbitrary dirty input. -/
theorem finishRound_eval (a : Data) :
    ∃ t b, t ≤ 44 * stackBits a.stacks + 76 ∧
      Eval finishRound t a b ∧
      (∀ j ∈ workStacks ++ roundBuffers, b.stacks j = []) ∧
      (∀ j ∈ workRegisters, b.regs j = false) ∧
      (∀ j, j ∉ workStacks ++ roundBuffers → b.stacks j = a.stacks j) ∧
      (∀ j : Fin 20, 10 ≤ j.val → b.regs j = a.regs j) ∧
      stackBits b.stacks ≤ stackBits a.stacks := by
  refine ⟨_, CallWorkspace.resetState 0 1 (workStacks ++ roundBuffers) workRegisters a,
    GreedyRoundInvariant.finishRound_time_le a, GreedyRoundProgram.finishRound_eval a,
    ?_, ?_, ?_, ?_, reset_bits_le (workStacks ++ roundBuffers) a⟩
  · intro j hj
    rw [CallWorkspace.reset_stack, if_pos hj]
  · intro j hj
    exact CallWorkspace.reset_register 0 1 (workStacks ++ roundBuffers) workRegisters a j hj
  · intro j hj
    rw [CallWorkspace.reset_stack, if_neg hj]
  · intro j hj
    exact reset_register_high (workStacks ++ roundBuffers) a j hj

/-- The complete stopped branch pays for its guard as well as cleanup.
The stop decision is the actual register written by the threshold program. -/
theorem stopped_eval (a : Data) (hstop : a.regs 3 = false) :
    ∃ t b, t ≤ 44 * stackBits a.stacks + 77 ∧
      Eval (.seq (.ite 3 queryRound (.base .skip)) finishRound) t a b ∧
      (∀ j ∈ workStacks ++ roundBuffers, b.stacks j = []) ∧
      (∀ j ∈ workRegisters, b.regs j = false) ∧
      (∀ j, j ∉ workStacks ++ roundBuffers → b.stacks j = a.stacks j) ∧
      (∀ j : Fin 20, 10 ≤ j.val → b.regs j = a.regs j) ∧
      stackBits b.stacks ≤ stackBits a.stacks := by
  obtain ⟨t, b, ht, he, hs, hr, hf, hc, hb⟩ := finishRound_eval a
  have hbranch : Eval (.ite 3 queryRound (.base .skip)) 1 a a :=
    Eval.ite_false hstop (Eval.base (.skip a))
  exact ⟨1 + t, b, by omega, hbranch.seq he, hs, hr, hf, hc, hb⟩

end Sudoku.GreedyRoundResetPhase
