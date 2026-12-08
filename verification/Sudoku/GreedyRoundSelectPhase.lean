import Sudoku.GreedyRoundCalls
import Sudoku.GreedyRoundActivePhase

/-! Actual minimum/vertex selection and physical workspace reuse. -/

namespace Sudoku.GreedyRoundSelectPhase

open OAI.Algorithms.SubexponentialSAT
open BitProgram StructuredCalls SubexpScanPrimitives
open GreedyRoundProgram GreedyRoundActivePhase
open scoped BigOperators

def source (a : GreedyRoundProgram.Data) : GreedySelectVertexProgram.Data :=
  GreedyRoundFrame.project (registers (by decide)) selectStacks a

def input {m : ℕ} (pool : Finset (Finset (Fin m))) (vertices : List (Fin m)) :
    GreedySelectVertexProgram.Data :=
  GreedySelectVertexProgram.minimumState (Subexp.MinimumProgram.inputState
    (GreedyContainerProgram.degreeRecords pool vertices))
    (GreedySelectVertexProgram.vertexWire vertices)

theorem source_input {m : ℕ} (pool : Finset (Finset (Fin m)))
    (vertices : List (Fin m)) (a : GreedyRoundProgram.Data)
    (hs : a.stacks Port.scores = GreedyContainerProgram.preparedInput pool vertices)
    (hv : a.stacks Port.vertices = GreedySelectVertexProgram.vertexWire vertices)
    (hq : a.stacks Port.query = [])
    (hw : ∀ j ∈ workStacks, a.stacks j = [])
    (hr : ∀ j ∈ workRegisters, a.regs j = false) :
    source a = input pool vertices := by
  apply state_ext
  · funext i
    fin_cases i <;> simp [source, GreedyRoundFrame.project, registers, input,
      GreedySelectVertexProgram.minimumState, Subexp.MinimumProgram.inputState,
      RecordPrograms.state, Subexp.MinimumProgram.emptyData, Subexp.MinimumProgram.ports,
      hr 0 (by decide), hr 1 (by decide), hr 2 (by decide), hr 3 (by decide),
      hr 4 (by decide), hr 5 (by decide), hr 6 (by decide), hr 7 (by decide), hr 8 (by decide)]
  · funext i
    fin_cases i <;> simp [source, GreedyRoundFrame.project, selectStacks, input,
      GreedySelectVertexProgram.minimumState, Subexp.MinimumProgram.inputState,
      RecordPrograms.state, Subexp.MinimumProgram.emptyData, Subexp.MinimumProgram.ports,
      hs, hv, hq, GreedyContainerProgram.preparedInput, hw 1 (by decide), hw 2 (by decide),
      hw 3 (by decide), hw 4 (by decide), hw 5 (by decide), hw 6 (by decide), hw 7 (by decide)]

theorem source_bits_le (a : GreedyRoundProgram.Data) :
    stackBits (source a).stacks ≤ 10 * stackBits a.stacks := by
  calc
    stackBits (source a).stacks ≤ ∑ _i : Fin 10, stackBits a.stacks := by
      apply Finset.sum_le_sum
      intro i _
      exact GreedyRoundFrame.stack_length_le a.stacks (selectStacks i)
    _ = 10 * stackBits a.stacks := by simp

/-- The full selection phase, including erasing the minimum program's
remaining counters. Only its two consumed input wires and the query output
may change outside the cleared work ports. -/
theorem selectPhase_eval {m : ℕ} (pool : Finset (Finset (Fin m)))
    (v : Fin m) (tail : List (Fin m)) (hsorted : (v :: tail).Pairwise (· ≤ ·))
    (a : GreedyRoundProgram.Data)
    (hs : a.stacks Port.scores = GreedyContainerProgram.preparedInput pool (v :: tail))
    (hv : a.stacks Port.vertices = GreedySelectVertexProgram.vertexWire (v :: tail))
    (hq : a.stacks Port.query = [])
    (hw : ∀ j ∈ workStacks, a.stacks j = [])
    (hr : ∀ j ∈ workRegisters, a.regs j = false) :
    ∃ t b, t ≤ GreedyRoundFrame.invokeBudget
        (GreedySelectVertexProgram.bitBudget
          (GreedyContainerProgram.preparedInput pool (v :: tail))
          (GreedySelectVertexProgram.vertexWire (v :: tail)))
        (11 * stackBits a.stacks) 16 10 ∧
      Eval (.seq selectCall clearWork) t a b ∧
      b.stacks Port.query = Subexp.UnaryCompare.encode
        (GreedyContainers.query (v :: tail).toFinset pool (by simp)).val ∧
      (∀ j : Fin 64, 16 ≤ j.val → j ≠ Port.query → j ≠ Port.scores →
        j ≠ Port.vertices → b.stacks j = a.stacks j) ∧
      (∀ j ∈ workStacks, b.stacks j = []) ∧
      (∀ j ∈ workRegisters, b.regs j = false) ∧
      (∀ j : Fin 20, 10 ≤ j.val → b.regs j = a.regs j) := by
  have hin := source_input pool (v :: tail) a hs hv hq hw hr
  obtain ⟨n, hn, e, ht, hout⟩ := GreedySelectVertexProgram.select_query_trace pool v tail hsorted
  change Trace GreedySelectVertexProgram.program n
    ((input pool (v :: tail)).withPC (some GreedySelectVertexProgram.program.entry))
    (e.withPC none) at ht
  rw [← hin] at ht
  obtain ⟨t, htBound, hrun⟩ := GreedyRoundFrame.invoke_eval_bounded
    GreedySelectVertexProgram.program (registers (by decide)) selectStacks 0 1
    workStacks workRegisters a (registers_injective _) selectStacks_injective ht
  dsimp only [source] at hrun
  rw [GreedyRoundFrame.embed_project _ _ (registers_injective _) selectStacks_injective] at hrun
  let b := GreedyRoundFrame.result (registers (by decide)) selectStacks 0 1
    workStacks workRegisters a e
  change Eval (.seq selectCall clearWork) t a b at hrun
  refine ⟨t, b, ?_, hrun, ?_, ?_, ?_, ?_, ?_⟩
  · apply htBound.trans
    change GreedyRoundFrame.invokeBudget n
      (stackBits a.stacks + stackBits (source a).stacks) 16 10 ≤ _
    have hbits := source_bits_le a
    unfold GreedyRoundFrame.invokeBudget
    omega
  · exact (GreedyRoundFrame.result_output (registers (by decide)) selectStacks 0 1
      workStacks workRegisters a e selectStacks_injective 9 (by decide)).trans hout
  · intro j hj hjq hjs hjv
    have hnot : ¬∃ i, selectStacks i = j := by
      rintro ⟨i, hi⟩
      have hp : ∀ i, selectStacks i = Port.query ∨ selectStacks i = Port.scores ∨
          selectStacks i = Port.vertices ∨ (selectStacks i).val < 16 := by decide
      rcases hp i with hiQuery | hiScores | hiVertices | hiLow
      · exact hjq (hi.symm.trans hiQuery)
      · exact hjs (hi.symm.trans hiScores)
      · exact hjv (hi.symm.trans hiVertices)
      · have hv := congrArg (fun p : Fin 64 => p.val) hi
        omega
    exact GreedyRoundFrame.result_frame (registers (by decide)) selectStacks 0 1
      workStacks workRegisters a e j hnot (high_not_work j (by omega))
  · intro j hj
    exact GreedyRoundFrame.result_cleared (registers (by decide)) selectStacks 0 1
      workStacks workRegisters a e j hj
  · intro j hj
    exact CallWorkspace.reset_register 0 1 workStacks workRegisters
      (embedState (registers (by decide)) selectStacks a e) j hj
  · intro j hj
    have hnot : ¬∃ i, registers (by decide : 9 ≤ 20) i = j := by
      rintro ⟨i, hi⟩
      have hh := congrArg Fin.val hi
      have hb := i.isLt
      change i.val = j.val at hh
      omega
    exact GreedyRoundFrame.result_register_frame (registers (by decide)) selectStacks 0 1
      workStacks workRegisters a e j
      (by intro h; subst j; simp at hj) (by intro h; subst j; simp at hj)
      (high_not_workRegisters j hj) hnot

end Sudoku.GreedyRoundSelectPhase
